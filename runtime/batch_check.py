"""Offline reconstruction of the fixed-length experiment. Only Python's standard library."""
import argparse
import csv
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import random
import re
from types import SimpleNamespace

from audit_followup import ratio
from batch_decode import ROOT, generate_grouped, source_hashes

METHODS = {'AR': 'Target only', 'rrs': 'Rejection', 'labels8': '8 labels'}
FIELDS = ('seed', 'tokens', 'calls', 'attempts', 'hits', 'direct', 'eos', 'digest')


@lru_cache(None)
def feasible(left):
    """Possible (rounds, hits, AR tail, polls) from group sizes and aggregate progress."""
    if left < 2:
        return {(left, 0, left, left)}
    size = left // 2
    return {(n + size, h + extra, tail, p + 1)
            for extra in range(size + 1)
            for n, h, tail, p in feasible(left - size - extra)}


def paths(left):
    """Reference controller checks after every step. Movements are 1, 2 or 0 (AR tail)."""
    if left < 2:
        yield (0,) * left
    else:
        for move in (1, 2):
            for rest in paths(left - move):
                yield (move,) + rest


class Buffer(list):
    def cpu(self):
        return self

    def tolist(self):
        return list(self)

    def __getitem__(self, key):
        result = super().__getitem__(key)
        return Buffer(result) if isinstance(key, slice) else result


def exercise(mode, moves, bad=0):
    """Replay forced steps through the released loop. No model or CUDA simulation."""
    size = sum(x or 1 for x in moves)
    seq = [1, 2, 3]
    reads, calls, events = [], [], []
    out = Buffer()
    state = Buffer([SimpleNamespace(), 0, 0, bad])

    def poll():
        reads.append(len(calls))
        return len(out) - 1

    def prefill(start, kind):
        assert start == seq and kind == mode
        events.append('prefill')
        out.extend(start)

    def replay(kind):
        move = moves[len(calls)]
        assert kind == (mode if move else 'AR')
        calls.append(kind)
        out.append(50256 if len(calls) == 1 else len(calls))
        if move == 2:
            out.append(1000 + len(calls))
            state[1] += 1
            state[2] += int(len(calls) % 2 == 0)
        assert len(out) <= size + len(seq)

    state[0].item = poll
    graphs = {m: SimpleNamespace(replay=lambda m=m: replay(m)) for m in METHODS}
    decoder = SimpleNamespace(prefill=prefill, ids=out, state=state, graphs=graphs)
    cuda = SimpleNamespace(manual_seed=events.append, synchronize=lambda: events.append('sync'))
    fake = SimpleNamespace(MAX=80, DEVICE='stub',
                           torch=SimpleNamespace(cuda=cuda, tensor=lambda ids, device: ids))
    row = generate_grouped(decoder, seq, mode, 71, size, backend=fake)
    assert events == [71, 'sync', 'prefill', 'sync']
    assert (row['tokens'], row['seed'], row['eos'], row['polls']) == (size, 71, 1, len(reads))
    assert row['calls'] == len(moves) == len(calls) and row['hits'] == moves.count(2)
    assert row['attempts'] == len(moves) - moves.count(0) and row['direct'] == state[2]
    expected = b''.join(v.to_bytes(4, 'little', signed=True) for v in out[len(seq):])
    assert row['digest'] == hashlib.sha256(expected).hexdigest()[:16]
    left = size
    for lo, hi in zip([0] + reads, reads):
        assert hi - lo == (left if mode == 'AR' or left == 1 else left // 2)
        left -= sum(x or 1 for x in moves[lo:hi])
    assert left == 0 and reads[-1] == len(moves)


def tails():
    n = 0
    for length in range(1, 15):
        for path in paths(length):
            for mode in ('labels8', 'rrs'):
                exercise(mode, path)
                n += 1
    for length in range(1, 75):
        exercise('AR', (0,) * length)
        n += 1
        if length > 14:
            for mode in ('labels8', 'rrs'):
                exercise(mode, (1,) * (length - 1) + (0,))
                exercise(mode, (2,) * (length // 2) + (0,) * (length % 2))
                n += 2
    try:
        exercise('rrs', (2, 0), bad=1)
    except AssertionError:
        pass
    else:
        raise AssertionError('Invalid final state accepted')
    print('PASS', n, 'forced paths. All hit/miss paths through length 14, extremes through 74, error guard.')


def validate(d, archived):
    target = d['target']
    assert target in (8, 28) and d['hashes'] == source_hashes()
    assert d['peak'] > 0 and len(d['cacheTV']) == 2 and all(0 <= t < 1e-4 for t in d['cacheTV'])
    if archived:
        assert d['gpu'] == 'NVIDIA GeForce RTX 4060 Laptop GPU' and d['torch'] == '2.15.0+cu132'
        name = 'gpu_runs.csv' if target == 8 else 'gpu28_runs.csv'
        with (ROOT / name).open(encoding='utf8', newline='') as f:
            old = {(int(r['rep']), int(r['prompt']), r['mode']): r for r in csv.DictReader(f)}
    rows = d['runs']
    assert len(rows) == 144
    # Reconstruct the recorded order independently of the live runner.
    shuffle = random.Random(28510)
    by_key = {}
    for block in range(24):
        rep, prompt = divmod(block, 8)
        order = list(range(6))
        shuffle.shuffle(order)
        for place, code in enumerate(order):
            b, method = divmod(code, 3)
            mode = list(METHODS)[method]
            r = rows[6 * block + place]
            key = rep, prompt, mode, b
            assert tuple(r[k] for k in ('rep', 'prompt', 'mode', 'batched', 'place')) == (*key, place)
            assert key not in by_key and (('polls' in r) == bool(b))
            by_key[key] = r
            assert r['seed'] == 37261 + prompt + rep * 100
            assert 0 < r['ms'] < math.inf and re.fullmatch('[0-9a-f]{16}', r['digest'])
            assert all(type(r[k]) is int for k in (*FIELDS[:-1], 'rep', 'prompt', 'batched', 'place'))
            calls, hits, tries = r['calls'], r['hits'], r['attempts']
            reads = r.get('polls', calls)
            assert type(reads) is int and 1 <= reads <= calls
            assert 0 <= r['direct'] <= hits <= tries <= calls
            assert r['tokens'] == calls + hits == 40 and 0 <= r['eos'] <= 40
            if mode == 'AR':
                assert tries == 0 and reads == (1 if b else 40)
            elif b:
                assert (calls, hits, calls - tries, reads) in feasible(40)
            if archived:
                assert all(str(r[k]) == old[key[:3]][k] for k in FIELDS)
        for mode in METHODS:
            x, y = (by_key[rep, prompt, mode, b] for b in (0, 1))
            assert all(x[k] == y[k] for k in FIELDS)
    print(target, 'M. PASS 72 pairs, shuffle, seeds, digests, counts and feasible reads.',
          'Also match Table 8 paths.' if archived else 'Fresh runs.')
    return by_key


def report(d, archived):
    pairs = validate(d, archived)
    target = d['target']
    grouped = {}
    table = []
    for mode, title in METHODS.items():
        a, b = ([pairs[j, i, mode, flag] for i in range(8) for j in range(3)] for flag in (0, 1))
        x, y = ([sum(z['ms'] for z in arm[i:i+3]) for i in range(0, 24, 3)] for arm in (a, b))
        grouped[mode] = y
        rates = [f'{960000 / sum(t):.2f}' for t in (x, y)]
        reads = [sum(r['calls'] for r in a), sum(r['polls'] for r in b)]
        wins = sum(s['ms'] < r['ms'] for r, s in zip(a, b))
        point, lo, hi = ratio(x, y)
        row = [f'{target}M', title, *reads, *rates, f'{point:.3f}', f'{lo:.3f} to {hi:.3f}']
        if archived:
            docrow = (f'| {target}M | {title} | {reads[0]} → {reads[1]} | {rates[0]} → {rates[1]} '
                      f'| {wins} | {point:.3f} ({lo:.3f} to {hi:.3f}) |')
            assert docrow in (ROOT / 'BATCH.md').read_text('utf8').splitlines()
        table.append(','.join(f'[{v}]' for v in row))
        print(mode, 'polls', *reads, 'tokens/s', *rates, 'wins', wins,
              'of 24, ratio and prompt range', point, lo, hi)
    for other in ('AR', 'rrs'):
        stats = ratio(grouped[other], grouped['labels8'])
        print('Grouped labels8 vs', other, stats)
        if archived:
            val = f'{stats[0]:.1%}' if other == 'AR' else f'{stats[0]:.3f}'
            assert val in (ROOT / 'BATCH.md').read_text('utf8')
    return table


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fresh', type=Path, nargs='+', help='Audit new JSON without historical comparisons')
    args = ap.parse_args()
    tails()
    files = args.fresh or [ROOT / f'batch{k}.json' for k in (8, 28)]
    table = []
    for path in files:
        data = json.loads(path.read_bytes())
        if not args.fresh:
            assert path.name == f"batch{data['target']}.json"
        table.extend(report(data, not args.fresh))
    if not args.fresh:
        paper = ROOT.parent / 'paper/paper.typ'
        if not paper.is_file():
            paper = ROOT.parents[1] / '\u8bba\u6587/english/paper.typ'
        if paper.is_file():
            section, marker, _ = paper.read_text('utf8').partition('*Table 10.*')
            lines = section.rsplit('#tbl(', 1)[-1].split('#caption[')[0].splitlines()[1:]
            assert marker and [l.strip().rstrip(',)') for l in lines] == table
            print('PASS. All six rows of Table 10 agree.')


if __name__ == '__main__':
    main()
