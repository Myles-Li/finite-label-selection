"""Pair per-round polling with grouped graph replays for one fixed-length request."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import struct
import time

MODES = ('AR', 'rrs', 'labels8')
ROOT = Path(__file__).resolve().parent
SOURCES = ('accelerator.py', 'device.py', 'device.cu', 'fetch.py')


def source_hashes():
    return {k: hashlib.sha256((ROOT / k).read_bytes()).hexdigest() for k in SOURCES}


def generate_grouped(self, ids, mode, seed, length=40, *, backend=None):
    """Use Decoder.prefill and its existing graphs. The test backend needs no driver."""
    if backend is None:
        import accelerator as backend
    torch, DEVICE, MAX = backend.torch, backend.DEVICE, backend.MAX
    if mode not in MODES or type(length) is not int or length < 1:
        raise ValueError('Use AR, rrs or labels8 and a positive integer length')
    assert len(ids) + length + 2 < MAX and len(ids) >= 3
    start = torch.tensor(ids, device=DEVICE)
    torch.cuda.manual_seed(seed)
    torch.cuda.synchronize()
    t0 = time.perf_counter_ns()
    self.prefill(start, mode)
    left = length
    rounds = tries = 0
    polls = 0
    while left:
        how = 'AR' if left == 1 else mode
        count = left if how == 'AR' else left // 2
        for _ in range(count):
            self.graphs[how].replay()
        prev = left
        left = len(ids) + length - 1 - self.state[0].item()
        assert count <= prev - left <= 2 * count and left >= 0
        rounds += count
        tries += count * int(how != 'AR')
        polls += 1
    y = self.ids[len(ids):len(ids) + length].cpu().tolist()
    torch.cuda.synchronize()
    duration = (time.perf_counter_ns() - t0) / 1.e6
    _, hits, direct, bad = self.state.cpu().tolist()
    assert bad == 0 and rounds + hits == length and direct <= hits <= tries
    return dict(polls=polls, mode=mode, seed=seed, tokens=length, ms=duration,
                calls=rounds, attempts=tries, hits=hits, direct=direct, eos=y.count(50256),
                digest=hashlib.sha256(struct.pack('<' + 'i' * length, *y)).hexdigest()[:16])


def compare(a, b):
    assert b.keys() == a.keys() | {'polls'}
    for key in a:
        if key != 'ms':
            assert a[key] == b[key], (key, a, b)


def run(impl, dest, hashes):
    torch = impl.torch
    model = impl.Decoder()
    cache = [float(impl.test_cache(x)) for x in (model.target, model.draft)]
    model.capture(MODES)
    texts = impl.inputs()
    assert len(texts) == 8
    for mode in MODES:
        for length in (1, 2, 3, 7, 12, 39):
            args = (texts[0], mode, 88000 + length, length)
            compare(model.generate(*args), generate_grouped(model, *args))
    rng = random.Random(28510)
    raw = []
    for rep in range(3):
        for i, ids in enumerate(texts):
            impl.check_idle()
            order = [(b, m) for b in (0, 1) for m in MODES]
            rng.shuffle(order)
            pairs = {}
            for place, (b, mode) in enumerate(order):
                seed = 37261 + i + 100 * rep
                row = (generate_grouped(model, ids, mode, seed) if b
                       else model.generate(ids, mode, seed))
                pairs[b, mode] = row
                raw.append(dict(rep=rep, prompt=i, place=place, batched=b, **row))
            for mode in MODES:
                compare(pairs[0, mode], pairs[1, mode])
        print('block', rep, flush=True)
    result = dict(gpu=torch.cuda.get_device_name(), torch=torch.__version__,
                  peak=torch.cuda.max_memory_allocated(), cacheTV=cache, hashes=hashes,
                  target=impl.TARGET, runs=raw)
    with dest.open('x', encoding='utf8') as f:
        json.dump(result, f, indent=1, allow_nan=False)
    for mode in MODES:
        for b in (0, 1):
            rows = [r for r in raw if r['mode'] == mode and r['batched'] == b]
            print(impl.TARGET, mode, b, round(960000 / sum(r['ms'] for r in rows), 2),
                  sum(r.get('polls', r['calls']) for r in rows))


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument('dest', type=Path, help='New JSON file in an existing directory')
    ap.add_argument('--larger', action='store_true', help='Use the 28M target')
    args = ap.parse_args()
    if args.dest.exists() or not args.dest.parent.is_dir():
        ap.error('Choose a new path in an existing directory')
    hashes = source_hashes()
    if hashes != json.loads((ROOT / 'batch8.json').read_bytes())['hashes']:
        raise RuntimeError('The four original runtime sources must match the archived SHA-256 values')
    import accelerator as impl
    assert impl.TARGET == (28 if args.larger else 8)
    impl.setup()
    with impl.torch.cuda.stream(impl.torch.cuda.Stream()):
        run(impl, args.dest, hashes)


if __name__ == '__main__':
    main()
