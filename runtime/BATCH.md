# Fewer host reads during fixed-length generation

[8M records](batch8.json) · [28M records](batch28.json) · [Offline test](batch_check.py) · [Expected output](batch-check.txt) · [Live runner](batch_decode.py) · [Original GPU protocol](GPU.md)

One request generates 40 tokens. Ordinary target sampling knows the number of rounds in advance. Speculative decoding can emit two tokens on a hit, so it usually checks progress after every round. We let **both** methods queue several existing CUDA graph replays before the next host read. Target-only generation benefited most.

| Target | Method | Progress reads, single → grouped | Tokens/s, single → grouped | Grouped faster in 24 pairs | Throughput ratio (95% prompt range) |
| --- | --- | ---: | ---: | ---: | ---: |
| 8M | Target only | 960 → 24 | 671.59 → 733.85 | 21 | 1.093 (1.064 to 1.124) |
| 8M | Rejection | 555 → 65 | 537.53 → 556.96 | 18 | 1.036 (1.022 to 1.049) |
| 8M | 8 labels | 556 → 71 | 532.16 → 554.83 | 20 | 1.043 (1.029 to 1.057) |
| 28M | Target only | 960 → 24 | 513.79 → 553.23 | 24 | 1.077 (1.069 to 1.086) |
| 28M | Rejection | 569 → 69 | 460.23 → 477.36 | 23 | 1.037 (1.026 to 1.051) |
| 28M | 8 labels | 557 → 70 | 465.37 → 483.61 | 22 | 1.039 (1.027 to 1.052) |

Each cell for throughput pools 960 tokens over the summed elapsed time. Each ratio compares schedules within one method and target. With grouping on both sides, eight labels reached 75.6% and 87.4% of target-only throughput. Relative to grouped rejection the ratios were 0.996 and 1.013. Both prompt ranges include one. The label result concerns the fixed encoder. This experiment did not time the shared lottery or change the number of target calls.

## Run the audit on a CPU

Use Python with assertions enabled from this directory. No driver, model files or external packages are required.

```sh
python -B batch_check.py
```

The audit checks all 288 rows, reconstructs the shuffle, validates pairing, checks whether the recorded group counts are possible and compares the non-timing fields with the corresponding Table 8 records. It checks Table 10 in a full checkout. The root `check.py` also compares the report with the archived output. The forced-path tests exercise the actual grouped loop with a stand-in for the device. They cover every hit/miss path through 14 slots, longer extremes, single-slot tails, a counted EOS and a final device error. They cannot test CUDA execution.

## What changed in the loop?

- `batched=0` calls [Decoder.generate](accelerator.py), which reads the device position on every round. For `batched=1`, [generate_grouped](batch_decode.py) reads it after a group. The two schedules use the same captured graphs. The batch size in requests remains one.
- A speculative round writes two slots even if the bonus will be discarded. With seven slots left, three rounds can safely run before a read. The next group uses the updated distance to the end. For one remaining slot, either speculative method switches to the ordinary graph. Target-only generation queues all remaining rounds. The last group still reads progress. The counts exclude the final output and diagnostic transfers.
- Each graph replay uses the same device sampling code as the per-round version. The ordinary step requests one uniform draw. The speculative step requests 519, including randomness for two proposals and a possible bonus. Grouping adds no random draws. The comparison is between schedules for the same method. Different methods can consume different random numbers and follow different histories.
- The state includes a bad-sample counter. A failed guard invalidates the run. Hits include replacement matches. The `direct` field counts direct returns, `attempts` counts speculative rounds, and `calls` counts decode rounds. A hit adds one token beyond the number of calls. EOS tokens count toward the budget. Nothing here measures early stopping, streaming or multi-request serving.

## Pairing and timing

For each target there are eight built-in prompts and three repetitions. Seed `37261 + prompt + 100 * rep` resets the device generator for every run, including both schedules. A separate Python generator seeded with 28510 shuffles the six method/schedule combinations in each block. Both speculative methods use two independent proposals from the 1M draft. Each target and its paired baseline run on the same device. Timings start after prompt transfer, seeding and synchronization. They include prefill, graph launches, verification where applicable, cache work, position reads, output transfer to a Python list and final synchronization. Loading, capture, warmup, final diagnostic counters and digest computation are outside the timer.

The 144 pairs agree on seed, length, the first 64 bits of SHA-256 over little-endian signed 32-bit output IDs, calls, attempts, direct returns, hits and EOS counts. The corresponding Table 8 rows also match on those fields. Only aggregates and digests were stored. They cannot establish token-by-token equality, full random state equality or distributional correctness. The original runner also compared lengths 1, 2, 3, 7, 12 and 39 on the first prompt before recording timings. Those assertions have no individual timing records and are excluded from the 144 pairs.

[Prompt resampling](audit_followup.py) keeps all three seeds and both schedules together, drawing eight prompts with replacement. The central 95% range uses all 6,435 multiplicity vectors with their multinomial weights. It describes sensitivity to the eight prompts on this machine. It does not capture changes in clocks, system load or hardware. The six combinations share inputs, and repeated trials are dependent.

## Optional device run

Use a disposable copy. Follow [the pinned checkpoint instructions](GPU.md) and use an idle Windows machine with a single compatible GPU. The recorded experiment used an NVIDIA GeForce RTX 4060 Laptop GPU (8 GB) and PyTorch 2.15.0+cu132. Clocks were uncontrolled. The earlier tables used a different PyTorch build. Compare schedules within this session only. The runner checks the four runtime source hashes and uses the original cache, weight and tokenizer checks. The device guard can abort if another process is present. Run the targets in sequence and choose unused output names.

```powershell
python -B batch_decode.py new8.json
python -B batch_decode.py new28.json --larger
python -B batch_check.py --fresh new8.json new28.json
```

The JSON files distributed here are the original measurements. Their `hashes` map identifies the four runtime sources shared by both schedules. The measurements used a prototype that assembled the grouped loop from the original generator. The released function spells out that same loop and timer directly. The loop was checked against the measured implementation and tested offline. No new GPU timings are attributed to the refactor. The fresh audit keeps the within-session checks and skips historical digest and table comparisons. New hardware or software can change both tokens and times.
