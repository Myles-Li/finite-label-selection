# Device-resident verification on two TinyStories targets

[Audit output](gpu-check.txt) · [Offline audit](gpu_summary.py) · [CPU comparison](README.md) · [Algorithm](ALGORITHM.md)

[Appendix F.5](BATCH.md) adds a separate fixed-length comparison with fewer host reads for all three methods, including ordinary sampling. The timings below and the original CSVs refer to the per-round experiments in Sections F.1 to F.4.

Appendix F asks whether the reduction in target calls pays for the extra operations. These runs use a fixed stochastic encoder with independent private marks at both positions. Shared partition lotteries are evaluated separately in Appendix E.3, without timing.

| Target | Direct probability, rejection → 8 labels | Target only, tokens/s | Rejection, tokens/s | 8 labels, tokens/s |
| --- | ---: | ---: | ---: | ---: |
| 8M | 73.6964% → 79.1630% | 435.52 | 349.69 | 360.01 |
| 28M | 72.7212% → 77.5958% | 512.53 | 453.72 | 464.54 |

The direct probabilities use matched contexts and the speeds use complete generations with potentially different histories. Both eight-label throughput ratios to two-proposal rejection have prompt-bootstrap ranges spanning one. Target-only decoding was faster than every speculative method in the main runs. The laptop ran with uncontrolled clocks. In the two selection sessions even the same rejection code on the same vocabulary size averaged 268.58 and 75.22 microseconds. A preliminary 8M target-only test reached about 680 tokens/s. Compare within randomized blocks, and avoid inferring the effect of model size by comparing sessions.

## Inspect the evidence without a GPU

Run `python -B gpu_summary.py` in this directory. This uses the standard library alone. It checks keys, budgets, counters, digests and the printed rows of Tables 7 to 9. It recomputes the bootstrap from the timings. It cannot recover the original logits or repeat the live channel checks from the CSVs.

| Quantity | 8M | 28M | Design and counts per target |
| --- | --- | --- | --- |
| Matched verification | [CSV](gpu_paired.csv) | [CSV](gpu28_paired.csv) | 8 prompts, 16 consecutive positions each, 8 timed pairs per position, 4 methods |
| Generation | [CSV](gpu_runs.csv) | [CSV](gpu28_runs.csv) | 8 prompts, 3 seeds per prompt, 7 methods, 40 tokens each |
| Matched replay | [CSV](gpu_replay.csv) | [CSV](gpu28_replay.csv) | Same 24 prompt/seed blocks, 5 methods, including 2 lookups |

The context source in [accelerator_checks.py](accelerator_checks.py) is ordinary target sampling. Each target has its own histories. The histories differ from the CPU pilot. All four methods receive the same two independent draws and the same uniform buffer per comparison, including when both proposals are equal. A warmup per method and position precedes eight shuffled repetitions. CUDA events bracket graph execution on resident normalized probabilities with proposal IDs and random numbers supplied. This includes plan construction and the replacement path, and excludes the model passes, normalization, proposal generation and host synchronization. The direct probability and full-information optimum are conditional on the context. Repeating them eight times does not create eight independent contexts. The rejection error field is an unused zero. For the label methods it records a separate reconstruction check performed once per context and budget.

[accelerator.py](accelerator.py) uses a short-context GPT-Neo forward pass and a sibling mask. Both siblings are evaluated even on a repeat. The draft consumes the last two prefix tokens and can recompute one cached token. The target commits the matching branch on a hit and samples an independent bonus there. The fixed graph also computes a bonus that may be unused. Only one slot remaining triggers ordinary sampling. Target-only, one-proposal and two-proposal rejection and the changed-law Greedy baseline use the same numerical precision and graph machinery. Greedy selects a fixed top proposal and draws an alternative with that token removed. Its verification uses the alternative, and its fixed token can match on replacement.

Batch size is one, with untruncated temperature-one sampling and a fixed output length including EOS tokens. Wall time includes prefill, model and verifier calls, a host length read per round, KV updates and final output transfer. It excludes model loading, tokenization, prompt ID transfer, graph capture, compilation, warmup and hashing. The run digest is the first 16 hex digits of SHA-256 over the 40 little-endian signed 32-bit token IDs. Hits include replacement matches and equal tokens minus decode calls. Throughput is total tokens divided by total time. The central 95% range resamples eight whole prompts with replacement, retaining all seeds and weighting all 6,435 multiplicity vectors by their multinomial counts. It describes these eight hand-written prompts.

## Where did the time go?

[replay_cost.py](replay_cost.py) runs a separate shuffled comparison. A device lookup reads the next chosen token on an already recorded path. It skips root normalization, the selector and its output guard, while retaining both model passes, proposals, branch work, bonus sampling and synchronization. Each lookup has a blank direct count. All 240 run digests, attempts, hits, calls and EOS counts agree with the corresponding recorded runs. No lookup is available to a real decoder.

In the 8M session both lookups remained slower than the ordinary baseline. With the 28M target, the eight-label run needed to save 0.1807 seconds over 960 tokens to break even. The lookup saved 0.2911 seconds. An implementation would need to recover roughly 62% of that difference if everything else stayed fixed. This paired comparison includes synchronization and scheduling effects. It provides no guaranteed upper bound or deployable speedup.

## Numerical checks and a reproducibility failure

[device.cu](device.cu) uses 32 private histogram columns per block and a fixed tree reduction. The first prototype used floating-point atomic additions. On the 8M target, prompt index 7, seed 37368, 32 labels, round 17, a tiny extra exchange between cells 6 and 23 changed the count from 29 to 30 and shifted which random draws the other exchanges consumed. Two observed digests were `054bc3247d1da01a` and `02e1f90e16ae8380`. The direct probability at that step was about 0.97305535 on both traces. The fixed implementation repeated the first digest in all 20 regression runs. These timings use the fixed version. Cross-platform bitwise reproducibility is not assumed.

- Each target run exercised 196 forced calls on small tables, including 60 repeated proposals and 17 repeats with different final marks. The maximum reconstructed discrepancy was below 2.9e-15. The 501 knot-neighbor tests brought the maximum below 1.3e-14. The tests include zero weights, a subnormal rejection case, CDF boundaries and a forced underflow that must return an error.
- The independent reconstruction recovers initial and final label masses, unwinds the exchange log and checks direct mass plus the unnormalized residual against the target. The largest tested discrepancy on the model tables was below 3e-14. The program rejects discrepancies at or above 1e-10. The cache check compares both branches and a committed continuation with full passes in the same implementation. The maximum total variation distances for the 1M, 8M and 28M models were below 2.71e-6, 4.69e-6 and 1.72e-6, respectively, against a 1e-4 guard.
- The GPU implements binary64 probability operations and finite pseudorandom draws. The selector can return an error for unresolved arithmetic, which invalidates the run. Only the mathematical construction assumes exact probabilities. Use the [rational reference](rational.py) for exact checks.

## Optional live reproduction

Work in a disposable copy of this directory. These programs overwrite their CSV files. Fetch the pinned [1M](https://huggingface.co/roneneldan/TinyStories-1M/tree/77f1b168e219585646439073245fe87e56b3023e), [8M](https://huggingface.co/roneneldan/TinyStories-8M/tree/8612e3b15c66ffa94eaa6ee0de5c96edd2d630af) and [28M](https://huggingface.co/roneneldan/TinyStories-28M/tree/52dabea9997faf578489d619249616926e54ed18) files with `python -B fetch.py --larger` using Python 3.11+ and Requests. Checkpoint hashes and Git blob IDs are in [fetch.py](fetch.py). No model code is fetched. The narrow tokenizer covers only the built-in prompts.

The GPU implementation was run under Windows x64 with Python 3.12.9, torch 2.6.0+cu118, NumPy 2.3.3 and a GeForce RTX 4060 Laptop GPU. Use a separate environment from the CPU pilot. [device.py](device.py) needs the NVIDIA driver, nvidia-smi and the NVRTC DLL from PyTorch. It compiles for compute_80 in memory with fused multiply-add disabled in the custom kernels. Model projections use FP32 with TF32 disabled. PyTorch thread pools are limited to one thread each. Peak allocated/reserved PyTorch memory during generation was about 109/150 MiB and 251/298 MiB, excluding driver and compiler allocations. The program checks device headroom and other compute processes on a single-GPU machine.

```powershell
python -B accelerator_checks.py
python -B accelerator.py timings
python -B replay_cost.py
python -B accelerator_checks.py --larger
python -B accelerator.py timings --larger
python -B replay_cost.py --larger
python -B gpu_summary.py --fresh
```

Keep assertions enabled. Stop on failure. Replay checks use the newly written generation records. The final flag skips comparison with the published timing tables. Fresh times and generated tokens can vary by system.
