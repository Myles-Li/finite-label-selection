# CPU pilot with two independent proposals

## Current experiment for Appendix E

The revised histogram cost about one third less verifier time at the same 32-label budget. On a single CPU thread, target-only generation remained faster than all tested speculative methods. The theoretical optimum under shared randomness need not improve the average of a given collection of inputs. This experiment covers fixed common encoders for timing. The public lotteries are evaluated separately by their exact-arithmetic formulas in floating point. [Appendix F and the GPU protocol](GPU.md) report separate measurements on two target models.

| Two independent proposals | Mean direct | Mean verification time (microseconds) |
| --- | ---: | ---: |
| Sequential rejection | 75.2304% | 55.73 |
| 8 labels, reference histogram | 80.2636% | 358.27 |
| 8 labels, revised histogram | 80.2636% | 239.97 |
| 32 labels, reference histogram | 80.4535% | 361.93 |
| 32 labels, revised histogram | 80.4535% | 242.56 |

[Matched calls](matched.csv) use the original 128 target histories and exactly the same proposal pair and selector seed across methods. The two kernels share the revised numerical guards. The reference tests saturation before dividing. The revised histogram uses a bounded quotient and adjacent updates, so the common path avoids a data-dependent saturation branch. Each of 128 contexts contributes eight timed calls after one warmup per method. Mean latency ratios for revised versus reference are 0.670 at both budgets. At 32 labels the central 95% prompt-block bootstrap range is 0.647 to 0.698. The revised 8-to-32 latency ratio is 0.989 with range 0.960 to 1.019. Both still scan the whole vocabulary. A bit-exact identity between the two kernels is not assumed for arbitrary arrays.

[New full runs](followup.csv) use the same eight prompts and three seeds with a new shuffled method order. Target only, rejection, 8 labels, 32 labels and Greedy respectively produced 121.60, 100.20, 102.83, 100.56 and 100.96 tokens/s. Of the 120 runs, 96 had a matching method, seed and prompt in the historical experiment below. All 96 token digests, hit counts and calls agreed. The 8-label throughput ratio against rejection was 1.026 with an exploratory interval of 1.001 to 1.051. Against 32 labels it was 1.023 with interval 0.991 to 1.058. These eight hand-written prompts, multiple comparisons, sample noise and CPU load preclude a portable speed claim. Only the first experiment included single-draft generation.

[Profile results](profiles.csv) compare Theorem 2 on the same prefixes. The continuous optimum had a mean direct rate of 77.5967% versus 77.6117% for fixed rank, improving 106 rows and losing 22. The largest loss occurred at prompt 7, offset 1 with zero-based indexing. The ratio grid is a separate fixed encoder. It averaged 78.1362%. Profile rows are analytical evaluations and have no corresponding generation times.

### Reproduction of the revision

From here run `python -B audit_followup.py` to recompute the comparison and check Tables 4 to 6 against the paper when present. Run `python -B rational.py` to test the exact sampler. Both commands use only the standard library. [Recorded checks](validation.txt) cover the archived tables and the native arithmetic regressions.

For a new run, use a disposable copy and the dependencies described below. After fetching and compiling, run `python -B edges.py`, `python -B compare.py timings` and `python -B profiles.py`. Finally run `python -B audit_followup.py --fresh` to skip the archived typeset timing comparison. Keep the original historical files for comparison. Fresh timings vary, so validation against the printed tables should be done with the archived CSV files. The path and probability checks use the reference CPU environment.

### Precision boundary

See [the numerical notes](ALGORITHM.md). A diagnostic found a real support violation for a forced rare duplicate in the old binary64 implementation. The revised kernel declines zero-rate labels, explicitly rejects first-cell underflow, uses half-open cumulative intervals and reports empty residuals. A failed selection is not a token. For strict arithmetic on rational weights use [rational.py](rational.py) on the entire distribution. [edges.py](edges.py) preserves the failure and exercises the corrected behavior.

## Historical pilot before the revision

This section describes the original CSV files. The current paper uses the new results above.

On this CPU the fixed-label method reduced the number of target calls but did not beat ordinary generation. Its speed was indistinguishable from sequential rejection in this small comparison. The verifier alone cost more than six times as much on average.

| Method | Tokens/s | Target decode calls | Candidate hits / attempts |
| --- | ---: | ---: | ---: |
| Target only | 119.16 | 960 | — |
| One draft | 96.20 | 597 | 363 / 581 |
| Two IID proposals, sequential rejection | 100.39 | 559 | 401 / 544 |
| Two IID proposals, 32 labels | 100.86 | 546 | 414 / 533 |
| Top proposal plus one random alternative | 101.56 | 549 | 411 / 531 |

Every row emits 960 tokens. Calls exclude prompt prefill, which is included in elapsed time. A hit allows one additional target token from a precomputed child. An attempt requires room for at least two tokens. The last row changes the proposal law, following the Greedy strategy of [Hu et al.](https://arxiv.org/abs/2502.18779v2). Its fixed proposal can be used on replacement. Comparing hit rates across independently generated histories is descriptive.

The throughput ratio of 32 labels to two-draw sequential rejection was 1.00475. It won on four of eight prompts after aggregating repetitions. The central 95% of prompt-resampled ratios ran from 0.98441 to 1.02650. Against target-only generation the ratio was 0.84646 and every prompt was slower. These are exploratory summaries on a shared machine. The eight hand-written prompts are not a random sample of a workload.

## Same-context experiment

The 128 rows in [paired.csv](paired.csv) are 16 successive target-only contexts per prompt. Both IID verifiers receive the same sampled proposals on every timed comparison. The probabilities below are calculated from the model distributions, without estimating acceptance by sampled counts.

| Method | Mean direct probability | Mean verification time |
| --- | ---: | ---: |
| Sequential rejection | 75.2304% | 51.68 microseconds |
| Fixed 3 labels | 78.1362% | — |
| Fixed 8 labels | 80.2636% | — |
| Fixed 32 labels | 80.4535% | 352.14 microseconds |
| Fixed 128 labels | 80.4573% | — |
| Unrestricted IID optimum | 80.4574% | — |

The worst single-context gap for 32 labels was 0.0251682 percentage points. The benefit over rejection averaged 5.2230 percentage points in direct returns. The cost difference divided by that probability difference is approximately 5.75 ms per additional direct return. This is a break-even diagnostic for a fixed opportunity cost. It does not account for the change in the number of rounds, target batch shape, cache work, or accidental hits. The timing includes fresh plan construction, choice, and any fallback. It excludes proposal sampling and both forward passes. Each row averages eight calls after one warmup. The full timings above include all of those generation costs.

## Measurement protocol

- [TinyStories](https://arxiv.org/abs/2305.07759) with [1M draft](https://huggingface.co/roneneldan/TinyStories-1M/tree/77f1b168e219585646439073245fe87e56b3023e) and [8M target](https://huggingface.co/roneneldan/TinyStories-8M/tree/8612e3b15c66ffa94eaa6ee0de5c96edd2d630af). The checkpoint names identify the variants. Both use 50,257 token IDs and tied output weights. The reader in [model.py](model.py) follows the [GPT-Neo architecture](https://github.com/huggingface/transformers/blob/v4.28.0/src/transformers/models/gpt_neo/modeling_gpt_neo.py). It implements only the short contexts and ASCII prompts in this test.
- Batch size one. Temperature one, no truncation. Eight prompts, three seeds per prompt, 40 generated tokens per run, including any EOS tokens. Method order is shuffled within blocks. Tokenization, model loading, warmup, output hashing and pauses are excluded. Initial prompt processing, sampling, KV updates, the target pass, verifier and bonus are timed. Seeds are paired by run. Random consumption and generated histories vary by method.
- The [tree-masked pass](https://arxiv.org/abs/2305.09781) evaluates the current position and each distinct sibling together. Siblings cannot attend to each other. A repeated token is evaluated once but marked independently twice. On a hit, the winning branch is committed and its next-token law supplies a fresh bonus. On a miss, only the common prefix is committed. The draft model processes all outstanding tokens before the next proposal. The final single slot uses the target directly.
- PyTorch FP32 CPU projections, float64 softmax and C++ verification. Windows x64, Core i9-13900HX, idle priority, one thread for both PyTorch thread pools and numerical libraries. This is an eager research implementation on a shared machine. There was no accelerator execution. Tiny checkpoints, a shallow tree and small prompt set limit generalization.
- Across the eight prompts, the largest total variation difference between cached branch calculations and a separate full-context pass was below 0.0000041. This is a consistency test within the custom model implementation. The largest marginal or normalization discrepancy in the 128 recovered channels was below 4.6e-14. Across 240 small cases the worst discrepancy was below 4.5e-16. The proofs assume exact probabilities. Floating-point code and finite pseudorandom draws do not provide a bit-exact guarantee.

## Reproduce

Run `python -B summarize.py` here with standard Python to recompute the statistics from the two CSV files. The percentile calculation enumerates all 6,435 prompt multiplicity vectors, weighting them by their multinomial frequencies. The three seeds for a prompt stay together.

For a fresh run use a copy of this directory. The benchmark overwrites its CSV outputs. The reference configuration used Python 3.13.7, NumPy 2.3.2, CPU-only PyTorch 2.8.0, Requests 2.32.5 and the Visual Studio 2022 x64 C++ compiler. The optional fetch step retrieves approximately 163 MB from the checkpoint repositories and checks file identities. No external model code is executed. The benchmark deliberately refuses CUDA-enabled PyTorch builds.

```powershell
python -B fetch.py
cmd.exe /d /c compile.cmd
python -B verify.py
python -B model.py
python -B bench.py paired
python -B bench.py
python -B summarize.py
```

[The algorithm note](ALGORITHM.md) describes the verifier. The original benchmark rows are in [runs.csv](runs.csv). The column named direct counts choices made by the selector before replacement. The hits column includes replacements that match a child. The column named post_ms includes branch commit and bonus sampling. The AR row charges its own sampling to target_ms. The run digest is a truncated SHA-256 of generated token IDs. No checkpoints, tokenizer files, generated text or compiled libraries are included in the review archive.
