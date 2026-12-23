# Unbiased Candidate Selection with Finite Labels and Shared Randomness

[Read the paper (PDF)](paper/output/pdf/finite-labels-en.pdf) · [LaTeX source](paper/paper.tex) · [Rebuild the preprint](paper/BUILD.md) · [Lean proofs](lean/README.md) · [Rational certificates](paper/LEAN.md) · [Reproduce the math](paper/README.md) · [CPU](runtime/README.md) · [GPU](runtime/GPU.md) · [MIT and CC BY 4.0](LICENSING.md)

A language model can propose several possible next tokens. A verifier can reuse one of them or sample a replacement, but every token must still appear with exactly the probability assigned by the target model. How much does the verifier lose when it sees only a short label for each proposal?

With **two independent proposals and three labels**, the best fixed encoding scheme loses at most **4 percentage points** against a fully informed selector, and this guarantee is sharp. Letting the encoder and selector share a random seed lowers the sharp worst-case loss to **about 3.76351 points**. A coin flip between two rules already helps. Attaining the optimal universal partition law requires a continuum of choices.

![Loss profiles for two independent proposals and three labels. Sharing the rule lowers the maximum loss.](loss.svg)

*The dashed curve has three peaks. A shared lottery spreads the risk over a whole interval, lowering the highest point. The guarantee concerns the worst case. Individual inputs can favor the fixed rule.*

The [preprint](paper/output/pdf/finite-labels-en.pdf) now uses the JMLR preprint style. The theorem numbers, mathematical claims and experimental records are unchanged. The [previous source](paper/paper.typ) remains available for comparison.

## Results and evidence

| Question | Finding | Where to check |
| --- | --- | --- |
| When does sharing help? | For every fixed number of independent proposals $k\ge 2$, exactly when the label budget $m\ge 3$. | Theorem 4C and [finite checks](paper/checks/threshold.py) |
| What is the price of a finite lottery? | For two proposals and three labels, the excess loss with at most $s$ public choices is of order $1/s^2$. | Theorem 4A, Corollary 4B and [rational certificates](paper/checks/saddle.py) |
| Which parts are formalized? | The independent-proposal minimax identity, both limits, the exact three-label saddle point and its uniqueness, and the sharing threshold have Lean proofs. Proposition 6 is partial. | [Theorem map](lean/README.md), [kernel audit](lean/audit.txt) and [earlier certificates](paper/LEAN.md) |
| Does it speed up generation? | Fixed labels improved direct return on matched TinyStories contexts. Target-only generation was faster than every tested speculative method on both CPU and GPU. | Appendices E and F, [CPU checks](runtime/validation.txt) and [GPU checks](runtime/gpu-check.txt) |

Both distributions are known. Given the shared seed, all positions use the same encoding rule with fresh private randomness at each occurrence, even for duplicates. Different rules at different positions can do better. Returning a proposal directly and matching one by chance on replacement are separate events. Appendix C covers a particular projection of three successive draws without replacement.

## Can fewer waits make speculative decoding faster?

For a fixed 40-token request, the host can queue several rounds before asking the GPU how many tokens are ready. We applied the same idea to ordinary generation. On one laptop GPU with TinyStories 8M and 28M targets, eight-label throughput rose by about 4% on both. **Ordinary generation gained more** and remained fastest. On 28M it delivered 553.23 tokens/s against 483.61 with eight labels. All 144 paired output digests and counters matched between schedules. The experiment did not test immediate stopping or streaming latency.

See [the paired experiment and its limits](runtime/BATCH.md) and Appendix F.5. Run `python -B runtime/batch_check.py` to check the records and exercise the scheduling loop offline.

## Help finish the formalization

*I need someone to Lean on.*

Start with [Theorem 1](lean/FiniteLabels/Minimax.lean) and [its two limits](lean/FiniteLabels/Limits.lean). For the continuous three-label game, [Theorem 4A](lean/FiniteLabels/Unique.lean) proves uniqueness of the optimal partition law. [Theorem 4C](lean/FiniteLabels/Threshold.lean) determines when even two public choices improve the worst-case guarantee.

The next contribution we would welcome is a proof of the **upper bound in Proposition 6** for three successive draws. The [projection](lean/FiniteLabels/Projection.lean), [compression bound](lean/FiniteLabels/GroupCuts.lean) and [selector](lean/FiniteLabels/Selecting.lean) are checked separately. The missing step is to turn the compressed light-token capacities into a feasible rule on the observed label lists. The [proof guide](lean/README.md) gives the interfaces and the two remaining lower bounds. Small, self-contained pull requests are welcome.

To replay the Mathlib proofs with Lean 4.33.1, start at the repository root. The first two Lake commands in the Lean directory fetch dependencies and their caches.

```sh
cd lean
lake update
lake exe cache get
lake env python3 -B audit.py --replay
```

## Check the release offline

From a fresh checkout, run the following with standard Python and assertions enabled. The reference environment used Python 3.13.7. The script verifies the file manifest, recomputes finite examples and audits the recorded experiments in a temporary directory. No model, network connection or GPU is needed.

```sh
python -B check.py
```

For the separate integer certificates, use Lean 4.8.0 from the repository root and run `python -B check.py --lean` or just `lean -j 1 paper/FiniteLabels.lean`. That standalone file imports only Init. The offline command does not rebuild the Mathlib proofs. For the paper build, follow [the setup instructions](paper/BUILD.md) first, then add `--pdf`. The official JMLR style is downloaded separately and verified by SHA-256. The manifest records exact bytes. Use a clean copy for changes and for new timings.

## Implementation and limits

The [linear-time two-proposal verifier](runtime/ALGORITHM.md) has an [exact rational reference](runtime/rational.py), a [CPU implementation](runtime/selector.cpp) and a [CUDA implementation](runtime/device.cu). The timed implementations use fixed encoders. The continuous shared lottery was evaluated for direct probability without measuring its speed. Finite precision can produce unresolved cases. The [CPU regressions](runtime/edges.py) and [GPU protocol](runtime/GPU.md) describe the numerical failures found during development and what the checks cover.

## Provenance

This is an AI-generated research manuscript for independent review. OpenAI Codex developed the mathematical arguments, wrote and ran the programs, formalized selected results in Lean and drafted the text. These are internal checks. The work has not undergone external peer review.

The paper credits previous work on multi-draft sampling, auctions, quantization and majorization. In particular, [Prajapati's earlier prototype](https://github.com/infinityscroll/speculative-decoding-counterexamples/tree/ded77311d1d233e217dfb25ebcce2a0818eb8e79) develops grouping, selective replacement and a projection for successive proposals. Sections 2 and 8 and Appendix C describe the relationship. No upstream code archive, checkpoint, tokenizer or private work log is distributed here.

## Licenses

Original software and Lean proof sources use the [MIT License](LICENSE). The original paper, explanatory text, figures and tables use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit the work by title, version or commit and source link, include the license link and indicate any changes.

See [licensing and attribution](LICENSING.md) for the exact scope. Third-party materials, dependencies, models and tokenizers retain their own terms. Standalone CSV and JSON records, logs and manifests are outside these grants.
