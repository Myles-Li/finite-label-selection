# Unbiased Candidate Selection with Finite Labels and Shared Randomness

[Read the paper (PDF)](paper/output/pdf/finite-labels-en.pdf) · [Typst source](paper/paper.typ) · [Lean coverage](paper/LEAN.md) · [Reproduce the math](paper/README.md) · [CPU](runtime/README.md) · [GPU](runtime/GPU.md)

A language model can propose several possible next tokens. A verifier can reuse one of them or sample a replacement, but every token must still appear with exactly the probability assigned by the target model. How much does the verifier lose when it sees only a short label for each proposal?

With **two independent proposals and three labels**, the best fixed encoding scheme loses at most **4 percentage points** against a fully informed selector, and this guarantee is sharp. Letting the encoder and selector share a random seed lowers the sharp worst-case loss to **about 3.76351 points**. A coin flip between two rules already helps. Attaining the optimal universal partition law requires a continuum of choices.

![Loss profiles for two independent proposals and three labels. Sharing the rule lowers the maximum loss.](loss.svg)

*The dashed curve has three peaks. A shared lottery spreads the risk over a whole interval, lowering the highest point. The guarantee concerns the worst case. Individual inputs can favor the fixed rule.*

## Results and evidence

| Question | Finding | Where to check |
| --- | --- | --- |
| When does sharing help? | For every fixed number of independent proposals $k\ge 2$, exactly when the label budget $m\ge 3$. | Theorem 4C and [finite checks](paper/checks/threshold.py) |
| What is the price of a finite lottery? | For two proposals and three labels, the excess loss with at most $s$ public choices is of order $1/s^2$. | Theorem 4A, Corollary 4B and [rational certificates](paper/checks/saddle.py) |
| Which parts are formalized? | Lean verifies bounds for the rational three-label game and supporting lemmas. The continuous saddle point and general protocol reductions remain paper proofs. | [Lean file](paper/FiniteLabels.lean), [scope](paper/LEAN.md) and [52 dependency reports](paper/lean-check.txt) |
| Does it speed up generation? | Fixed labels improved direct return on matched TinyStories contexts. Target-only generation was faster than every tested speculative method on both CPU and GPU. | Appendices E and F, [CPU checks](runtime/validation.txt) and [GPU checks](runtime/gpu-check.txt) |

Both distributions are known. Given the shared seed, all positions use the same encoding rule with fresh private randomness at each occurrence, even for duplicates. Different rules at different positions can do better. Returning a proposal directly and matching one by chance on replacement are separate events. Appendix C covers a particular projection of three successive draws without replacement.

## Check the release offline

From a fresh checkout, run the following with standard Python and assertions enabled. The reference environment used Python 3.13.7. The script verifies the file manifest, recomputes finite examples and audits the recorded experiments in a temporary directory. No model, network connection or GPU is needed.

```sh
python -B check.py
```

With Lean 4.8.0 available, run `python -B check.py --lean` or just `lean -j 1 paper/FiniteLabels.lean`. The Lean file imports only Init. For the paper build, install the [pinned Python packages](paper/README.md) and add `--pdf`. The manifest records exact bytes. Use a clean copy for changes and for new timings.

## Implementation and limits

The [linear-time two-proposal verifier](runtime/ALGORITHM.md) has an [exact rational reference](runtime/rational.py), a [CPU implementation](runtime/selector.cpp) and a [CUDA implementation](runtime/device.cu). The timed implementations use fixed encoders. The continuous shared lottery was evaluated for direct probability without measuring its speed. Finite precision can produce unresolved cases. The [CPU regressions](runtime/edges.py) and [GPU protocol](runtime/GPU.md) describe the numerical failures found during development and what the checks cover.

## Provenance

This is an AI-generated research manuscript for independent review. OpenAI Codex developed the mathematical arguments, wrote and ran the programs, formalized selected results in Lean and drafted the text. These are internal checks. The work has not undergone external peer review.

The paper credits previous work on multi-draft sampling, auctions, quantization and majorization. In particular, [Prajapati's earlier prototype](https://github.com/infinityscroll/speculative-decoding-counterexamples/tree/ded77311d1d233e217dfb25ebcce2a0818eb8e79) develops grouping, selective replacement and a projection for successive proposals. Sections 2 and 8 and Appendix C describe the relationship. No upstream code archive, checkpoint, tokenizer or private work log is distributed here.

This version has no project license. External dependencies and model files retain their own terms.
