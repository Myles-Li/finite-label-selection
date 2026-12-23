# Unbiased Candidate Selection with Finite Labels and Shared Randomness

[Manuscript for review](output/pdf/finite-labels-en.pdf) · [LaTeX source](paper.tex) · [Build instructions](BUILD.md) · [Reference run](checks/results.txt)

See [Lean scope and commands](LEAN.md) for the Mathlib proofs and separate integer certificates. Theorem 4A identifies the exact optimum for two draws and three labels. Theorem 4C identifies the sharing threshold for every fixed proposal count. Appendices E and F report the CPU and GPU pilots. Appendix F.5 compares two schedules for querying device progress during fixed-length generation. The full repository includes the runtime sources and archived runs separately. From the repository root, `python -B runtime/batch_check.py` audits Table 10 against the paired JSON records. The manuscript-only review kit omits the runtime directory.

## Reproduce the calculations

Extract the archive before running any command. Work from the directory that contains `paper.tex`. The calculation tests use Python 3.10 or later and the standard library. Keep assertions enabled. The reference run used Python 3.13.7.

```sh
python -B checks/verify.py
```

The command regenerates `checks/pairs.csv`, `checks/plans.csv`, `checks/saddle.csv`, `checks/threshold.csv` and `checks/results.txt`. It exits with a nonzero status on failure. The reference output includes hashes for the manuscript, SVG, CSV files and supplied PDF. It also checks the finite mathematical examples and the figures. The runtime audits in the full repository cover the model experiments. No model, GPU, remote data, network connection or access to the rest of the project is required.

| File | Calculation |
| --- | --- |
| [pairs.py](checks/pairs.py) | Both deterministic rules on all 25 ordered class pairs |
| [rank.py](checks/rank.py) | Rank allocation, cutoff, direct mass, replacement law and exhaustive event sums |
| [audit.py](checks/audit.py) | Fixed-seed tests of the construction and the subset lower bounds |
| [second.py](checks/second.py) | Independently derived quadratic maxima, score rearrangement, signed isolation and a numerical regression |
| [projection.py](checks/projection.py) | Three successive draws, projected lists, maximum flows, cuts and hits on the original list |
| [saddle.py](checks/saddle.py) | Exact lower and upper certificates on the whole interval, through 2,048 mesh intervals |
| [threshold.py](checks/threshold.py) | Integer-power examples through 64 proposals and a failed large perturbation |
| [shared.py](checks/shared.py) | 32 public choices with private rank encoding, compared against the Lean knot list |
| [latex.py](checks/latex.py) | Compare LaTeX math symbols, table entries, labels and bibliography links with the earlier source |
| [verify.py](checks/verify.py) | Test orchestration, table and figure comparisons and the position-specific example |

Appendix D reports the test counts and assumptions. The tests in this directory use synthetic probability tables. The separate runtime experiment uses data from real models. The fixed-partition regression uses floating-point arithmetic with absolute tolerance `1e-10`. Probability calculations use rational arithmetic. The SVG comparison allows for rounding to four decimal places. These checks cover finite cases only.

## Rebuild and inspect the PDF

Follow the [build and inspection instructions](BUILD.md). The 32-page preprint uses the official JMLR style. Its theorem and equation numbering, both figures and all six appendices follow the previous edition. The [Typst source](paper.typ) is the unchanged comparison input from [the previous commit](https://github.com/Myles-Li/finite-label-selection/tree/771f50c750b10281978e211342ef503077aa3ac9). Earlier finite and runtime audits still read its tables. The LaTeX audit compares all 307 table cells, including the auxiliary bounds, and checks symbol order across 806 math spans. It does not prove that arbitrary typesetting changes preserve the meaning of a formula. The PDF audit also checks internal destinations and compares external targets with the sources offline.

The manuscript directory contains no model weights or third-party research archives. The original paper, prose and figures are distributed under CC BY 4.0. See [licensing and attribution](../LICENSING.md).
