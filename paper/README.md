# Unbiased Candidate Selection with Finite Labels and Shared Randomness

[Manuscript for review](output/pdf/finite-labels-en.pdf) · [Editable source](paper.typ) · [Reference run](checks/results.txt)

See [Lean scope and commands](LEAN.md) for the Mathlib proofs and separate integer certificates. Theorem 4A identifies the exact optimum for two draws and three labels. Theorem 4C identifies the sharing threshold for every fixed proposal count. Appendices E and F report the CPU and GPU pilots. Appendix F.5 compares two schedules for querying device progress during fixed-length generation. The full repository includes the runtime sources and archived runs separately. From the repository root, `python -B runtime/batch_check.py` audits Table 10 against the paired JSON records. The manuscript-only review kit omits the runtime directory.

## Reproduce the calculations

Extract the archive before running any command. Work from the directory that contains `paper.typ`. The calculation tests use Python 3.10 or later and the standard library. Keep assertions enabled. The reference run used Python 3.13.7.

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
| [verify.py](checks/verify.py) | Test orchestration, table and figure comparisons and the position-specific example |

Appendix D reports the test counts and assumptions. The tests in this directory use synthetic probability tables. The separate runtime experiment uses data from real models. The fixed-partition regression uses floating-point arithmetic with absolute tolerance `1e-10`. Probability calculations use rational arithmetic. The SVG comparison allows for rounding to four decimal places. These checks cover finite cases only.

## Rebuild and inspect the PDF

The manuscript uses two generated figures. The optional build requires the Python package `typst==0.15.2` with the bundled Typst 0.15.1 compiler. The optional PDF audit uses `pypdf==7.4.0`. With these packages available, run the following commands in order.

```sh
python -B figure.py
python -B saddle_figure.py
python -B build.py
python -B checks/verify.py
python -B checks/pdf_check.py
```

The build ignores system fonts, uses one worker and treats compiler warnings as errors. It writes [the PDF](output/pdf/finite-labels-en.pdf). The last command checks the 33-page review version, title, author fields, key equations and numbers, offline reference destinations and file hashes. A revision that changes pagination or reference counts will require corresponding changes to the audit.

The source cites the public work used in the arguments. This manuscript directory contains no external datasets, third-party papers, dependency binaries or credentials.
