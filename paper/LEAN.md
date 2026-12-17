# Formalization scope

## Lean 4.33.1 with Mathlib

The [proof guide](../lean/README.md) maps paper statements to names in [the Lean project](../lean/FiniteLabels.lean). The [audit log](../lean/audit.txt) records source hashes, transitive axiom reports and kernel replay relative to imports. From the repository root, run

```sh
cd lean
lake update
lake exe cache get
lake env python3 -B audit.py --replay
```

The project proves both parts of Theorem 1, the exact value and uniqueness in Theorem 4A, Corollary 4B and Theorem 4C. The direct-return feasibility results and the restrictions on public randomness are detailed in the proof guide. Lean covers parts of Proposition 6. Its composition step and both lower bounds remain open in Lean. The score argument in Appendix B, the numerical implementation and the timing experiments are outside these checks.

## Standalone certificates with Lean 4.8.0

[FiniteLabels.lean](FiniteLabels.lean) imports only Init. The checked environment was Lean 4.8.0 for Windows x64. Run `lean -j 1 FiniteLabels.lean` from this directory. No lake project or third-party library is needed. The 52 selected declarations have dependency reports in [lean-check.txt](lean-check.txt), produced with `lean --version` followed by the command above. The transitive dependencies are confined to propext, Classical.choice and Quot.sound, with some statements depending on no axioms. This was a local Lean elaboration and kernel check. Independent kernel replay and external acceptance have not been performed.

### Rational game statements

For two proposals and three labels the file checks two rational bounds. Normalize by the common coordinate denominator squared and by the total test or seed weight.

- `rational_game_lower` quantifies over every finite mixture of integer-weighted pairs of knots on a common grid of denominator 2304d, for **every** positive integer d. It supplies a single test coordinate where the weighted mean loss is at least 4025/107136. The comparison is cross-multiplied and meaningful as a probability for positive total seed weight. Any finite rational strategy fits some such grid after scaling. The witness may depend on the strategy.
- `rational_upper` gives a specific equal mixture of 32 ordered partitions. At every rational test coordinate x/(1024000d) its **sum** of scaled losses is at most 1263287206280 times d squared. Dividing by 32 and by 1024000 squared gives 31582180157/838860800000. `check32` verifies all knots and the quadratic tests. The same rules drive [the exact sampler](checks/shared.py).

These two bounds differ by less than 0.008 percentage points. Extending to arbitrary laws on real knots uses continuity and approximation by finite rational laws on a compact simplex. The separate Mathlib project proves Theorem 4A directly over the reals. The tighter N = 2048 bracket in Section 6.10 uses Python rational arithmetic.

### Connection of the standalone file to the paper

| Theorem | Statement verified by Lean |
| --- | --- |
| fair_coin | Enumerating both choices on all 25 ordered pairs gives the two histograms and combined counts 3, 6, 10, 14, 17 out of 50. |
| fixed_lower | If twice the first integer cell length and each later length are at most B, twice the total length is at most (2m−1)B. |
| fixed_attained | For m = n+1 cells, a first length a followed by n lengths 2a attains this bound. |
| mixed_upper | For arbitrary integer x and positive integer d, the sum of the two scaled profile errors at x/(800d) is at most 2 · 24996 · d². |
| mixed_attained | Equality occurs at 318/800. |
| strict_gap | The rescaled maximum is 6249/160000, strictly below 1/25. |
| two_draw_factorization | The two ordered label sums for a token reduce to a dot product of the token's row with the return rates. |
| completion | Given the factorized capacity bounds, the residuals sum to the deficit, the corrected weights equal the target after clearing the denominator, and zero deficit implies equality coordinate by coordinate. |
| exclusion, fill_lowest, one_seed_cut, public_cut | Section 4.1. A positive row entry for an excluded token forces zero rate. Pivot ordering and equal mass give the exchange inequality. Knot constraints plus affine interpolation imply the subset inequality. Finite weighted averaging requires the aggregate capacity only. |
| ordinaryCell, fair_all_budgets, below_any_fixed | For k = 2, append m−3 cells of length 317 after the length-800 fair pair in Table 2. The scaled worst error has twice its square root at most 317. A fixed partition of that total length needs strictly more by the length comparison. |
| threshold_certificate | Section 6.9. Sign tests for all three first variations with the tabulated bounds on the normalized derivatives and the last-knot quadratic inequality supplied as hypotheses. |
| hinge_lower, square_identity, dual_knot, dual_interval, dual_outside, dual_all | Sections 6.6 and 6.10. A finite test with increasing support, positive coordinate range, nonnegative masses and the specified endpoint moments bounds every pair, including knots outside the support and collapsed cells. |
| exact9, scaled9, pure_test | The nine positive support points and the atom at zero satisfy the moment and contact conditions without further hypotheses. Scaling covers arbitrary common denominators. A weighted lower bound gives a single witness. |
| initial_bracket, interval_cost | The first-region polynomial and a midpoint inequality used in the proof of the support bound. Real integration and curvature estimates are handled separately in the Mathlib project. |
| scan_bound, expand_loss | The upper checker evaluates all prefix quadratics of a sum of hinges. Expanding the true three-cell losses gives precisely that sum. |

The profile proof uses denominator clearing. The interior knots are (112,420)/800 and (192,548)/800. Arbitrary rational test points are represented by x/(800d). The five region inequalities use nonnegative integer squares. The extension to real inputs by continuity, the geometric formula relating lengths to chord error, and the probabilistic interpretation of the integer action weights are mathematical steps outside this file.
