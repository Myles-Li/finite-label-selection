# Formalization of finite-label selection

This project formalizes the main minimax results for independent proposals. It uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The original [Lean 4.8.0 certificates](../paper/FiniteLabels.lean) remain available separately. The two builds are independent. The new development uses real arithmetic and probability measures.

## Reproduction

From this directory with the matching Lean toolchain, run

```sh
lake update
lake exe cache get
lake env python3 -B audit.py --replay
```

The script checks imports, compiles the entire local module graph sequentially, queries all named theorem and lemma dependencies and optionally runs the bundled Lean kernel replayer against their imports. It expects a clean source tree and writes local object files. The [recorded run](audit.txt) invoked Lean directly on Linux with a populated library cache at the pinned revision. Run the audit from a fresh copy. The top-level toolchain in the repository is reserved for the older standalone file. The bundled replayer checks declarations relative to imported libraries. There has been no external platform review.

## Theorem map

| Paper | Lean files and main declarations |
|---|---|
| §§2–4, product model and information bounds | Protocol, Cuts, Profile, Mixture. `factorization`, `guessing`, `knot`, `necessary` and `Protocol.necessary_avg` derive the constraints from sums over ordered proposal and label lists. |
| Lemma 3 and §4.3 | Allocation, Intervals and Realization. `allocate` uses finite-dimensional separation in place of the iterative exchange proof. `realize_rank` mixes interval intersections inside the encoder while keeping each seed's label masses unchanged. |
| Theorem 2 | Flat, Upper and Continuous. `achieve`, `achieve_measure` and `excluded_converse` cover the common cutoff, exact marginal and converse. |
| Proposition 5 | Highest, Envelope. `attainable` is an equivalence for each finite public law, with the trivial law allowed. |
| Theorem 1, finite-budget identity | Benchmark, Lower, Game, Minimax. `theorem_one` proves the variational identity for both direct and actual hit regret. `Hard.lower` is uniform in the seed support. `public_minimax` permits arbitrary probability measures on the simplex of ordered lengths. |
| Arbitrary seeds and attainment | Barycenter, Public and Attainment. `finite_public` preserves every output coordinate and both success metrics. `to_raw` reconstructs an encoder including null rows. `attained` and `maximum_risk` give maxima. |
| Corollary 4 | Quadratic and Three. `fixed_two_minimax` gives the fixed value for every positive budget with two proposals. `corollary_four` transfers the fair-coin comparison to the original protocols. |
| Theorem 4A | Parameters, Primal, Dual, Saddle, Secants and Unique. `Saddle.theorem_four_A` gives the exact regret and unique law. The proof uses finite differences and bisection to identify open interval masses, without assuming an atomless competitor. |
| Corollary 4B | Midpoint, Pieces, Support, FiniteGame. `Saddle.corollary_four_B` gives both explicit constants and connects the game to protocols with at most s choices. Zero seed weights are allowed. |
| Theorem 1, limits | Curvature, Brackets, Subdivision, Blocks, Tests, Mesh, Lattice, Phase and Limits. `Asymptotic.theorem_one_limits` treats all fixed proposal counts `n+2` and every sequence of minimax values for the protocols. The proof brackets the square root of half the second derivative on equal blocks. Finite moment matching and compactness transfer the shifted construction to a single probability measure without a measurability assumption on a choice of padded grids. |
| Theorem 4C | TwoLabels, PeakBounds, Crest, MidBounds, Perturbation, Variation, Route, Strict, RealScale, Threshold. `theorem_four_C` proves equality below three labels, strict improvement from three on, and sufficiency of a lottery on two rules. |

The finite-budget identity uses paired inequalities in place of nested suprema. For every target, proposal law and full-information selector there is an admissible protocol attaining the claimed bound for both metrics. For every smaller value one finite target and proposal pair, chosen before any protocol, defeats that value for both metrics. The full-information witness on the hard family has its hit probability checked exactly. Public protocols quantified over finite seeds suffice because all their statistics are preserved by finite reduction, under the usual integrability requirement.

## Help finish Proposition 6


Appendix C concerns a **specific projection** of three successive draws without replacement. The selector sees the projected messages in order. It cannot inspect the unused suffix of the original list. The quantity to bound is a hit on the original list. Even a replacement can hit. The desired order of the worst-case loss is $1/(h+1)+1/m^2$, where $h$ counts separately identified heavy tokens and $m$ counts labels for the remaining tokens.

### Checked building blocks

- [Transport](FiniteLabels/Transport.lean) proves the finite cut formula for arbitrary list laws. See `Transport.optimum`. [Kernels](FiniteLabels/Kernels.lean) specializes the cut to independent draws.
- [Draws](FiniteLabels/Draws.lean) and [Projection](FiniteLabels/Projection.lean) define the original law and its observation kernel. `Successive.Source.projection` identifies the marginal by equality against every test function. [Repeat](FiniteLabels/Repeat.lean) derives the repeat bound from the rank condition. [Observations](FiniteLabels/Observations.lean) relates actual and auxiliary hits and transfers cut inequalities.
- [Tilt](FiniteLabels/Tilt.lean), [Polynomial](FiniteLabels/Polynomial.lean) and [Light](FiniteLabels/Light.lean) compute the cut polynomial after grouping light identities. [Supports](FiniteLabels/Supports.lean) constructs knots on the subgradient graph, including vertical segments. [Rounding](FiniteLabels/Rounding.lean) handles zero rows and capped ratios. [GroupCuts](FiniteLabels/GroupCuts.lean) proves `Successive.compress` with additive cost $3/(4n^2)$ for $m=n+1$ and $n>0$.
- [Channel](FiniteLabels/Channel.lean) proves the posterior identity for a compatible encoder. [Selecting](FiniteLabels/Selecting.lean) proves `Successive.implement` **assuming the token capacity inequalities**. [Capacities](FiniteLabels/Capacities.lean) constructs stochastic rows and identifies both kinds of column masses.

### Open tasks in Lean

1. **Join the upper bound.** Start with `transfer_cut`, `Source.light_tests`, `compress` and `normalize`. For each subset of messages, recover the heavy subset and the total normalized light mass. Use `visible_w` and `confined_eq` to prove the capacity test for `Transport.select`. Deduce the per-token inequalities needed by `implement`, including null columns. Package the resulting `Policy` and show validity and hit loss at most $3/(h+1)+3/(4(m-1)^2)$ for $m\ge 2$. Handle one label separately.
2. **Unused suffix.** For the uniform example on $2r$ tokens with $r=\max(h,2)$, formalize the conditional independence of the unseen last token on the repeat event. Prove the loss bound $(r-1)/(8r^2)$, including guesses.
3. **Light labels.** Prove the order $1/m^2$ lower bound for arbitrarily large finite vocabularies, uniformly over admissible public mixtures. One possible approach is to compare the all-light branch with the independent-proposal game. This comparison is a suggestion and remains unproved. The paper uses scores.
4. **State the combined worst-case result.** Cover fixed rules and shared seeds, with validity imposed after averaging. The existing finite-seed reduction for independent proposals does not automatically establish the reduction for this projection.

The [umbrella module](FiniteLabels.lean) contains the checked declarations only. Contributions should expose assumptions in the theorem statement, add the module to the import graph, run the audit, and identify the paper claim being addressed. An alternative proof is welcome. Please keep changes to the theory separate from runtime benchmarks.

### Other scope limits

The formalized limits establish the statements of Theorem 1 by another proof. Appendix B gives an alternative argument by duality and rearrangement. That route is unformalized. Some examples and intermediate derivations are checked only on paper or in finite tests. The Lean proofs use exact real arithmetic. The software benchmarks and floating-point safeguards have separate tests.
