# A linear-time two-proposal implementation

This note specifies [selector.cpp](selector.cpp). It implements a fixed encoder for two independent proposals using the rank exchanges in the manuscript. The input is a pair of normalized probability arrays. Let $p$ denote the target and $q$ the proposal. All identities in this note assume exact arithmetic.

## A single histogram

For $m\ge 2$, put $s_j=4j/(2m-1)$ for $0\le j<m$. When $q_i>0$, clip $p_i/q_i$ at the largest knot and round it randomly to the adjacent knots with the same mean. Denote this private transition by $R_{ij}$, group masses by $Q_j=\sum_i q_iR_{ij}$ and capacities by $s_j Q_j$. Tokens with $q_i=0$ can be generated on replacement. Fresh coins are used even for equal proposals.

Compute the histogram of $Q$ deterministically in one pass using the two interpolation weights for each token. Write $x_j$ for its cumulative masses, $x_{-1}=0$, and define

$$D=\max\left(0,\max_j\left[x_j^2-\sum_{l\le j}s_lQ_l\right]\right).$$

This is the grouped direct deficit. The grouped capacities have increasing ratios, so the cheapest fractional subsets at a given proposal mass are prefixes with at most one split group. Subtracting their piecewise linear cost from the convex square gives a maximum at a prefix. The constraint for the empty set supplies zero.

## Avoid a dense transition matrix

Assign group $j$ the interval $[x_{j-1},x_j]$. Ignore zero masses. Put $W_j=(x_j^2-D)_+$ and $W_{-1}=0$. The rank-cell return rate is $b_j=(W_j-W_{j-1})/Q_j$. When the highest reported cell is $j$, keep the first such position with probability $b_j/(x_j+x_{j-1})$. This is in $[0,1]$ because clipping subtracts at most the original jump. The direct mass in a prefix is now $W_j$, at most the prefix capacity. Total direct mass is $1-D$.

The interval assigned to an input group may still return too much. Start its current rate at $c_j=b_j$. For an excess group $j$, take the earliest slack group $i<j$. Transfer the amount
$$f=\min\{Q_i(s_i-c_i), Q_j(c_j-s_j)\},\qquad w=f/(c_j-c_i).$$
Swap fractions $w/Q_i,w/Q_j$ of the two rows of the conditional rank-cell matrix. The denominator is positive because $c_i<s_i\le s_j<c_j$. Both fractions are in $[0,1]$. Column masses remain fixed. Increase $c_i$ by $f/Q_i$ and decrease $c_j$ by $f/Q_j$. Earlier exchanges have been internal to the current prefix, so enough slack exists. A swap exhausts the slack or resolves the excess. A single monotonically increasing pointer suffices. There are at most $2m$ recorded operations.

If the successive row updates are $M_1,\ldots,M_r$ applied on the left to the identity, the final transition is $M_r\cdots M_1$. To sample one row, start from its input group and perform the coin flips in **reverse** order. Only the two observed tokens require these paths. The preliminary rounding and this transition together form one common stochastic encoder with $m$ possible output labels. The selector sees only the two final labels. The acceptance probabilities use the original cell rates $b_j$. The residual calculation uses the final row rates $c_j$.

The direct mass at token $i$ is $a_i=q_i\sum_j R_{ij}c_j\le p_i$. On a decline, sample from $(p-a)/D$ by a partial scan. When $D=0$ no replacement is needed. This construction takes $O(|V|+m)$ time and $O(m)$ additional storage for two proposals. In the timed path an extra vocabulary scan occurs only on decline. The dense channel exported by the diagnostic is excluded from runtime measurements.

## Precision and the regression

The diagnostic uses normalized finite binary64 vectors. It assumes their entries have already been checked. In particular the native ABI is not an input validator. The exact model assumes ideal independent random bits. Pseudorandom draws and binary64 probability arithmetic do not satisfy that idealization exactly.

Let q have coordinates 2^(-600), 2^(-1), ..., 2^(-600). Move the first coordinate to the last to obtain p. With m=8, supplied proposals (0,0) and seed 0, the earlier kernel returned 0 directly even though its target weight is zero. The first-cell square rounded to zero. This is a conditional input test. No claim is made that the pair occurred naturally in the benchmark. The extreme input is constructed exactly in rational.py.

Both native paths now reject a positive first mass whose square underflows and refuse to accept a zero-rate label. They use a negative status for unresolved sampling, including a missing residual. The Python wrapper propagates a failure. Identical-law rejection accepts even a subnormal proposal rather than depending on a rounded product. The CDF uses half-open intervals and skips zero weights. The corrected implementation remains numerical, without a general tolerance guarantee.

For exact small problems, choose the rational implementation before seeing the proposals. Construct `Exact(p,q,m)` from integer, Fraction or binary floating weights. Both vectors are normalized separately. Sample the IID list from this plan's proposal law and call `plan.sample(x,y)`. Random integer comparison implements rational coins. The exact constructor uses a simple nested loop over groups. It verifies all group capacities, the remaining mass and each token's nonnegative residual. The independent enumeration applies exchanges to whole rows in forward order. The generator samples the rows in reverse order. The archive contains no need to rerun the old binary.

## Connection to the fixed-encoder bound

For $0\le t\le 2$, write $J(t)=\sum_i(tq_i-p_i)_+$. The full deficit equals $\max_t[J(t)-t^2/4]$ because $x^2=\max_{0\le t\le2}(tx-t^2/4)$ on $[0,1]$. Maximizing over subsets at fixed $t$ keeps the positive terms. The same argument gives $D$ for the grouped curve $\widehat J(t)=\sum_j Q_j(t-s_j)_+$.

Within the knot range $\widehat J$ interpolates $J$ exactly at the knots. The largest chord error for $t^2/4$ on a cell of length $h$ is $h^2/16$. On the final tail $\widehat J$ has slope 1, so the additional cost is bounded by $(2-s_{m-1})^2/4$. Both bounds equal $1/(2m-1)^2$. Thus this implementation attains the two-proposal fixed-encoder worst-case guarantee of Section 6.3. No instance-wise optimum for actual hits is asserted.

The use of adjacent randomized rounding has antecedents in channel upgrading and in the grouped verifier cited in Section 8 of the paper. This implementation uses rank transport for independent proposals. No speed or priority claim follows from the complexity bound.
