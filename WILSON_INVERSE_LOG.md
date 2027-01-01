# A nonsummable covariance test for a physical gap

27 December 2026 (New York) · Conditional proof for review · [Six spatial shapes](WILSON_SIX_SHAPES.md) · [Two predictions](WILSON_POSTERIOR_AFFINITY.md) · [One cube](WILSON_ONE_CUBE_SEED.md)

## 1. Averages of the tested covariances

Use precisely the hypotheses, test functions and six spatial shapes of [the rectangular argument §1](WILSON_SIX_SHAPES.md#1-statement), with $P_j=5^j P_0$. For a positive selected gap the summability hypothesis there can be weakened to
$$
        \boxed{\qquad d_j\to0,\qquad
           \liminf_{J\to\infty}
                  \frac{\sum_{j\le J}d_j}{\log J}< c_*
                         \qquad}                                   \tag{1}
$$
with a sufficiently small absolute $c_*>0$. In particular either of the following rates suffices:
$$
       d_j=o(1/\log P_j),\qquad
       d_j\le c/\log P_j\quad\text{with $c$ sufficiently small}.
$$
For example any fixed constant times $1/(\log P\,\log\log P)$ is allowed on a tail. A covariance bound on the actual fields remains open.

The shape estimates need only tests with simultaneous spatial symmetries, using the time windows in the table there. On the ordinary cube of side $P_j$ we also use general gauge-invariant tests. In that additional estimate it is enough to bound the Gaussian signs of the two symmetric conditional densities of [the posterior argument §2](WILSON_POSTERIOR_AFFINITY.md#2-reading-a-posterior-density-on-each-pair). They may be tested after the mesh is specified. In using the restricted signs, one must preserve the bound on their averaged covariances. A finite fixed list of arbitrary signs does not have this property by definition.

## 2. Selecting one good cube

Write $R_j=1+\max_{k\le j}X(P_k)$ for the running maximum of the log partition above bulk, as in the rectangular argument. By its [bound (12)](WILSON_SIX_SHAPES.md#5-from-slow-growth-to-a-uniform-bound), using only $d_j\to0$,
$$
       \log R_j\le C_*+C_1\sum_{k\le j}d_k .
$$
Here $C_1$ is absolute. It comes from the fixed interpolation ratios, the pressure bound relative to the earlier diagonal, and the absolute variance comparison. The starting constant $C_*$ may depend on the extraction and on the starting segment.

Take $c_*$ so $C_1 c_*<1/6$. Along the large indices $J$ with the sum below $c_*\log J$ we have $R_J\le C J^{1/6}$. Choose $j$ between $J/2$ and $J$ with $d_j\le 3 c_*\log J/J$. Then
$$
                         R_j^3 d_j\to0.                             \tag{2}
$$
This proof allows individual bad sizes within the averaging window. It still uses the convergence assumption on the whole tail in the growth comparison.

On the spatial $P_j$ cube put $Y(t)=Y_{P_j}(tP_j)$, in units of its own Perron value. We have $1+Y(1/8)\le C R_j$ by monotonicity of volume-normalized pressure and comparison to the cube at $P_{j-2}$. On $[1/4,7/4]$ the [clock estimate (1)](WILSON_CLOCK_VARIANCE.md#1-thermal-notation-and-statement) gives
$$
         0\le Y''(t)\le C R_j d_j.
$$
For its earliest trace compare to $P_{j-3}$ and use the same pressure bound. These comparisons only involve the first row of the table at this stage. Thus the tangent at 1 has uniform error at most $\eta=C R_j d_j$ on the interval. Applying the [posterior comparison (1)](WILSON_POSTERIOR_AFFINITY.md#1-finite-comparison) and taking mesh limits gives
$$
           1-e^{-Y(1)/2}\le\pi d_j+C\sqrt{R_j^3d_j}\to0 .          \tag{3}
$$
Only convergence of the finitely many thermal traces is needed in this last comparison. The covariance on the cube may be estimated on the subsequence realizing its lower limit.

We have $Y(1)\to0$. The nonnegative decreasing function $Y$ has a tangent of slope tending to zero as well. Indeed $0\le Y(3/2)\le Y(1)+Y'(1)/2+\eta$, so $0\le-Y'(1)\le2(Y(1)+\eta)$. Therefore $Y(1/2)\le 2Y(1)+2\eta\to0$. This step avoids needing an a priori uniform bound on $R_j$.

Fix one sufficiently late $j$ on this sequence that $Y(1)<.0049/(2\cdot1000^3)$ and $Y(1/2)<1$. Both assumptions of [the one-cube criterion](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry) hold with $L=1000$ on sufficiently fine meshes. With the common-coefficient and reconstruction assumptions this gives selected mass at least $1/(60P_j)$. A uniform version uses one majorant $d_j$ meeting (1) and common reference bounds, as in the last paragraph of the rectangular argument. This is a conditional implication, with no numerical claim about the size that works.
