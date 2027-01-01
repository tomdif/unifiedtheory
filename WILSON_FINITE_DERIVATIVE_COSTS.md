# Quantitative configuration derivative costs at finite filter order

27 December 2026 (New York) · Proof for review · [Norm and tile estimates](WILSON_QUANTITATIVE_SPIN_CONTROL.md) · [Combination](WILSON_SPATIAL_CORRECTED_ENERGY.md)

## 1. Estimate

Use [the quantitative setting, including §4](WILSON_QUANTITATIVE_SPIN_CONTROL.md#4-uniform-averaging-of-the-errors), with $N=\nabla^{\rm conf} f$, $\mathbb E\|f\|^2=1$ and exact horizontality and equivariance. Use the finite symbols of [the transverse test (1)](WILSON_BOCHNER_CELL_SQUARE.md#1-a-local-choice-tending-to-the-desired-multiplier),
$$
       t_k=-2\,\mathrm i\sin p_k\,w(wI-gg^*) L_n(w)^3=w s_k ,
$$
where $s_k$ here is a matrix filter, unrelated to the spatial side $s$. Both finite convolutions have range at most $C n$ and absolute coefficient sums bounded by $C n^3$. This follows by multiplying the finite differences and using the absolute sum bound for $L_n$. On $\mathscr G$ set
$$
       Y_n=\delta t(X\times f),\qquad
       [t(X\times f)]_i=\sum_{j,k}t_{ijk}(X_j\times f_k),
$$
where the convolutions act on the product, without freezing $f$ at the output. With $a_n$ of [the transverse calculation (2)](WILSON_BOCHNER_CELL_SQUARE.md#1-a-local-choice-tending-to-the-desired-multiplier),
$$
      \boxed{\displaystyle
       \mathbb E\|N\|_{\rm HS}^2\ \ge\
          12G_4-\tfrac12-a_n+
             2\mathbb E[{\bf1}_{\mathscr G}\langle q,Y_n\rangle]
                                               - C/n .}              \tag{1}
$$

## 2. Vertical and transverse matrix norms

Use $M_n$ of [the vertical test §2](WILSON_VERTICAL_BOCHNER_COST.md#2-a-bounded-range-dual-test), and $\mathcal T$ of [the original derivative test (2)](WILSON_LOCAL_DERIVATIVE_TESTS.md#1-a-centered-finite-filter) at the coefficients $t_k$ here. For its reference paths choose increasing coordinate order. All ranges and path lengths are at most $C n$. With $\mathcal A=L_n(D^*D)$ using covariant differences, the exact formula is
$$
   M_n=W'+(W')^*-Q W',\quad
        W'=B_f\mathcal A D^*,\quad Q=D\mathcal A D^* .
$$
In this notation $B_f$ is the gauge variation of the field in [the Ward identity (1)](WILSON_VERTICAL_BOCHNER_COST.md#1-exact-ward-identities). As a sum of transported terms with one insertion of $f$, $M_n$ has coefficient sum at most $C n^2$ over offsets and paths, uniformly for every initial link direction. Indeed $I-D^*D/16$ is one half the identity plus the eight orthogonal neighbor transports with weights $1/16$. Every power is an average over paths. Each $D,D^*,B_f$ adds just a bounded number of terms. The analogous absolute sum for $\mathcal T$ is $C n^3$. Squared norms and mixed matrix pairings thus have absolute coefficient sums at most $C n^6$ over pairs of paths and offsets. Each path in such an expansion uses a translated copy of a fixed word, so the normalized spatial sum of each product of two field entries is bounded by $\|f\|^2$ by Cauchy. This bound also covers coinciding offsets and paths. The same counting applies after [the exact trace reduction (2)](WILSON_VERTICAL_BOCHNER_COST.md#2-a-bounded-range-dual-test) for $\langle N,M_n\rangle_{\rm HS}$.

On $\mathscr G$ each transport in the selected frame can be dropped at cost $C n h A$ per word in norm by telescoping. The two $f$ factors in each spatial sum can be brought to the common input or base site with error at most $C n h\|q\|\|f\|$ by telescoping again. Outside the regular event the full expected contribution of the bounded-coefficient expansions is smaller than any fixed inverse power by the relative moment hypothesis. Thus all the frozen norm and trace comparisons above cost $C n^7 h A+O(B^{-1})$ in expectation, by [the energy bound (5)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#4-uniform-averaging-of-the-errors). In particular the calculation of the vertical pairing uses the exact Ward trace **before** this step.

For the frozen vertical computations the error relative to their infinite-order values in [the vertical calculation (3)](WILSON_VERTICAL_BOCHNER_COST.md#3-constant-field-fourier-value) is $O(n^{-1})$ per squared unit field. In fact $W'$ has multiplier $p_n(w) W_0$ and $Q$ has $p_n(w)Q_0$. Every multiplier difference in the trace or norm computation is dominated by $C(1-w/16)^n/w$ per unit list, with integral $O(n^{-1})$ by [the radial estimate (2)](WILSON_FINITE_SPIN_PROJECTION.md#2-quantitative-gaussian-tails). The mixed term with $t_k$ vanishes exactly at frozen coefficients by transversality in both directions. The $\mathcal T$ squared norm there equals $a_n$ per unit norm. Thus
$$
       2\mathbb E\langle N,M_n\rangle_{\rm HS}
                 -\mathbb E\|M_n+\mathcal T\|_{\rm HS}^2
                      =12G_4-\tfrac12-a_n+O(n^{-1}).
$$

## 3. Derivative pairing with growing stencils

Use the [integration by parts (3)](WILSON_LOCAL_DERIVATIVE_TESTS.md#2-exact-integration-by-parts-with-a-small-remainder) on the original law. For clarity the following cost bounds track the terms as $n$ grows.

1. The term where the derivative hits $f_k(y)$, before event restriction, costs $C n^4 h$ in expectation. Each transported increment has root mean squared norm at most $C n h$ by (5) of the quantitative estimates and telescoping. Ordinary derivatives have bounded mean squared norm there, and the coefficient sum is at most $C n^3$. The Ward and covariant connection terms use exactly the same identities as at fixed stencil.
2. The remaining quadratic expressions before expansions have off-event pointwise bound $C n^4 B^2\|f\|^2$, since a path velocity costs its length and a scaled score is bounded by $C B$. Their integrated off-event cost is $O(B^{-1})$ or smaller. On $\mathscr G$ the score expansion costs $C h A^2$ in supremum. With paths of length $C n$ the replacement of the path derivative by its signed count costs $C n^2 h A$ from replacing the factors around each insertion. The transported increment divided by $h$ has norm bounded by $C n A\sqrt{\mathcal E(f)}$, and its error after retaining the ordinary increment and the linear path sum as in [the expansions (4)](WILSON_LOCAL_DERIVATIVE_TESTS.md#3-estimates-for-passage-to-the-common-gauge) is at most $C n^2 h A^2\sqrt{\mathcal E(f)}$. To get the latter bound telescope the products to first order with a remainder from pairs of changes bounded by $C n^2 h^2 A^2$ and use $\|f(\cdot+r)-f\|\le C n h\|q\|$. Thus inserting all these comparisons, including using the base value in the path derivative term, costs at most $C n^5 h A^3$ in expectation.
3. The term containing the product of a linear path sum and the linear score has absolute polynomial coefficient sum at most $C n^4$. The regular-event replacement by its Gaussian second moments costs at most $C n^4(s^{-1/1000}+A^2 h s)$ in expectation by [the tile estimate (2)](WILSON_QUANTITATIVE_SPIN_CONTROL.md#2-tile-estimates-without-a-growing-sobolev-constant). With the path count subtraction it then vanishes **exactly** by [the longitudinal cancellation §3](WILSON_TRANSVERSE_BOCHNER_PAIRING.md#3-cancellation-of-the-path-and-connection-terms). The diagonal displacement coefficient of the connection is zero by oddness.
4. In the remaining term move one difference onto $f$ using $t_k=\delta^*\delta s_k$ by [the summation by parts §4](WILSON_TRANSVERSE_BOCHNER_PAIRING.md#4-the-remaining-derivative-of-f). This yields the pairing of $q$ with the stencil $\delta s_k$ applied to $((d_1^*d_1 X)_j\times f_k)_{jk}$. Freeze $f_k$ there, use $s_k(w I-gg^*)=t_k$, then unfreeze in the expression for $Y_n$. The total cost in norm for these two replacements is at most $C n^4 h A\|q\|$, by the absolute coefficient bound and the shift estimate. The expected pairing error is thus at most $C n^4 h A$.

The sum of all costs is $O(n^{-1})$ in the chosen parameters. This proves the quantitative derivative pairing. Use $\|N\|_{\rm HS}^2\ge 2\langle N,M_n+\mathcal T\rangle_{\rm HS}-\|M_n+\mathcal T\|_{\rm HS}^2$ together with §2 to conclude (1).
