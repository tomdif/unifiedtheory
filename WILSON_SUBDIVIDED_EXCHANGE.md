# An even exchange test with no loss of physical variance

29 December 2026 · Finite calculation and conditional implication for review · [Disclosure estimate](WILSON_WEIGHTED_RECORD_GRAPHS.md) · [Original exchange identity](WILSON_EXCHANGE_DIRECTIONS.md) · [Bridge criterion](WILSON_BRIDGE_STIFFNESS.md)

## 1. The even sum

Take a single Wilson crossing in the common frame with shared data $I$ as in [the information estimate](WILSON_WEIGHTED_RECORD_GRAPHS.md). Write $X$ for all the links of both slices of this crossing, $Y$ for the independent copy given $I$. If their common conditional density on the two slices is $h_I$, after replacing each link by a path of $m$ factors the single-copy density relative to product Haar is exactly $h_I(\Pi X)$, where $\Pi$ denotes the list of ordered path products. Indeed independent Haar factors have Haar product and the conditional Haar bridge law used there. We now use $X,Y$ also for the lists of factors and explicitly write $\Pi$ for the physical fields. The density is invariant under arbitrary interior path gauges, and under simultaneous terminal gauges of the two slices in one copy.

Record $S_j=(X_j+Y_j)/2$ for each factor, with $r_j=\sqrt{1-|S_j|^2}$. Given the record the exact angular law on the two-spheres of unit vectors $n_j\perp S_j$ has density proportional to
$$
             h_I(\Pi(S+rn))\,h_I(\Pi(S-rn)) .                       \tag{1}
$$
Define, for any real invariant $|f|\le1$ on the physical fields, with $I$ understood,
$$
  C_f=\frac{f(\Pi X)+f(\Pi Y)}{\sqrt2},\quad
  V=\operatorname{Var}(f\mid I),\quad
  \mathcal D_m(C_f)=\frac1m\mathbb E\sum_j |\nabla_{n_j}C_f|^2 .
$$
The reading is even under simultaneous reversal, which exchanges the copies. Its conditional variance given $I$ is exactly $V$. At the lengths of [the Wilson information estimate (2)](WILSON_WEIGHTED_RECORD_GRAPHS.md#1-an-estimate-for-the-ordinary-measure), for any bounded nonnegative $I$-measurable $a$,
$$
       0\le\mathbb E[a V]-\mathbb E[a\operatorname{Var}(C_f\mid S,I)]
                     \le \|a\|_\infty\, o(1) .                      \tag{2}
$$
Apply the estimate to $C_f/\sqrt2$ and use total variance. The bound is uniform over the indicated tests. If the number of factors is increased so $N2^{-2m}\to0$, [the general graph bound (4)](WILSON_FRAME_DISCLOSURE.md#3-from-endpoint-laws-to-arbitrary-readings) gives a relative error $o(1)\mathbb E[aV]$ even for arbitrary square-integrable invariant $f$ and arbitrary invariant priors. The Wilson estimate permits shorter subdivisions and has additive error.

## 2. No gradient loss in the subdivision

For smooth $f$,
$$
                    \mathcal D_m(C_f)
                        =\tfrac13\,\mathbb E\sum_e|\nabla_e f|^2     \tag{3}
$$
with one gradient on each **physical** link in the two slices of one crossing. For a single factor use [the angular calculation (3)](WILSON_EXCHANGE_DIRECTIONS.md#2-a-factor-of-three-without-a-dimension-or-volume-loss). For the sum, the two gradients within the projection have opposite signs. Their expected mixed product is still zero by the independent stabilizer rotations given the two individual factors. The diagonal terms are identical to those of the odd difference. Varying one factor with all others fixed multiplies its variation by fixed unit quaternions on the left and right, an isometry onto the tangent space of the physical link. Thus the squared gradient cost is repeated exactly $m$ times and is canceled by the speed $1/m$. Formula (3) holds separately conditional on $I$.

For $f=H(M,I)$ of the midpoint $M$ of the physical lower and upper fields in the same copy, the two physical gradients are the two tangent projections of half the ambient midpoint gradient. Consequently
$$
                         6\mathcal D_m(C_f)
                              \le \mathbb E|\nabla_M H|^2 .          \tag{4}
$$
The result retains the energy normalization of [the odd test](WILSON_EXCHANGE_STIFFNESS.md#1-one-crossing-and-its-copy). It also avoids the one-third variance factor of [the earlier absolute difference](WILSON_UNSIGNED_EXCHANGE.md#1-an-even-reading-with-a-sharp-variance-lower-bound).

## 3. The exact remaining inequality on this route

In [the bridge problem](WILSON_BRIDGE_STIFFNESS.md#1-one-time-sampled-inside-a-strip), take $D$ ticks per physical unit, $n=\ell D$ for a fixed positive integer $\ell$, pins at $0,3n$, and independent $J$ uniform on $n,\ldots,2n-1$, included in $I$. Use a nonnegative bounded Riemann-integrable weight $a(J/n)$ with integral $A=\int_1^2 a(s)\,ds>\log4$. Assume the period and subdivision conditions of (2), for example at $b\asymp\log D$ on the stated periodic cubes in the mesh limit at each fixed physical period. Then
$$
     \boxed{\displaystyle
       \mathbb E[a(J/n)\operatorname{Var}(C_f\mid S,I)]
                  \le (6 n/b)\mathcal D_m(C_f)+o(1)}               \tag{5}
$$
uniformly on the allowed smooth midpoint tests is sufficient for the bridge defect to vanish. Indeed apply (2), (5) and (4) in that order. One can test just the weighted predictions in [the accumulated bound](WILSON_BRIDGE_STIFFNESS.md#2-the-accumulated-cost-has-no-mesh-factor). Together with the separate local, repair, limiting and reconstruction inputs of that criterion this would give
$$
                m_{\rm sel}\ge\ell^{-1}\operatorname{arcosh}(e^{A/2}/2).
$$
The conditioning is on auxiliary coordinates for a single step. It changes neither the original transfer nor the time pins.

A more demanding sufficient version of (5) is the same conditional inequality on **all even** angular functions at fixed data, integrated with the stated tolerance and test bounds. No sign-changing mode under global exchange has to be controlled in that version. However (2) and (3) show that on the exact image of the sums of two readings, (5) is equivalent, up to uniform vanishing error, to
$$
          \mathbb E[a V]\le \frac{2n}{b}\,
                          \mathbb E\sum_e|\nabla_e f|^2+o(1).
$$
Thus a change of variables alone cannot produce the required spectral estimate. The point of (1)–(4) is to isolate a conditional formulation with even symmetry and to settle the loss of variance under the indicated records. The physical strength in (5) is open.
