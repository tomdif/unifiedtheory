# A finite loop experiment in one bounded physical region

27 December 2026 (New York) · Conditional physical implication for review · [Walls](WILSON_CELL_WALL_REDUCTION.md) · [Gauge](WILSON_WALL_GAUGE.md) · [Smoothing](WILSON_WALL_COVER.md) · [Records](WILSON_WALL_LOOP_RECORDS.md) · [Geometry checks](WILSON_WALL_CELL_CHECKS.md) · [Operator checks](WILSON_WALL_OPERATOR_CHECKS.md)

## 1. The test

Use the original periodic fine $SU(2)$ Wilson cubes and the $n^4$ overlapping box geometry of [the wall calculation](WILSON_CELL_WALL_REDUCTION.md). Use any one row of [the physical threshold table](WILSON_LOCAL_CUBE_CRITERION.md), always with $0<\gamma<1$. Retain that theorem's analytic and reconstruction assumptions. Assume $b=O(\log D)$ at large cutoffs, as in the fixed-$B$ calendar.

Let $J_0$ be the rounded boundary list, $J_i^{\rm out}$ the list on the outside wall graph $W_i$ **including** $J_0$, and $\mathcal J$ the union of all of these with the rounded full wall list. The superscript distinguishes the exterior observations from the static boundary even at the zero grid index. Use the length-at-most-ten half-traces of [the record construction](WILSON_WALL_LOOP_RECORDS.md), rounded down at resolution $D^{-64}$. This is a single finite-valued joint distribution drawn from the original large system, with $O_{n,L}(D^3)$ readings. Use operators on its real functions
$$
      \widehat P_i=\mathbb E[\,\cdot\,\mid J_i^{\rm out}],\qquad
      \widehat K=\sum_i (1-\widehat P_i),\qquad m=n^4 .
$$
The sufficient **open estimate** is
$$
 \boxed{\displaystyle
    \overline{\lim}\ \sup_{|A(\mathcal J)|\le1}
       \{\gamma\langle A,\widehat K A\rangle
                                    -\|\widehat K A\|^2\}=0.}        \tag{1}
$$
Use the original ordered mesh and volume limits. The conclusion is the mass bound from the chosen row. Only the rounded law occurs in (1). One need not know the exterior spatial cuts, the effective action, or the conditional density at any exceptional set of boundary values. The finite probabilities still need to be those of the true system. This test has not been proved for Wilson.

It is **not** assumed that the rounded projections commute for nonneighboring updates. The inference first goes back to the unrounded model. The original Wilson projections there have the required commutation.

## 2. A proof by transporting a violating test

Suppose the fine test fails. Along a sequence with a fixed positive deficit there are real wall readings $f$ bounded by one, invariant under the interior gauges, with $d(f)\ge d_0>0$ in the notation of [the gauge proof](WILSON_WALL_GAUGE.md). Take a fixed $k$ as in [the covered sweep](WILSON_WALL_COVER.md#1-testing-a-violation-using-only-words-that-refresh-everything). Conditional on $Z=z$ put $\phi_z=f(z,\cdot)$, and write $d_z$ for the pinned deficit. By (1) there and the fact that the operators preserve the outer boundary,
$$
          \mathbb E_z\, d_z(C_{k,z}\phi_z)
              \ge c_0=\frac{d_0^2}{16m^2}(1-\gamma/m)^{2k}>0.      \tag{2}
$$
We need a reading whose dependence on **outer orientations within one rounded bin** is controlled. The original $f$ need not have this property.

Call a boundary good if it passes the boundary tests in [the coordinate proof](WILSON_WALL_LOOP_RECORDS.md#2-measurements). In every $J_0$ bin of positive good mass choose one good $z_*$ and one corresponding $\phi_*=\phi_{z_*}$ with its deficit in (2) at least the conditional good-bin average minus $c_0/8$. This is possible by averaging. Use interior-invariant Borel versions of the raw readings, available by compact group averaging. Align any good $z$ of this bin to $z_*$ by the rule there, extending the gauge by identity on the other vertices. Denote aligned data by $z',u'$ with $u$ the active wall links. Define a new reading on the true wall field,
$$
                        H(z,u)=(C_{k,z'}\phi_*)(u') .
$$
Use zero on bad boundaries or ignored bins. The alignment is determined by $z$ alone. In particular on the same bins its actual projection $P_iH$ on the exterior is obtained by applying $P_{i,z'} C_{k,z'}$ to $\phi_*$ in aligned coordinates, by conditional gauge equivariance. This is why all active entries can be smoothed while the exterior is handled by a separate selection.

For $v=C\Delta\zeta^{-4}$ in that coordinate proof the aligned outer links are within $2v$ apiece. Equation (3) in [the covered sweep](WILSON_WALL_COVER.md#3-change-of-the-pinned-deficit) bounds the change in the selected conditional deficit by $O_{k,m,L}(bD^3v)=o(1)$. The bad boundaries cost $o(1)$ by the finite probability bound and $|d_z|\le m+m^2$ on bounded tests. Integrating (2) after the selection gives $d(H)\ge 7c_0/8-o(1)$.

On configurations good on all the graphs, compare two points with the same $\mathcal J$ value. By [boundary alignment (3)](WILSON_WALL_LOOP_RECORDS.md#4-aligning-several-graphs-to-the-same-boundary) and interior gauge invariance they may be compared in aligned coordinates to accuracy $C v/\zeta$ per link. Equation (2) of the smoothing proof bounds the variation of $H$ on such points by
$$
                     O_{k,n,L}(b D^3\Delta\zeta^{-5})=o(1).
$$
For $P_i H$ use only equality of $J_i^{\rm out}$ and the second line of the same estimate on the held links. The interior gauge on the exterior graph extends to the whole graph. Both statements use the very same $\phi_*$ throughout a bin. Thus there exist bounded real $A(\mathcal J),A_i(J_i^{\rm out})$, each of modulus at most one, satisfying
$$
                \|H-A\|_2=o(1),\qquad \|P_iH-A_i\|_2=o(1).
$$
Indeed choose one good value where available in each finite bin, use zero elsewhere and apply (1) of the coordinate proof to the excluded set.

By the nested conditioning identity $\widehat P_i H=\widehat P_i P_i H$ on the original space, where $\widehat P_i$ here simply conditions on the rounded exterior. Hence
$$
               \|\widehat P_i A-P_i H\|_2
                      \le\|A-H\|_2+\|P_i H-A_i\|_2 .
$$
Summing the finitely many errors gives $\|\widehat K A-JH\|_2=o(1)$ for the true wall generator $J$. Therefore the rounded test has a positive deficit along the same sequence, contradicting (1). This proves sufficiency. In particular the argument handles the possibility of fine readings that depend discontinuously on the unrounded boundary.

## 3. Only binary tests, with longer sampling

Using just the rounded joint law, pick a box index uniformly, retain $J_i^{\rm out}$ and resample the full list conditionally on that retained list. Use fresh independent sampling randomness at each step, starting in the true law. The transition is $T=1-\widehat K/m$, reversible with spectrum in $[0,1]$. Let $p_j(A)$ be the probability that a bit of the full list differs after $j$ steps. Take
$$
                 l=\left\lceil\frac{3m}{2\gamma}\right\rceil .
$$
An alternative sufficient open estimate is
$$
              \overline{\lim}\ \sup_{A\ \mathrm{bit}}
                          [p_{2l}(A)-1.02p_l(A)]=0.                \tag{3}
$$
Indeed [the binary operator bound](WILSON_DECISION_SPECTRUM.md) with its [checked constants](WILSON_DECISION_BOUNDS.md) at $T^l$ excludes spectral weight on $(.49^2,1)$ for bounded readings in every weak limit. Since $(1-\gamma/m)^l\le e^{-3/2}<.49^2$, spectral weight of $\widehat K$ in $(0,\gamma)$ is then excluded by continuity on every compact subinterval. Integrating $x(\gamma-x)$ on $[0,m]$ gives (1) by the usual sequence of witnesses argument. For $n=6,\gamma=99/100$ the lags are $1964$ and $3928$ and the resulting mass lower bound would be $\log(21/20)/L$.

Testing a few individual Wilson loops does not verify either supremum. The estimates concern arbitrary joint readings on a growing number of short loops in a fixed physical region.
