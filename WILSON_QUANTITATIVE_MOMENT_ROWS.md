# Quantitative local moments at the critical response

28 December 2026 · Analytic argument for review · [Qualitative identities](WILSON_CRITICAL_LINK_MOMENTS.md) · [Application](WILSON_CRITICAL_BLOCK_PRICES.md)

## 1. The error that controls all three rows

Use [the critical hypotheses and notation](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) with the four-dimensional $SU(2)$ Wilson law, $|h|\le1$, $a_i=Q_i h$, $E=\sum_i\|a_i\|^2>0$, $H=\sum_i Q_i$. In particular $q=R^2\|Hh\|^2/E\to0$ and $2D/W\le1+o(1)$. Use ordered pairs and vector midpoint displacements $d_{ij}=x_j-x_i$ in ticks, with $\delta_{ij}=\min(|d_{ij}|,R)$. Distinct cofacial pairs are $i\sim j$ and opposite pairs are $j\parallel_* i$. Put
$$
 \Delta=\tfrac12 q+2(2D/W-1),\qquad
 N=\sum_{i\ne j,\ j\not\sim i}\delta_{ij}^2\|Q_j a_i\|^2 .
$$
Thus $N$ includes consecutive collinear pairs. Let $N_R$ be the same sum omitting these pairs, as in [the mixed statistic](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality). Fix $0\le\gamma\le 3/10$. Assume that for $\varepsilon\downarrow0$,
$$
      \Delta-\gamma N_R/E\le C\varepsilon,\qquad 1/R=O(\varepsilon).
                                                                    \tag{1}
$$
No such upper rate for $q$ separately is required. We claim
$$
 \begin{aligned}
  b_i^{(0)}&=a_i+\sum_{j\sim i}Q_i a_j,\quad
  b_i^{(1)}=a_i+\sum_{j\parallel_*i}Q_i a_j,\quad
  b_i^{(2)}=\sum_{j\sim i}d_{ij}\,Q_i a_j,\\
  \boxed{\displaystyle
       N+\sum_{k=0}^2\sum_i\|b_i^{(k)}\|^2\le C'\varepsilon E .}     \tag{2}
 \end{aligned}
$$

Let $X=\sum_z\|A_z h\|^2$, and let $T=\sum_{z,\mu}\|\sum_{i:\mu_i=\mu} p_{zi}a_i\|^2$ be the directional square **before** restoring $R^4$. Here the profile is the quadratic ball averaged at link endpoints, $A_z=R^2\sum_i p_{zi}Q_i$, $Z_z=2A_z(1+A_z)^{-1}$. The [matched overlap proof](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms), retaining the added square, yields for large $R$
$$
       \frac{X-3W+4D}{W}+
       c\frac{T}{R^4 E}+\frac{61}{200}\frac{N_R}E
                  \le\Delta+O(1/R).                               \tag{3}
$$
Indeed the directional square has coefficient $R^4\tau/W$ with $\tau R^2\to1$ and $W\sim(\pi^2/6)R^6 E$. The [global overlap loss](WILSON_MIXED_LINK_CRITERION.md#2-an-explicit-constant-for-the-overlap-loss) permits $61/200<.31$ after normalization. The fixed-displacement errors are $O(1/R)$ after division as in [the response correction](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response), including consecutive pairs by bounded degree. The first term in (3) is nonnegative by [the exact spectral remainder](WILSON_BALL_BOUNDARY_LAW.md#2-recovering-the-mixed-form). Thus it and $T/(R^4 E)$ and $N_R/E$ are $O(\varepsilon)$.

To recover the missing pairs, group each direction in $T$ into layers by the coordinate in that direction. All distinct layers have nonnegative cross terms, since those projections commute and the profile is nonnegative. Within-layer squares are nonnegative. Each consecutive pair across layers has overlap at least $c R^4$, so $N=O(\varepsilon E)$. For each direction put $H_\mu=\sum_{i:\mu_i=\mu}Q_i$. In $T$ replace all profile overlaps by $(\int p^2)R^4$. On the bounded-degree diagonal and cofacial pairs the change is $O(R^3 E)$ by Riemann sums, and the total on the remaining pairs is $O(R^4 N)$ by commutation. This proves $\sum_\mu\|H_\mu h\|^2=O(\varepsilon E)$.

## 2. Testing a row against itself without losing a square root

Fix a scalar row $b_i$ from (2), taking one coordinate at a time. Write $B=\sum_i\|b_i\|^2$ and $L=B+\varepsilon E$. We have $Q_i b_i=b_i$ and
$$
                         \sum_{i,k}\|Q_k b_i\|^2\le C L .           \tag{4}
$$
For $|d_{ik}|\le4$ use the actual norm of $b_i$ and bounded multiplicity. Farther out, commute $Q_k$ through $Q_i$ and use $N$ on all the resulting terms, each occurring a bounded number of times. This proves (4) with $B$ on the right, which is important for the rate.

For any coefficients $|c_i|\le1$, expansion gives $\|\sum_i c_i b_i\|^2\le CL$, since distinct noncofacial inner products equal $\langle Q_j b_i,Q_i b_j\rangle$. Similarly
$$
    \sum_{i\ne j,\ j\not\sim i}\delta_{ij}|\langle b_i,a_j\rangle|
                                                   \le C\sqrt{LN}.
$$
For the full and opposite-only rows, pair $\sum_i b_i$ with $Hh$, or the sums by direction with $H_\mu h$. Removing all noncofacial cross terms costs $C\sqrt{LN}$. The remaining pairing is exactly $B$ in each case. Since $\|Hh\|=\sqrt{qE}/R$, we obtain $B\le C\sqrt{L\varepsilon E}$.

For a first moment row in coordinate $k$ take the smooth odd test $c_{zi}=c((x_i-z)/R)$ of [the growing moment calculation](WILSON_GROWING_MOMENT_TEST.md#4-testing-the-ball), supported in the ball of radius $1/4$ in rescaled coordinates and with $\int c\nabla p=e_k$. Set $b_z=\sum_i c_{zi} b_i$. Expanding as above and counting centers gives $\sum_z\|b_z\|^2\le C R^4 L$. By (3) the sum of squared remainders $\|(A_z-Z_z)h\|^2$ is at most $C\varepsilon R^6 E$. On the support of $c$ the sum over $z,i$ of $\|Q_i Z_z h\|^2$ is $O(R^4 E)$, since $\sum_z\langle Z_z h,A_z Z_z h\rangle\le4W$ and the profile is bounded below there. Pairing with the remainder and using $Q_i b_i=b_i$ for the $Z_z$ term now gives
$$
         R^{-5}\left|\sum_z\langle b_z,A_z h\rangle\right|
             \le C\sqrt{L\varepsilon E}+C\sqrt{BE}/R .
$$
The coefficients $R^{-3}\sum_z c_{zi}p_{zj}$ vanish on the diagonal **exactly** by oddness about the midpoint. Their absolute values are at most $C\delta_{ij}$ by Lipschitz continuity after subtracting the diagonal. On cofacial pairs they equal $d_{ij,k}+O(1/R)$ by interior quadratic expansion and Riemann summation. Thus the left side is the absolute value of $B$ plus an error bounded by $C\sqrt{LN}+C\sqrt{BE}/R$ inside the absolute value. This proves the same $B\le C\sqrt{L\varepsilon E}$ for this row. The inequality $B^2\le C^2(B+\varepsilon E)\varepsilon E$ implies $B\le C'\varepsilon E$, proving (2).

## 3. Tests of size growing with the mesh

For $|f_i|\le C$ and $|v_i|\le C L_0$ with scalar $f_i$ and four-vector $v_i$, assume both omit coordinate $i$. By (2) and conditional centering,
$$
 \begin{aligned}
  \left|\sum_i\mathbb E f_i(a_i^2+
             \sum_{j\sim i}|d_{ij}|^2 a_i a_j)\right|
                                      &\le C'\sqrt\varepsilon E,\\
  \left|\sum_{i,j\sim i}\mathbb E
          [(v_j-v_i)\cdot d_{ij}]a_i a_j\right|
                                      &\le C' L_0\sqrt\varepsilon E .       \tag{5}
 \end{aligned}
$$
Average the first two scalar rows for the first inequality. For the second, swap $i,j$ in half the sum and pair with the first moment row. No continuity with respect to other links is needed.

There is a variant when the tests depend on $i$ but have Lipschitz constant at most $C$ in that coordinate, independent of $L_0$. In each bound add at most $C'(\sqrt\varepsilon+\beta^{-1/40})E$. Indeed in removing $P_i a_j$ the error for multiplier $F_i$ is controlled by conditional centering of $a_i$ and Cauchy–Schwarz, at cost
$$
        C\sqrt E\left(\sum_{i,j\sim i}
            \mathbb E (P_i a_j)^2\operatorname{Var}_i F_i\right)^{1/2}.
$$
Above conditional tilt $\sqrt\beta$ the variance is $O(\beta^{-1/2})$ by concentration on the tilted sphere. At lower tilt the variance is bounded by the squared oscillation. For each pair take a third link $k$ parallel to $i$ shifted transversely outside the shared face directions. It is noncofacial with $j$. Use $G_k=\{|\operatorname{proj}_{U_k^\perp}\Sigma_k|\le\beta^{-2/5}\}$ for the staple sum $\Sigma_k$. Uniformly $P_k 1_{G_k^c}\le C(1+\beta)^{3/2}\exp(-c\beta^{1/5})$ and at tilt of $i$ below $\sqrt\beta$ we have $P_i 1_{G_k}\le C\beta^{-1/20}$ by the [two-dimensional disk calculation](WILSON_GROWING_ROOT_FLATNESS.md#3-weak-conditional-fields-away-from-the-marked-link). Split $P_i a_j$ on $G_k$ and its complement. Conditional Cauchy–Schwarz handles the first part, and for the other drop the tilt indicator and use $a_j=P_k a_j+Q_k a_j$. Summing with the bounded third-link multiplicity gives $O((\beta^{-1/20}+\varepsilon)E)$ for the low-tilt squared sum. This proves the variant. Only the dependence of $F_i$ on $U_i$ enters the variance, so the additional error carries no factor $L_0$.
