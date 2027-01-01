# A Wilson-specific alternative at the non-strict response threshold

28 December 2026 · Conditional argument for review · [Mixed test](WILSON_MIXED_LINK_CRITERION.md) · [Weighted charge estimate](WILSON_WEIGHTED_COLOR_CHARGE.md) · [Controls](scripts/wilson_critical_wilson_checks.py)

## 1. The open inputs

Use the geometry, order of limits and remaining hypotheses of the [zero-floor physical experiment](WILSON_BALL_RESPONSE_CRITERION.md#5-a-version-with-no-update-floor), including the separate qualitative variance estimate (7) for removal of an atom. Take $\beta\to\infty$, $\log d=O(\beta)$, $\beta=o(R^2)$, $R=ad$ with fixed physical radius $a$ and $d$ ticks per unit. Keep the reference cube comparison, repair, analytic and selected-field reconstruction inputs of that argument. Suppose the following holds on the reference cube:
$$
 \sup_{\rm mixtures}\{\bar D_0-\tfrac3{40}\bar{\mathcal N}
                                  -2I R^6\max_i\bar E_i\}\to0 ,
                  \qquad I=\pi^2/6 .                               \tag{1}
$$
Use precisely the [mixed statistic and mixture convention](WILSON_MIXED_LINK_CRITERION.md#1-a-local-inequality-that-would-suffice). Here the coefficient is at equality and the left side contains no fixed multiple of the patch variance. **This non-strict estimate is itself unproved on the physical family.**

Under these inputs, if there is no common positive selected mass, there must exist a diagonal sequence of ambient tori with gauge-invariant $|h|\le1$ producing the following color triples:
$$
 \begin{gathered}
 a_i=Q_i h,\quad c_i=P_i(\xi_i a_i),\quad E=\sum_i\|a_i\|^2,\quad
 C=\sum_i\|c_i\|^2=(1-o(1))E>0,\qquad \log(16n/E)=O(\beta),\\
 \mathcal A=C^{-1}\sum_{i,k}(1+\min(|x_i-x_k|^2,R^2))\|Q_k c_i\|^2,
 \qquad
             \boxed{\mathcal A\to0,\qquad\beta\mathcal A\to\infty.}  \tag{2}
 \end{gathered}
$$
The [conditional triple $\xi_i$](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response) uses one ordinary Wilson update and no gauge fixing. The triples must satisfy the transverse transport estimate there and flatness of every fixed neighborhood under the law with density proportional to $|c_i|^2$. These are simultaneous requirements on the same sequence.

In particular to get a positive selected mass under the stated other inputs, it would suffice to give a constant $\epsilon>0$ such that every such list with the growth, transverse transport and flatness properties has $\liminf\mathcal A\ge\epsilon$. A stronger, simpler sufficient input is a uniform weighted update inequality at one root for all adjoint-equivariant vectors. No such lower bound has been proved here. The [multiradius calculation](WILSON_WEIGHTED_COLOR_CHARGE.md) proves the second limit in (2), which alone is compatible with the first.

## 2. A diagonal argument that retains the additive errors

Let $H=\sum_i Q_i$ on an ambient torus, $B=R^2 H$, $n$ the number of sites. From (1), the [transport proof](WILSON_MIXED_LINK_CRITERION.md#3-from-joint-changes-to-a-gap-estimate) gives for every real $|h|\le1$,
$$
            4D-\tfrac3{10}\sum_z\mathcal N_z(h)
                 \le 2I R^4\langle h,Bh\rangle+n\,o(1).             \tag{3}
$$
Here $D$ sums the zero-floor responses. The error vanishes at each sufficiently large **fixed** ambient period.

Consider the limiting stochastic spectral measures on the bounded differences $F=(f-\tau_2 f)/2$ of [the physical transfer proof](WILSON_REFERENCE_LINK_GAP.md#3-removing-an-atom-without-assuming-stochastic-memory-loss). The zero atom is excluded by the qualitative variance input and repair as in [the zero-floor proof](WILSON_BALL_RESPONSE_CRITERION.md#5-a-version-with-no-update-floor), independently of any strict response margin. A common excluded interval $(0,c)$ for these measures would therefore give a positive selected mass by the same wave and transfer argument. In its absence, for each large integer $j$ choose a limiting diagonal measure with positive mass in $(0,1/(4j))$, allowing different bounded probes and subsequences for different $j$.

For this measure choose fixed $t_j$ so that $h=e^{-t_j B}F$ has limiting energy $\langle h,Bh\rangle=e_j>0$ and limiting ratio $\|Bh\|^2/\langle h,Bh\rangle<1/(2j)$. Indeed the energy-weighted integral on a compact subinterval of $(0,1/(4j))$ decays more slowly than the tail beyond $1/(3j)$, and $x^k e^{-2t_j x}$ for $k=1,2$ is continuous including at infinity with value zero there. Choose a large ambient period from the subsequence, then a sufficiently fine mesh there to retain energy at least $e_j/2$ and ratio below $1/j$.

Project onto gauge invariants on the whole ambient torus. This preserves the sup bound and commutes with $B$. By the [star bound](WILSON_LINK_RESOLVENT_COMPARISON.md#5-removing-gauge-charges-from-the-physical-test), the discarded fraction of energy is at most $(1+16\beta)/(jR^2)$ since the rates there are at least $R^2/(1+16\beta)$. The new reading, again called $h$, thus has energy at least $e_j/3$ and ratio at most $2/j$ at sufficiently fine mesh.

All these mesh choices are made late enough for $n\,o(1)$ in (3) to be at most $R^4 e_j/j$ in absolute value. This is possible since $n/R^4$ is fixed at fixed period. Also require that the logarithms of that volume factor and of $1+1/e_j$ are at most $\beta$ in their positive parts. Hence $\log(16n/E)=O(\beta)$ since $E=R^{-2}\langle h,Bh\rangle$ and $\log R=O(\beta)$. The choices make no lower-bound assumption uniform in $j$ on the weight of a slow band.

## 3. Retaining a little of the mixed cost

Write $S=\sum_x p(x/R)$, $W=SR^2 E$ and $N_R$ as in [the global mixed estimate](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality). The [explicit overlap proof](WILSON_MIXED_LINK_CRITERION.md#2-an-explicit-constant-for-the-overlap-loss) permits $61/200$ in place of $3/10$ on that global cost, since $61/200<.31$. On this diagonal the spectral and overlap bounds give
$$
      3W-4D+\tfrac{61}{200}R^2 S N_R\le W+o(W).
$$
From (3) and $\sum_z\mathcal N_z\le R^2 S N_R$ we also have
$$
                  4D-\tfrac3{10}R^2 S N_R\le 2W+o(W).
$$
Adding leaves $N_R=o(E)$, so $2D/W\le1+o(1)$. We have reached precisely the hypotheses of [the link moment identities](WILSON_CRITICAL_LINK_MOMENTS.md), with the logarithmic growth condition needed for [weighted flatness](WILSON_CRITICAL_WILSON_FLATNESS.md). The [two-link argument](WILSON_CRITICAL_LINK_COLOR.md) now gives the representation, parallel transport and first limit in (2). The [charge inequality](WILSON_WEIGHTED_COLOR_CHARGE.md) gives the second limit.

This reduces the equality case to a rate question for an adjoint vector with a specific origin. It supplies no numerical mass at equality and makes no claim that arbitrary charged vectors describe the physical spectrum.

## 4. A sufficient test at a single marked link

The charged estimate can be posed on a single patch. Use the **ambient** marginal at a fixed physical period, a marked link $i$ starting at the center and the touching links $F$ of the original cube. Let $Z$ be its plaquette collar. For a real color triple $u(F,Z)$ with $|u|\le1$, require that it omit coordinate $i$, transform by the adjoint at the starting vertex of $i$ and be gauge-invariant at all other interior vertices. Put $w_{ik}=1+\min(|x_i-x_k|^2,R^2)$. Consider the input
$$
 \sup_u\left(\|u\|^2-
       K_{\rm col}\sum_{k\in F}w_{ik}\|Q_k u\|^2\right)
                                         =o(d^{-6}) .               \tag{4}
$$
Here **any fixed finite positive** $K_{\rm col}$ common to the large periods suffices. The rate on the additive error is important. The mean of $u$ is zero even conditionally on the exterior by the gauge action. Coordinate symmetries allow a single fixed direction on isotropic cubes. This is another open inequality.

Indeed $c_i=P_i(\xi_i h)$ since $P_i\xi_i=0$. It omits link $i$, has the required covariance and satisfies $|c_i|^2\le P_i h^2\le1$ by conditional Bessel. It may use all links outside the patch. Given $Z$, draw this additional exterior using an independent seed, held fixed in every update. Interior gauges act trivially on the seed and collar since all links incident to the interior belong to $F$. Integrating (4) over that seed gives the claimed inequality for $c_i$. Sum over the $4n$ choices of marked link. At fixed period $n=O(d^4)$, so
$$
                     C\le K_{\rm col}\,C\mathcal A +o(d^{-2}) .
$$
Choose the diagonal of §2 late enough that this last error is at most $e_j/(jd^2)$, which is possible separately at each chosen period. Since $C\sim E\ge e_j/(3a^2d^2)$ in the sense of the preceding energy bound, this contradicts (2).

A reference-only version follows if (4) is proved there with $o(d^{-96})$ in place of $o(d^{-6})$. In fact the conditional deficit has positive part bounded by one. Multiplying by its positivity indicator on the collar preserves omission and covariance. The [one-block bound](WILSON_LOCAL_RECTANGLE_COPIES.md#1-the-inequality) then gives the ambient error $o(d^{-6})$ after taking the sixteenth root. This more demanding reference version is optional. An exact inequality on every conditional exterior would bypass that loss, but is not assumed in (4).
