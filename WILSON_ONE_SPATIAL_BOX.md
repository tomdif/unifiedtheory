# A fixed threshold at just one physical spatial size

27 December 2026 (New York) · Conditional proof for review · [Local time inequality](WILSON_CLOCK_FEEDBACK.md) · [Folded predictions](WILSON_FOLDED_PREDICTIONS.md) · [Physical passage](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion)

## 1. What suffices

Use the ordinary periodic four-dimensional $SU(2)$ Wilson transfer at the same bare coefficient as the large reference box on each mesh. Use the common-coefficient trace series and the approximation, translation and reconstruction inputs of the [physical passage](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). We give a sufficient test at **one fixed spatial cube of side $P$**, without moving any spatial eigenvalue, summing covariances over a range of spatial sizes or using a bounded log-trace slope.

Take an integer $N\ge3$. On that spatial cube require convergence of the Perron log trace $Y(t)$ in physical time from $P/(32768N)$ through a neighborhood of $3P$, and
$$
                         Y(P/16)\le10^{4N}.                         \tag{1}
$$
As usual the earlier trace bound can be taken with slack on the lattice. In a rectangular extraction with the [one-reference estimates A6, A68](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#5-restoring-finite-periods), take $N=\lceil\log P\rceil$ at sufficiently large physical $P$. Then $P/(32768N)$ eventually exceeds the reference threshold and $Y(P/16)=O(P^2)$ by pressure monotonicity. The latter comparison just uses the bound at the $P/16$ cube and the volume ratio $16^3$.

Use time periods
$$
              P/8\le t\le 3P,\qquad
                    g_s/s\ \longrightarrow\ 1/(100N),
$$
where $s$ is the time period in ticks, $16\mid s$, $g_s$ is even and $s$ divided by the mesh frequency tends to $t$. The spatial side in ticks is fixed across these comparisons at each mesh. At the target $t=P$ include an exact lattice cube, choosing its period divisible by 16. Write $m=s/2$ and measure the covariance of a symmetric event $E$ on
$$
            A=(X_0,X_{m-g_s}),\qquad B=(X_m,X_{s-g_s}).
$$
Use the complete spatial cuts and independent spatial gauge invariance on each. Our **open Wilson estimate** is
$$
 \boxed{\displaystyle
     \liminf_{\rm mesh}\sup_E
        [\Pr(A\in E,\ B\in E)-\Pr(A\in E)^2]\ \le\ 2.5\cdot10^{-37}} \tag{2}
$$
at $P$ and on a dense subset of the indicated time interval. The supremum is taken on the actual mesh. Equivalently the supremum for symmetric real readings bounded by one is at most $d=10^{-36}$ in lower limit, by [the positive pairing argument](WILSON_SHORT_CUT_SIGNS.md#2-extracting-both-tests-from-one-pair-of-arcs). The gap between the pairs is at least $P/(800N)$ in the physical limit, and the largest aspect ratio is eight. The constant in (2) was chosen for arithmetic slack.

Then on that extraction $z(P)/z(P/2)^2>.9369$ with strict slack. For the selected field conclusion impose the hypotheses with the **same finite $P,N$** on all required extractions of the large references. The result is a selected gap at least $1/(30P)$ under the stated hypotheses. In particular with the one-reference input, any convergence of the statistic to zero as $P$ increases along even a sparse sequence of physical sides, uniform in the tested times and references, suffices. The test need succeed at only one of those sides.

## 2. Controlling the second derivative in the middle

Write $V(t)=t^2Y''(t)$ and $q=10^{11}d=10^{-25}$. Use intervals $J_0=[P/4,7P/4]$ and, for $0\le j<N$,
$$
         r_j=\frac{(j+1)^{-2}+1/N}{100},\qquad
      J_{j+1}=[\,e^{-14r_j}\inf J_j,\ e^{14r_j}\sup J_j\,] .
$$
They are within the tested interval since $\sum r_j\le .03$, $e^{.42}<1.53$ and $1.75e^{.42}<3$. Also $r_j\le1/32$ and $-\log(1-10r_j)\le14r_j$. A window of relative radius $10r_j$ about any $t\in J_j$ therefore lies in $J_{j+1}$. All earlier traces down to $r_j t/32$ are available by the preceding lower bound.

Put $W_j=\sup_{t\in J_j}V(t)$. Apply [the local inequality (1)](WILSON_CLOCK_FEEDBACK.md#1-a-bound-using-only-nearby-curvatures) at $r=r_j$, using bridge inclusion from the single measured pair of arcs since $r_j>1/(100N)$. This gives
$$
                W_j\le q\,[10^4(j+1)^4+W_{j+1}].                    \tag{3}
$$
For the starting bound, if $X_i=tE_i$ under the thermal probabilities at $t\in J_N$, then
$$
       \Pr(X_i>x)\le\min(1,e^{Y(t/2)-x/2}).
$$
The notation here means a random thermal index $i$. Integrating $2x$ against this tail gives $\mathbb E X_i^2\le4Y(t/2)^2+8Y(t/2)+8$. Thus $W_N\le10^{10N}$ by (1). Iteration yields
$$
          W_0\le10^4 q\sum_{j=0}^{N-1}q^j(j+1)^4+q^N W_N
                          <2\cdot10^{-21} .                        \tag{4}
$$
The series is bounded by $(1-16q)^{-1}$ and the last term by $10^{-15N}$. Starting with wider windows and then narrowing the increments in log time keeps the factor $r_j^{-2}$ out of the final bound at the innermost scale.

## 3. Recovering the vacuum

Put $y(u)=Y(Pu)$ and use its tangent $\ell$ at one. On $[1/4,7/4]$ we have $0\le y''(u)\le16W_0$, so
$$
             0\le y(u)-\ell(u)\le 4.5 W_0<10^{-20}.
$$
The slope is still unrestricted. At $t=P$ bridge inclusion gives the quarter-period covariance bound $D\le d$ in lower limit. The [folded comparison (1)](WILSON_FOLDED_PREDICTIONS.md#1-a-dimension-free-bound) now gives
$$
              1-e^{-y(1)/2}\le4\sqrt d+2d+300(10^{-20})^{1/4}
                        <.0031 .
$$
Hence $y(1)<.0063$. Since $y(7/4)\ge0$, the same tangent estimate implies $-y'(1)\le4(y(1)+10^{-20})/3$. Consequently
$$
       y(1/2)\le y(1)-\tfrac12y'(1)+10^{-20}<.011,\qquad
               z(P)/z(P/2)^2\ge e^{-.022}>.9369 .
$$
At this fixed physical $P$ take the fine spatial side to be $2n$ ticks. The strict bound passes to all sufficiently fine meshes on the extraction. Apply [the purity implication (1)](WILSON_ENTROPY_SEED.md#1-results) and its [signed spectral estimate](WILSON_ENTROPY_SEED.md#signed-spectral-mass) with $2n$ divided by the mesh frequency tending to $P$. Use the stated common-coefficient and physical field passage, with a strict interior energy band for rounding. This gives the rate in §1.

The inference has two distinct uses of the measurements. The time windows bound changes of thermal slope, and the one cube converts a nearly affine log trace into a bound on the whole excited weight. No numerical size at which (2) holds has been found. In particular (1) or the existence of a refining field alone is not a proof of a positive gap.
