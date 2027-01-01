# A cube-only sufficient condition in terms of energy fluctuations

27 December 2026 (New York) · Conditional argument for review · [Spatial fluctuation proof](WILSON_SPATIAL_FISHER.md#4-the-symmetric-four-cube) · [Lifting the complete spectrum](WILSON_SPECTRAL_LIFT.md) · [Clock variance](WILSON_CLOCK_VARIANCE.md)

## 1. Assumptions and result

Use the [common-coefficient rectangular extraction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/exterior.md#1-rectangles-in-the-mesh-limit) above a finite reference side, the determinant inputs of [the lift](WILSON_SPECTRAL_LIFT.md#5-why-the-rectangular-determinants-meet-the-assumptions) and all sectors. Write $E_i(P)$ for the physical transfer energies in Perron units on the spatial $P$ cube. At **the same** time $P$ let
$$
 X_i=P E_i(P),\quad Y(P)=\log\sum_i e^{-X_i},\quad
       p_i=e^{-X_i-Y(P)},\quad H(P)=Y(P)+\mathbb E_p X,\quad
       V(P)=\operatorname{Var}_p X .
$$
In particular $V(P)$ is the dimensionless heat capacity with spatial size held fixed during the temperature derivative. The rectangular inputs supply these quantities as limits at fixed sizes including the time derivatives. No large-size limits are used in defining $V$.

Here is an **open sufficient condition** on these ordinary cubes. For some $P_0$ above the reference scale require
$$
    \boxed{\displaystyle \int_{P_0}^\infty
            \left(\sqrt{\frac{V(P)}{1+H(P)}}+
                       \frac{V(P)}{1+H(P)}\right)
                                      \frac{dP}{P}<\infty .}        \tag{1}
$$
A condition not using the entropy on the right is convergence of the same integral with both denominators replaced by 1. For example $V(P)=O((\log P)^{-2-\epsilon})$ for any $\epsilon>0$ suffices. One may also use the ratio $V/(1+H)=O((\log P)^{-2-\epsilon})$. The tests here are statements about the extraction at the actual reference tunings.

Under (1) the diagonal thermal entropy converges to $\log k$ for a fixed positive integer $k$, and at a sequence of arbitrarily large sizes both the time-$P$ and the time-$P/2$ Perron-normalized traces on that spatial cube tend to $k$. With the additional [finite-rank propagation K1381–93](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/sign/thermal_seed.md) and [selected field hypotheses A198–200](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/finite_rank.md), this gives a positive gap above zero. The latter step allows a finite-dimensional vacuum sector. For a route to the single-state lattice criterion without the higher-rank propagation, the additional sign test in §3 suffices.

## 2. The entropy bound

Take the starting scale large enough that the [cube estimate (5)](WILSON_SPATIAL_FISHER.md#4-the-symmetric-four-cube) with $r=5/3$ applies. Set
$$
    B(P)=1+\sup_{3P_0/5\le q\le P}H(q),\qquad
    v(P)=V(P)/(1+H(P)).
$$
Since $\sqrt{a+b}\le\sqrt a+\sqrt b$, that estimate gives
$$
  \left|\frac{dH}{d\log P}\right|
     \le4 V(P)+3\sqrt{29V(P)B(P)}
     \le B(P)\big[4v(P)+17\sqrt{v(P)}\big].                       \tag{2}
$$
Integrate and take the running maximum to get
$$
     B(P)\le B(P_0)
       \exp\!\left[\int_{P_0}^{P}
                       (4v+17\sqrt{v})\,d\log q\right].
$$
Thus $H$ is bounded and by (2) has finite total variation in log size on the tail. Write $H_\infty$ for its limit. The earlier-time pressure estimate in the same proof, applied with any fixed $r>1$, now gives
$$
                   Y_P(P/r)\le r^3\sup_{P/r\le q\le P} H(q)        \tag{3}
$$
for all sufficiently large $P$. Indeed $rY_P(P/r)-Y_P(P)\le(r^4-1)\sup H$ and $Y_P(P)\le H(P)$. Here $Y_P(t)$ denotes the log trace at time $t$ with spatial side $P$. Also the bulk-subtracted log partition on the symmetric cube tends to $H_\infty$. To see this use $q(\infty)=0$ for the diagonal pressure above bulk and integrate $q'(P)=-4H(P)/P^5$ to obtain $P^4q(P)=4\int_1^\infty H(Pu)u^{-5}\,du$.

## 3. Quantization and the physical implication

By integrability choose $P_j\to\infty$ with $V(P_j)\to0$. The vacuum atom is at least $e^{-\sup H}$. Its term in the variance gives $(\mathbb E X)^2\le e^{\sup H} V$. Hence $Y(P_j)\to H_\infty$ and $\mathbb E X^2\to0$. By (3) with $r=4$,
$$
                 \mathbb E e^{3X/4}=e^{Y_P(P/4)-Y_P(P)}\le C.
$$
Consequently $e^{X/2}$ is uniformly integrable, so $Y_{P_j}(P_j/2)-Y(P_j)\to0$. Both traces tend to $e^{H_\infty}$. To see directly that this number is an integer put $u_i=e^{-X_i}$. The difference of traces is $\sum_i(\sqrt{u_i}-u_i)\to0$. The sum of the $u_i$ for $u_i\le1/4$ is bounded by this difference. For $u_i>1/4$, $1-u_i\le3(\sqrt{u_i}-u_i)$. Hence the time-$P_j$ trace differs by a vanishing amount from the integer count above $1/4$.

Apply K1381 with this one $k$ and with sufficient aspect allowance. Fix **one** $P_j$ so both limiting traces are within half its positive tolerance. At fixed $P_j$ the clock $P_j/2$ is interior. The common-coefficient rectangular convergence gives the actual inequalities at the integer clocks for all sufficiently fine meshes in the extraction, before using propagation to the growing physical references. K1382 gives a rate $c/P_j$ up to rounding above at most $k$ states. For the trace bound needed by A198 use **the finite-mesh bound** from the proof of K1385, on the half-sized cube and then extending three lengths by pressure monotonicity, exactly as in [A218](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/three.md#2-proof-and-tolerances). This avoids using (3) at a moving size. A199–200, including the second-direction or relativistic hypothesis, then excludes an open interval of positive energy. The uniformity and ordering must hold on the same field extraction. This conclusion by itself allows more than one vacuum.

Alternatively suppose along such a sequence the mesh lower limit of the supremum covariance of a sign on one cut with the same sign on its opposite cut is bounded above by a fixed number **strictly below $1/\pi$**. Then [the cosine comparison](WILSON_CUT_COSINES.md#1-the-ratio-test) gives $1\le 1/k+(\pi/2)\limsup D_{\rm sign}$ using the preceding two trace limits, so $k=1$. The half-clock purity now tends to one. Apply [the single-state criterion](WILSON_ENTROPY_SEED.md#1-results) at one fixed size and [the selected-field argument](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) with those hypotheses. This alternative does not use K1381 for $k>1$.

## 4. Measuring only opposite pairs near the cube

Keep the hypotheses of [the clock variance estimate](WILSON_CLOCK_VARIANCE.md) for the following implication. Use there the covariance of a real symmetric function of the pair of complete cuts at $0,w/4$ with its opposite translate, bounded in absolute value by one before taking covariance. At each spatial cube of side $P$ assume a common bound $D(w)\le d(P)\le10^{-12}$ on the mesh lower limits of the covariance suprema for a dense set of clock lengths in
$$
            \left|w/P-1\right|\le 1/4096 .
$$
A sufficient additional hypothesis is now
$$
                     \boxed{\int^\infty \sqrt{d(P)}\,d\log P
                                                        <\infty .} \tag{4}
$$
For instance any fixed power decay in $\log P$ strictly faster than the second power suffices. The measurements are confined to a fixed small range of aspect ratios. Earlier time *bounds* in this deduction use pressure comparisons, with no covariance hypothesis at those earlier times.

Indeed $M_1=1+Y_P(P/8)-Y_P(2P)\ge1$. The clock variance proof requires only $|w/P-1|\le1/(4096\sqrt{M_1})$. It gives $V(P)\le10^{13} d(P)M_1$. By (3) without uniform boundedness yet, $M_1\le 512 B_1(P)$ for $B_1(P)=1+\sup_{P_0/8\le q\le P}H(q)$. Thus
$$
   \left|\frac{dH}{d\log P}\right|
     \le B_1(P)\left[4C d(P)+17\sqrt{C d(P)}\right],
                         \qquad C=512\cdot10^{13}.
$$
Start sufficiently far above the reference for all the earlier-time inputs. The same integration proves boundedness of $H$, and now (1). At $w=P$ include the exact cube in the covariance hypothesis to invoke the single-state alternative. Testing the mean of two equal signs bounds their opposite single-cut covariance by $2d(P)$ since the cross terms are nonnegative. Even a separate single-cut sign hypothesis as in §3 suffices.

A narrower interval $|w/P-1|\le b(P)/4096$ with $0<b(P)\le1$ is enough if (4) uses $\sqrt{d(P)}/b(P)$ in place of $\sqrt{d(P)}$ **and** $d(P)/b(P)^2$ is integrable in log size. To see this enlarge the parameter $M_1$ in the proof of the clock variance estimate to $M_1/b(P)^2$. It is only used as an upper bound on the log-trace difference and to choose the clipping and tilting scales. The resulting interval fits and the previous argument uses $d(P)/b(P)^2$ throughout.

The conditions in §§1 and 4 eliminate the inverse-area covariance rate in [the exact-cube approach](WILSON_MEAN_CUBE_ENTROPY.md) at the price, for the covariance version, of a small neighborhood of periods. The [one-shape comparison](WILSON_CURVATURE_BARRIER.md) instead allows a small absolute covariance bound on an interval of aspect ratios growing with size. None of these conditions establishes the missing dynamical suppression for the actual Wilson law.
