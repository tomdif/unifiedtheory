# Extending the separated Wilson response bound beyond the bare action scale

28 December 2026 · Analytic argument for review · [Earlier quarter-power result](WILSON_SEPARATED_CHARGE_COST.md) · [Finite checks](scripts/wilson_boundary_cooling_checks.py)

## 1. Main conclusion

Consider the actual periodic four-dimensional $SU(2)$ Wilson probability with parameter $\beta$ multiplying half the trace. Use gauge-invariant $|h|\le1$, with $a_i=Q_i h$ where $Q_i$ is identity minus the one-link conditional mean. Use [the critical response conventions](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion) and [the ordered separated statistic](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality). Thus
$$
 \begin{aligned}
 E&=\sum_i\|a_i\|^2>0,\qquad
       q=R^2\|\sum_i a_i\|^2/E,\qquad
       \Delta=\tfrac12 q+2(2D/W-1),\\
 N_R&=\sum_{(i,k)\in\mathcal P}
       \min(|x_i-x_k|^2,R^2)\|Q_i Q_k h\|^2 .
 \end{aligned}
$$
Here $x_i$ is a link midpoint, $\mathcal P$ omits identical, cofacial and consecutive collinear pairs, and $D,W$ refer to the zero-floor quadratic ball of radius $R$. Assume $\beta,R\to\infty$, periods greater than $4R+8$, $\log(16n/E)=O(\beta)$ for $n$ sites, $1/R=o((\log\beta)/\beta)$, $q\to0$ and $2D/W\le1+o(1)$. Then for $0\le\gamma\le3/10$,
$$
   \boxed{\displaystyle
    \liminf\frac{\beta}{\log\beta}
         \left(\Delta-\gamma\frac{N_R}{E}\right)
                         \ge(1-\gamma)\frac{5}{24\pi^2}.}           \tag{1}
$$
In particular this gives a coefficient $7/(48\pi^2)$ when retaining the full mixed allowance $3/10$. The previous argument gave $(1-\gamma)/(6\pi^2)$. The improvement is by a factor $5/4$ **on this response correction**.

The following intermediate conclusion has an extra hypothesis. On every subsequence where the expression on the left of (1) before taking the lower limit is bounded above, for every fixed $A\ge2$ and $0<\alpha\le5/16$ one has
$$
  \boxed{\displaystyle
     \liminf\frac{\beta}{E\log\beta}
       \sum_{A\le |x_i-x_k|\le\beta^\alpha}
             |x_i-x_k|^2\,\|Q_iQ_kh\|^2
                           \ge\frac{2\alpha}{3\pi^2}.}              \tag{2}
$$
For $\alpha\le1/4$ the [original estimate](WILSON_SEPARATED_CHARGE_COST.md#1-the-directly-observable-bound) already works without the extra upper rate. We do not deduce that stronger generality for $\alpha>1/4$ from (1).

## 2. Two different uses of curvature

Take any such subsequence. Since $(\log\beta)/\beta=O(\beta^{-p})$ for every fixed $p<1$, the assumptions of [the quantitative moments](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows) hold, for example with $p=3/4$. Fix
$$
  1/4<\lambda<\theta<v<u<\alpha\le 5/16,\qquad
              4u-1<d<\nu<1/4 .
$$
Put $l=\lfloor\beta^\theta\rfloor$, $M=2^{\lfloor\lambda\log_2\beta\rfloor}$, $t=\lfloor\beta^d\rfloor$. Use [the critical color coefficients](WILSON_CRITICAL_LINK_COLOR.md) $c_i$, normalize their total squared norm to one for the charge argument and take the joint law with densities $|c_i|^2$. We use the following two consequences of [the block estimates (1)](WILSON_CRITICAL_BLOCK_PRICES.md#1-statement).

* With probability tending to one the **largest** original plaquette chord at bases in $B_{4l}(i)$ is at most any fixed positive number. Use the excess list with threshold strictly smaller than the corresponding price, then Markov. This estimate suffices to control the action Hessian for the smoothing operation.
* There is a comparison field $V$ for each root and configuration giving, with probability tending to one and some fixed $\sigma>0$,
$$
        E_{64M}^V(i)\le\beta^{-\sigma},\qquad
        \sum_{k\in B_{4M}(i)}|U_k-V_k|^2\le t^2\beta^{-\sigma},
        \qquad V_k=U_k\quad(k\in B_{\beta^\nu}(i)).                \tag{3}
$$
Here $B_r$ is a maximum-norm cube at the starting vertex, and $E_s^V$ is the sum of **squared chords of faces** of $V$, unrelated to the resampling energy $E$. To construct $V$, leave all tiles meeting $B_{2\beta^\nu}(i)$ untouched. On other tiles meeting $B_{64M+4}(i)$ use minimizers of [the boundary price (1)](WILSON_BOUNDARY_COOLING.md#1-the-price-retained-on-a-block), and leave all intertile links unchanged. Noninternal faces stay fixed since all their internal edges have endpoints on the corresponding boundary. The sum of prices of the untouched inner tiles is bounded by the original sum on a ball of radius $C\beta^\nu$. The remaining prices and the link penalty are bounded by the tile and seam sum on a ball of radius $C\beta^v$. Both have power-decaying means, so (3) follows by decreasing the exponent and applying Markov. The probability events can be defined directly by the two scalar price sums, without a measurable choice of minimizer.

Even though the total original action at scale $M$ diverges in probability, both properties above hold. The comparison field will only be used to choose the infinitesimal rotations. Neither the Wilson measure nor any resampling law is replaced.

## 3. Smoothing with a maximum cutoff

Use the [reduced weights and smoothing](WILSON_SEPARATED_CHARGE_COST.md#2-reduced-weights-at-the-innermost-links) on $F_i$, the positive links based in $B_{2l}(i)$. In brief with $r=|x_i-x_k|$, fixed large $m$ and the normalized full update cost $\mathcal A=o(1)$ of the triples, set
$$
 \begin{aligned}
  \omega_{ik}&=(\sqrt{m^2+r^2}-(m-1))^2\min(1,\ell_\beta e^{r/m}),\\
  \ell_\beta&=k_\beta(\log\beta)/\beta,\qquad
  k_\beta=\min(\log\beta,(\mathcal A+\beta^{-1})^{-1/2}),\\
  P&=\sum_i\sum_{k\in F_i}\omega_{ik}\|Q_k c_i\|^2,\qquad
          f_i=6\beta(L_i+6\beta)^{-1}c_i .
 \end{aligned}
$$
Here $L_i$ is the configuration diffusion in $F_i$ for the original conditional Wilson law. The smoothed triples retain gauge covariance and $\sum_i\|c_i-f_i\|^2=o(1)$, so all the preceding high-probability conclusions hold under their squared weights too.

Choose $\chi_i$ as a smooth cutoff of the maximum face price on $B_{4l}(i)$ divided by $\delta^2$, one up to one and zero from two on. The maximum is Lipschitz in the product metric with constant bounded independently of the number of faces, since each price depends on four links with derivatives at most one. Thus its weak derivative gives $|D\chi_i|\le C_\delta$, and on support every incident chord in the Hessian is at most $2\delta$. The [localized divergence proof](WILSON_LOCAL_COLOR_SMOOTHING.md#3-testing-with-a-cutoff-inside-the-divergence) uses only these properties, with one derivative on the cutoff. Equivalently approximate the maximum at fixed mesh by the smooth function $\epsilon\log\sum_p\exp(S_p/\epsilon)$, whose derivative is a convex combination of the individual derivatives, and let $\epsilon\downarrow0$. The same nested cutoffs at $2\delta,4\delta$ pay the derivative term as in the reduced weights proof since $l^2=o(\beta)$. Therefore
$$
    (1-C(\delta+m^{-1})-o(1))
        \sum_i\mathbb E\chi_i^2\sum_{k\in F_i}\omega_{ik}|D_k f_i|^2
                        \le (6+o(1))\beta P+o(1).                  \tag{4}
$$
The cutoff squared mass tends to one by the first property of §2.

## 4. Applying a rotation built in a different field

Build the [shell rotations](WILSON_SHELL_GAUGE_FRAMES.md#3-interpolation) using $V$ and the [modified scalar cutoff](WILSON_SEPARATED_CHARGE_COST.md#3-gauge-rotations-for-the-reduced-weights), flat through $M_0=\lceil3m\log\beta\rceil$ and logarithmic from there to $M$. For unit root generator $e$, the vertex parameters $b_y(e)$ satisfy $|b_y(e)|\le1$ since the frame maps are contractions. For $k=(y,z)$ one has the exact bound
$$
  |(b_y-\operatorname{Ad}_{U_k}b_z)-(b_y-\operatorname{Ad}_{V_k}b_z)|
                                                 \le2|U_k-V_k|.
$$
Where the rotation meets a differing link, $\omega_{ik}\ge c_m\beta^{2\nu}$ by (3). The extra squared norm in inverse weights is therefore at most $C_m\beta^{-2\nu}t^2\beta^{-\sigma}$ on that event. This is $o(1/\log\beta)$.

For the frame part in $V$ use [the shell cost (3)](WILSON_SEPARATED_CHARGE_COST.md#3-gauge-rotations-for-the-reduced-weights). The sum without the exponential multiplier is at most $C_m(1+\log M)\beta^{-\sigma}$. For $64s+2\le\beta^\nu$ the exponential part uses only original faces. By [the submeasure estimate](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site), on a submeasure losing at most any fixed positive fraction its expectation times $\log\beta$ is bounded by a constant times
$$
                        \frac1{k_\beta}\sum_{s\ {\rm dyadic}}
                                                 s^4 e^{-c s/m}=o(1).
$$
For larger $s$ the exponential dominates the polynomial $\ell_\beta^{-1}$ by (3). Hence the frame and replacement errors in norm are both $o((\log\beta)^{-1/2})$ in probability. The remaining scalar squared cost is $(2\pi^2+o_m(1))/(\lambda\log\beta)$. Use the triangle inequality and take a sequence of events retaining $1-o(1)$ of the smoothed squared mass.

For each fixed field on these events choose the gauge parameters just constructed. The gauge derivative of the original $f_i$ along the **actual** velocity $b_y-\operatorname{Ad}_{U_k}b_z$ is $[e,f_i]$. This is a pointwise combination of the finitely many vertex generator identities. No derivative of the map from $U$ to the comparison field is taken. Apply [the adjoint trace identity](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant) on the events with weight $\chi_i^2$, integrate and use (4):
$$
       8(1-o(1))\le \frac{2\pi^2+o_m(1)}{\lambda\log\beta}
          \frac{(6+o(1))\beta P+o(1)}{1-C(\delta+m^{-1})-o(1)} .
$$
As before the terms at $r<A$ cost $o_A((\log\beta)/\beta)$ in $P$ since $k_\beta\mathcal A\to0$. Elsewhere $\omega_{ik}\le(1+A^{-2})r^2$ and $r\le\beta^\alpha$. Use [conditional Bessel](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling) and $\sum_i\|c_i^{\rm original}\|^2/E\to1$. Take the lower limit, $\delta\downarrow0$, $m\to\infty$, and use arbitrarily large fixed inner radii for a lower bound on the sum starting at $A$. Finally let $\lambda\uparrow\alpha$, choosing all strict exponents beforehand. This proves (2).

## 5. Removing the auxiliary upper rate for the response

The [overlap calculation](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response) gives
$$
  \Delta-\gamma N_R/E\ \ge\
   \big(1-\gamma-O(A^{-2})-o(1)\big)
        \frac1E\sum_{A\le |x_i-x_k|\le\beta^{5/16}}
             |x_i-x_k|^2\|Q_iQ_kh\|^2-O(1/R).
$$
The same proof applies since $\beta^{5/16}=o(R)$, so the endpoint-averaged translation losses have the same uniform relative errors. A violation of (1) would give a subsequence with the scaled left side bounded above and strictly below the proposed constant by a fixed margin. Apply (2) there with $\alpha=5/16$ and send $A\to\infty$. The lower coefficient becomes $(1-\gamma)2(5/16)/(3\pi^2)$, contradicting that violation. This proves (1).

The exponent comes from a specific balance. A box of side $\beta^u$ requires entropy $O(\beta^{4u-d}\log\beta)$ for tiles of side $\beta^d$. Our chart and block estimate permit $d<1/4$, and keeping the entropy $o(\beta)$ requires $4u-1<d$. These two requirements give $u<5/16$. The argument makes no optimality claim. In particular, it leaves a vanishing correction at the physical limit and does not prove the non-strict physical test, the required uniform gap or continuum reconstruction.
