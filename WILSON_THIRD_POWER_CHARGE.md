# A response correction through the cube-root scale

28 December 2026 · Analytic argument for review · [First extension](WILSON_EXTENDED_CHARGE_COST.md) · [Block iteration](WILSON_RECURSIVE_BLOCK_PRICE.md) · [Finite checks](scripts/wilson_boundary_cooling_checks.py)

**Follow-up, 29 December.** The [signed curvature argument](WILSON_HALF_POWER_CHARGE.md) extends the interval bound to exponent $1/2$.

## 1. Statement

Keep precisely [the response hypotheses and conventions](WILSON_EXTENDED_CHARGE_COST.md#1-main-conclusion). In particular use critical gauge-invariant readings $|h|\le1$ on four-dimensional periodic $SU(2)$ Wilson lattices, $E=\sum_i\|Q_i h\|^2>0$, $\log(16n/E)=O(\beta)$, $1/R=o((\log\beta)/\beta)$, $\beta\to\infty$, $q\to0$, $2D/W\le1+o(1)$, periods greater than $4R+8$. The parameter $\beta$ multiplies half the trace. Then for $0\le\gamma\le3/10$,
$$
 \boxed{\displaystyle
   \liminf\frac{\beta}{\log\beta}
     \left[\tfrac12 q+2(2D/W-1)-\gamma\frac{N_R}E\right]
                         \ge (1-\gamma)\frac{2}{9\pi^2}.}           \tag{1}
$$
Here $N_R$ is [the mixed statistic summed over ordered pairs](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality). With the full allowance $\gamma=3/10$ the coefficient on the right is $7/(45\pi^2)$. With $\gamma=0$ it is $4/3$ times the coefficient of [the bare action argument](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response).

On any subsequence on which the scaled expression on the left of (1) is bounded above, for $0<a<b\le1/3$ one has
$$
   \boxed{\displaystyle
       \liminf\frac{\beta}{E\log\beta}
        \sum_{\beta^a< r_{ik}<\beta^b}
                r_{ik}^2\|Q_i Q_k h\|^2
                       \ge\frac{2(b-a)}{3\pi^2},
         \qquad r_{ik}=|x_i-x_k| .}                                 \tag{2}
$$
All radius exponents here are powers of the Wilson parameter, in lattice ticks. The bound at $b=1/3$ follows by approaching that exponent strictly from below. It makes no assertion of uniformity in the exponents during refinement.

## 2. Keeping the prices small across a hierarchy

Work on such a bounded-above subsequence. The quantitative rows apply with $\varepsilon=\beta^{-3/4}$ and imply $N_R/E=O((\log\beta)/\beta)$ by [the same estimate (3)](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows) with the smaller $\varepsilon=(\log\beta)/\beta$. Choose $a<\lambda<\theta<b$ and $\theta<v<u<1/3$. These exponents are fixed from now on. The large smoothing radius is $l=\lfloor\beta^\theta\rfloor$ and the dyadic rotation radius is $M=2^{\lfloor\lambda\log_2\beta\rfloor}$.

Choose a finite strictly increasing sequence $0<d_0<\cdots<d_J<u$ with
$$
       d_0<1/4,\qquad 4d_j-1<d_{j-1}\quad (1\le j\le J),\qquad
                              4u-1<d_J .
$$
This is possible by [the iteration of exponents](WILSON_RECURSIVE_BLOCK_PRICE.md#3-passing-to-the-next-exponent); if necessary choose $v$ closer to $u$ so $d_J<v$. Set $v_J=v,u_J=u$. For $j<J$ choose
$$
                   d_{j+1}<v_j<u_j<(1+d_j)/4 .
$$
These choices may be made with $u_j<v_{j+1}$ by taking them sufficiently close to $d_{j+1}$. Choose $d_0<\nu_{-1}<1/4$ and, for $0\le j<J$, choose $d_{j+1}<\nu_j<v_j$. If necessary take $\nu_{-1}$ smaller than $v_0$.

Use nested rectangular partitions of the torus, with sides $t_j\asymp\beta^{d_j}$ differing by at most one at each level. Start at level $J$ by dividing each period into intervals of length $\lfloor\beta^{d_J}\rfloor$ or one more, possible since each period exceeds the square of that length. Subdivide each parent as in the block iteration, using the same number of pieces in every parent and axis for each refinement. Thus lengths over the entire level still differ by at most one.

At level $j$ put a mark $P_Q^+$ at each tile center, and a mark of the original price at the base of each face not internal to a tile of that level. The expected total of the level-$j$ marks through any fixed multiple of $\beta^{v_j}$ at the selected root, in both the $|Q_i h|^2$ and the color laws, is $O(\beta^{-\kappa_j})$ for some $\kappa_j>0$. Here is the detailed induction.

* [The block estimate (1)](WILSON_RECURSIVE_BLOCK_PRICE.md#1-a-price-that-can-be-used-again) and [the torus comparison](WILSON_SPARSE_PRICE_ERASURE.md#2-local-sums-with-the-original-wilson-law) give a fixed cap outside probability $e^{-B\beta}$ through radius $8\beta^{u_j}$ for any fixed $B$. The entropy exponent is $4u_j-d_j<1$.
* Use [the inner cutoff and contraction](WILSON_CRITICAL_BLOCK_PRICES.md#4-interior-contraction-for-the-replacement-price) at level $j$ with tile length $t_j$, and with $u_j<1/3<3/8$ so the moment error decays by a power. For the inner loss through $20 t_0$, use the original action through $30 t_0$ and [the ordinary price estimate](WILSON_CRITICAL_BLOCK_PRICES.md#3-interior-contraction-for-ordinary-prices) at exponent $\nu_{-1}$. For $j>0$, bound the inner sum by the preceding level's sum through $C t_j$. Indeed the parent price is at most the sum of the child prices and the internal seams by assembling the child trials, and seams between parents remain seams between children. The enlarged ball includes every such child and face. This costs a power by $d_j<v_{j-1}$. The contraction proves the assertion for the $|Q_i h|^2$ law.
* Transfer the marks outside $8t_j$ by conditional Bessel. For marks closer to the root use the same inner comparison, now in the color law at the preceding level, or the ordinary color estimate at the start. This completes the induction. The proof of the ordinary and excess lists in the cited price argument uses only $u_j<3/8$ for the moment error, $u_0^{\rm raw}<1/4$ for the outer **ordinary** price cap, and no restriction beyond polynomial volume for the excess price cap. In particular the maximum original chord on $B_{4l}$ tends to zero in probability by applying the excess estimate with outer exponent $u$.

## 3. The field used to choose the infinitesimal rotation

Consider level-$J$ tiles meeting $B_{64M+4}$ at the root. For each tile of level $j$ reached in the construction, use its minimizing replacement unless it meets $B_{2\beta^{\nu_{j-1}}}$. In the latter case subdivide it, or leave it unchanged if $j=0$. All links between final tiles stay unchanged. Denote this comparison configuration by $V$. For each final interface, any plaquette crossing it has its internal edges on the retained boundaries, including where the two tiles have different side lengths. More explicitly a face first separated at a parent subdivision is a seam at the child level. Every internal edge of that face in a child is incident to the boundary there and remains on the boundary of any further descendant containing it. This face keeps its original price, which is counted at the child level.

At the top the considered tiles fit inside a constant multiple of $\beta^{v_J}$. At lower levels the considered tiles fit in a constant multiple of $\beta^{\nu_j}$ because the parent met that smaller box and $d_{j+1}<\nu_j$. Unchanged bottom tiles are covered by the original estimate through a multiple of $\beta^{\nu_{-1}}$. By the finite sums of power bounds in §2, there is a $\sigma>0$ such that, outside a set of vanishing probability in the color law,
$$
 \begin{aligned}
   E^V_{64M}&\le\beta^{-\sigma},\qquad
               V=U\ \text{on links based in }B_{\beta^{\nu_{-1}}},\\
   \sum_{k\ \text{replaced at level }j}|U_k-V_k|^2
              &\le C\beta^{2d_j-\sigma},\qquad
           r_{ik}\ge c\beta^{\nu_{j-1}}
                 \ \text{on such links}.
 \end{aligned}                                                       \tag{3}
$$
Here $E^V$ sums squared face chords. For the first line the radii $\nu_{j-1}$ are increasing: $\nu_{-1}$ may also be taken below $d_1$ if $J\ge1$, and one can choose $\nu_j<d_{j+2}$ whenever $j+2\le J$ by taking $\nu_j$ sufficiently close to $d_{j+1}$. These choices preserve the strict inequalities in §2. The second line uses the quadratic penalty of each selected trial, together with the rule excluding inner tiles at that level. All events can be defined by the scalar price bounds before any choice of a minimizer.

## 4. Charging a single interval of powers

Use the [maximum cutoff and smoothing argument](WILSON_EXTENDED_CHARGE_COST.md#3-smoothing-with-a-maximum-cutoff), on the original links, with the following weights. Write $r=r_{ik}$, $b_m(r)=\sqrt{m^2+r^2}-(m-1)$ and use the same $\ell_\beta=k_\beta\log\beta/\beta$ there with $k_\beta\to\infty$ and $k_\beta\mathcal A\to0$. Take $0<\tau<\sigma/2$ and
$$
           \omega_{ik}=b_m(r)^2
           \min\big(1,\ell_\beta e^{r/m},
                         \beta^{-\tau}e^{(r-\beta^a)_+/m}\big).
$$
The extra plateau keeps the relative slope bound on the square root. Thus (4) of the first extension holds with these weights. Normalize the color squared mass to one. For $r<2$ the cost in $P=\sum_i\sum_{k\in F_i}\omega_{ik}\|Q_k c_i\|^2$ is at most $C_m\ell_\beta\mathcal A=o((\log\beta)/\beta)$. For $2\le r\le\beta^a$ the cost is $O(\beta^{-\tau}N_R/E)=o((\log\beta)/\beta)$ by conditional Bessel and the bound of §2. The remaining terms have $r<\beta^b$ since $\theta<b$, and $\omega_{ik}\le (1+o(1))r^2$.

Use the [shell rotations with $V$](WILSON_EXTENDED_CHARGE_COST.md#4-applying-a-rotation-built-in-a-different-field). The scalar cutoff now stays constant one to $M_0=\lceil2\beta^a\rceil$ and decreases logarithmically to zero at $M$. It varies only at full weights. Its squared cost is $(2\pi^2+o_m(1))/((\lambda-a)\log\beta)$. The extra factor in inverse weights contributes at most $\beta^\tau$ times the unmodified frame cost **without** the exponential term, since the inverse of a minimum is a maximum bounded by a sum. By (3) the frame contribution in squared norm is bounded up to $C_m$ by
$$
     (1+\beta^\tau)(1+\log M)\beta^{-\sigma}
             +\ell_\beta^{-1}\sum_{s\ {\rm dyadic}\le M}e^{-c s/m} E^V_{64s}.
$$
The last term is $o(1/\log\beta)$ in probability by [the original tightness estimate](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site) for $64s+2\le\beta^{\nu_{-1}}$, and by exponential damping for the rest, exactly as in the first extension. The additional squared error passing from $V$ to actual $U$ in the velocity has bound
$$
           C_m\sum_{j=0}^J\beta^{\tau+2d_j-2\nu_{j-1}-\sigma}
                                                   =o(1/\log\beta)
$$
by (3), since the exponential damping of the innermost weights has already ended on every differing link. Both estimates transfer to the smoothed squared mass by total variation.

The same adjoint identity, with the scalar log length $\lambda-a$ in place of $\lambda$, now gives
$$
             \liminf\frac{\beta P}{\log\beta}
                                     \ge\frac{2(\lambda-a)}{3\pi^2}
$$
after taking the small-action cutoff parameter down to zero and the weight regularization $m$ to infinity. The upper bounds on the three contributions to $P$ and conditional Bessel prove (2) on sending $\lambda\uparrow b$.

## 5. What remains

To obtain (1) suppose a subsequence stays a fixed distance below its right side. It satisfies the upper bound needed for (2). As in [the final overlap argument](WILSON_EXTENDED_CHARGE_COST.md#5-removing-the-auxiliary-upper-rate-for-the-response), retain coefficient $\gamma$ on all pairs and a further $1-\gamma-o(1)$ on $\beta^a<r_{ik}<\beta^{1/3}$. This uses $\beta^{1/3}=o(R)$, the divergence of the lower radius and the fixed-displacement error $O(1/R)$. Apply (2) and let $a\downarrow0$. The resulting lower bound is $(1-\gamma)2/(9\pi^2)$, a contradiction. This removes the extra rate from (1).

The estimate establishes a proposed correction of order $(\log\beta)/\beta$. A positive constant by summation of comparable charges would require order $\beta$ logarithmic length, whereas the interval here has length only $(\log\beta)/3$. The recursion for surface costs converges to exponent $1/3$, so continuing it without changing the estimates will not supply the required length. The [non-strict physical inequality, qualitative zero-atom exclusion and reconstruction assumptions](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) remain open, as does the continuum mass gap.
