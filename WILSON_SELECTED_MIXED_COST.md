# Separated Wilson update costs with no upper rate on the critical response

30 December 2026 (New York) · Proposed analytic argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Weak-fiber test](WILSON_WEAK_FIBER_TESTS.md) · [Outer interval](WILSON_SELECTED_SHELL_SYMMETRY.md)

## 1. A bound on the original reading

Use the ordinary four-dimensional $SU(2)$ Wilson tori at half-trace coefficient $b\to\infty$, $V$ sites, ball radius $R$ in ticks and periods greater than $4R+8$. Write $P_i$ for conditional integration at a positive link, $Q_i=1-P_i$. Let $|h|\le1$ be real and gauge invariant. Use the [zero-floor ball and critical hypotheses](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion)
$$
 E=\sum_i\|Q_i h\|^2>0,\qquad \log(16V/E)=O(b),\qquad
 q=R^2\left\|\sum_i Q_i h\right\|^2/E\to0,\qquad 2D/W\le1+o(1).
$$
Use the [conditional colors](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response) $\bar c_i=P_i(\xi_i h)$ and their normalization $c_i=\bar c_i/\sqrt C$, $C=\sum_i\|\bar c_i\|^2\sim E$. For every fixed $A\ge2$, with $r_{ij}$ the midpoint distance of the ordered links, define
$$
 \begin{aligned}
    U_d(A)&=\frac b{\log b}
       \sum_{A\le r_{ij}<b^d}r_{ij}^2\|Q_j c_i\|^2,\\
    J_d(A)&=\frac b{E\log b}
       \sum_{A\le r_{ij}<b^d}r_{ij}^2\|Q_j Q_i h\|^2 .
 \end{aligned}
$$
For $0<d\le1/2$ assume $\sqrt b=O(R)$. For $1/2<d\le661/1000$ use the [larger box hypotheses](WILSON_SELECTED_SHELL_CHARGE.md#1-result-and-inputs), namely $B=\sqrt b$, $t_B=B^{1/100000}$, $R\ge\exp(200000t_B)$ and shortest period at least $\exp(t_B^3)$. Then our proposed bound is
$$
 \boxed{\displaystyle
  \liminf J_d(A)\ \ge\ \liminf U_d(A)\
    \ge \frac{4\min(d,1/2)+(1280/513)(d-1/2)_+}{3\pi^2}.}           \tag{1}
$$
No upper rate on $q$, $2D/W-1$ or $N_R/E$ is assumed. At $d=661/1000$ the right side exceeds $4/(5\pi^2)$. This also bounds the scaled cost in [the critical-mode alternative](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) under the indicated growth hypotheses, since its weighted sum contains these terms.

The first inequality of (1) is conditional Bessel, $C\|Q_j c_i\|^2\le\|Q_j Q_i h\|^2$, on separated links and $C/E\to1$. For these pairs the latter squared norm is one quarter of [the mean square alternating difference](WILSON_BALL_MIXED_DIFFERENCES.md#3-what-the-cost-measures) across four readings. The proof below tests the cost of $c$ itself. Bounding a response correction alone would not give (1).

## 2. A small fourth norm under selection from a qualitative hypothesis

Fix $0<w<\min(d,1/2)$ and a fixed enlargement factor $C_0$. Denote by $A_Q$ the least counting $\ell^4$ norm of link chords to identity in any gauge on cube $Q$. In the law on roots and fields proportional to $|c_i|^2$ or $|Q_i h|^2$, the cube $\mathcal B_i$ of maximum radius $C_0 b^w$ at the root tail satisfies
$$
          \Pr\{A_{\mathcal B_i}>C' b^{-\eta}\}=o(1),\qquad
                         \eta=(d_0-w)/4,\quad d_0=\min(d,1/2).             \tag{2}
$$
We use the [ordinary disjoint-cube estimate](WILSON_PLANAR_GAUGE_SPARSITY.md#1-an-ordinary-wilson-estimate), which needs no selected-law hypothesis.

Take $u=(w+2\eta+d_0)/2$. Thus $w+2\eta<u<\min(d,1/2)$ and $w+\eta<1/2$. Apply the [general block version of the centered-product test](WILSON_WEAK_FIBER_TESTS.md#1-a-conditional-replacement-for-the-oscillation-hypothesis) with $K=\lfloor b^u\rfloor$. Then $K=o(R)$ since $u<1/2$ and $\sqrt b=O(R)$. The iteration at the end of [the product norm estimate](WILSON_WEAK_FIBER_TESTS.md#3-a-norm-estimate-for-centered-products) is useful here since $K^2/R$ could diverge.

Set $r=\lceil C_0 b^w\rceil$ and use cells of side $D_*=32r$ lattice steps, centered on a grid of step $4r$ in each block as in [the distance construction](WILSON_SELECTED_CHART_DISTANCE.md#2-a-test-with-zero-cost-on-weak-fibers). Take this single length also as the evaluation radius in the potential. At $y$ take the compact set $\mathcal G_y$ of fields with $A_{\mathrm{cell}}\le h_*=b^{-\eta}$, and use
$$
             q_y=\min(1,h_*^{-1}d_m(U,\mathcal G_y)).
$$
The pseudometric is the [weak jump distance](WILSON_WEAK_JUMP_BARRIER.md#1-statement). On $\mathcal G_y$ all plaquette chords are at most $4h_*$, eventually below $1/100$. Bounded overlap at one length gives $\operatorname{Lip}((D_*q_y)_y)\le C b^{w+\eta}$, whose product with $\sqrt{\log(2K)}$ is $o(\sqrt b)$. The same fixed $m$ construction as in the distance proof makes these marks constant on the required weak fibers. Explicitly, omit faces touching the tested link and use the simultaneous face Laplace bound on a sufficiently large fixed number of the remaining rough faces. There are only polynomially many candidate lists. Outside an event of probability at most $e^{-C_1 b}$, adding the six omitted faces leaves at most $m$ rough faces for every choice of that link. Boundary jumps are included.

Every nonzero mark has $A_{\mathrm{cell}}>h_*$. The grid splits into a fixed number of classes with vertex-disjoint cells, by taking each grid index modulo ten. In each class the ordinary estimate with exponent larger than $C_1$ bounds the number of nonzero marks by $O(b^{2\eta})$ outside the allowed exception. Hence $\sum_y D_* q_y^2=O(b^{w+2\eta})=o(K)$. This proves all block hypotheses.

At a core root choose a center within $2r$ in maximum norm, so the target cube lies in the central half of its cell. The probability of a covering mark equal to one is $o(1)$ by the test. For $q_y<1$ the deterministic jump barrier gives product chord distance at most $C_m h_*$ on the central half to a member of $\mathcal G_y$. Use its gauge and $\ell^4\le\ell^2$ on the error. This gives $A_{\mathcal B_i}\le(1+C_m)h_*$. Averaging over translations removes the core condition as in [the distance proof](WILSON_SELECTED_CHART_DISTANCE.md#3-counting-the-cells-and-restricting-their-charts), proving (2). No stretched exponential chart estimate has entered this step.

## 3. Using a bounded subsequence of the statistic itself

It suffices to prove the lower bound for $U_d(A)$ on every subsequence along which it is bounded above. Fix one. For the normalized colors,
$$
   \mathcal A=\sum_{i,j}\|Q_j c_i\|^2=o(1),\qquad
   \sum_{A\le r_{ij}<b^d}r_{ij}^2\|Q_j c_i\|^2=O((\log b)/b).
                                                                    \tag{3}
$$
The first bound is [qualitative stability](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling). The second is just the subsequence choice. In particular this reasoning imposes no upper bound on the response or on the costs outside this interval.

Fix $0<\alpha<\lambda<w<d_0$. Use the [moving color test (6)](WILSON_MOVING_COLOR_TESTS.md#2-inputs-at-one-range-of-radii) on tail radii $2b^\alpha$ through $b^\lambda/2$. Its larger cube at radius $10\lfloor b^w\rfloor$ has the small gauge from (2), decreasing the positive exponent to absorb constants and ensure $2\lambda+2\eta'<1$. Tightness of the fixed inner face chords times $\sqrt b$ follows from [the root estimate (2)](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site).

For $A>2$ use $A$ in place of the fixed inner cutoff $2$ of that test. Here are the details of this change. Take the face cutoff on a cube of radius $\lceil A\rceil+5$ and coordinate paths on the cube of twice this radius. This covers every link with $r_{ij}<A$ and the rectangles used to sort its two paths. The number of such links at each root is $O_A(1)$. On the cutoff each of their transformed chords is at most $C_A K_0/\sqrt b$ with $K_0=\min(\log b,(\mathcal A+b^{-1})^{-1/4})$. Hence the first line of [the derivative estimate (12)](WILSON_MOVING_COLOR_TESTS.md#5-differentiating-the-coefficients) costs $O_A(1+K_0^2)$, and the inner velocity pairing costs $O_A((1+K_0)\sqrt{\mathcal A})=o(1)$. On all remaining links through $3b^\lambda/2$ the second estimate of (3) supplies exactly the weighted input there. The annulus, angular terms and symmetric norm are unchanged.

The mixed conditional coefficient $M_{ij}=P_j[c_i\xi_j^\top]$ is symmetric under exchange and transpose. In the [symmetric Cauchy–Schwarz argument](WILSON_SYMMETRIC_COLOR_CHARGE.md#3-projection-onto-symmetric-arrays) stop at $\|M_{ij}\|^2\le\|Q_j c_i\|^2$. Using the conditional orthogonality of the three coordinates at $j$, we obtain on the chosen subsequence
$$
 \liminf\frac b{\log b}\sum_{b^\alpha<r_{ij}<b^\lambda}
                   r_{ij}^2\|Q_j c_i\|^2\ge\frac{4(\lambda-\alpha)}{3\pi^2}.
                                                                    \tag{4}
$$
The tail annulus lies strictly inside this midpoint interval for large $b$. Send $\alpha\downarrow0$ and $\lambda\uparrow d_0$ with $w$ intermediate. This proves (1) when $d\le1/2$.

## 4. Adding the interval above the square-root radius

For $d>1/2$ apply the [outer exchange argument](WILSON_SELECTED_SHELL_SYMMETRY.md#2-the-retained-square) with $a=1/2$ and $a<v<d$. Only the upper estimate for $P$ there used a rate on the response. With the same weights it now reads
$$
    P\le(1+o_m(1))\sum_{b^{1/2}<r_{ij}<b^d}
                 r_{ij}^2\|Q_j c_i\|^2+o_m((\log b)/b).
$$
Indeed the part at $r_{ij}<A$ costs $O_{A,m}(\ell\mathcal A)=o_m((\log b)/b)$ by $\ell=k_*(\log b)/b$ and $k_*\mathcal A\to0$. From $A$ through $b^{1/2}$ use the $1/\log b$ multiplier and (3). At larger distances take $b_m(r)^2\le(1+o_m(1))r^2$ and note $4M+2<b^d$. The [shell localization](WILSON_SELECTED_SHELL_CHARGE.md#3-localizing-the-field-and-the-anchor) needs only qualitative selection and root tightness, so the rotation and projection estimates apply unchanged. They give
$$
 \liminf\frac b{\log b}\sum_{b^{1/2}<r_{ij}<b^d}
        r_{ij}^2\|Q_j c_i\|^2
                    \ge\frac{1280(d-1/2)}{513\cdot3\pi^2}.
$$
Add (4) on the disjoint inner interval and take its endpoints to their limits. This proves (1) on every required subsequence. For $d=661/1000$ the [overlap comparison](WILSON_SEPARATED_CHARGE_COST.md#4-an-explicit-correction-to-the-critical-response) applied to $J_d(A)$, followed by $A\to\infty$, recovers the [20% improvement](WILSON_SELECTED_SHELL_SYMMETRY.md#1-result-on-the-selected-law) without calling the quantitative moment rows.

## 5. What would need to improve

The bound on the unscaled costs is still of order $(\log b)/b$. In the [critical-mode alternative](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs), a positive lower limit for the unscaled weighted cost would rule out the indicated critical sequence under the remaining inputs. No finite increase of the numerical coefficient in (1) achieves that.

There is also a limitation of the present deterministic force estimates. If $B^{-\kappa}$ bounds the chart and frame errors, $s\asymp B^\sigma$ and the largest shell is $B^p$, the primitive and quadratic errors require
$$
               p-\kappa-\sigma<0,\qquad p+2\sigma-2\kappa<0.
$$
Twice the first plus the second requires $3p<4\kappa$. Thus even taking $\kappa$ arbitrarily close to one from below, this particular power counting cannot cross radius $b^{2/3}$. Progress towards longer intervals needs better control of the smoothed nonlinear force or of the low-frequency remainder. This is a limitation of the bounds in [the force comparison](WILSON_SELECTED_SHELL_CHARGE.md#5-a-skew-tensor-evaluated-on-the-original-law).

The [later estimate using overlapping cubes](WILSON_TILED_MIXED_COST.md) changes the quadratic force estimate by integrating against the selected density. It reaches $b^{.821}$ on the stronger size assumptions. The order of the correction remains $(\log b)/b$.

[Finite identities](scripts/wilson_selected_shell_checks.py) · [Record](data/wilson_selected_shell_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonSelectedShellBounds.lean) · [Replay](scripts/check_wilson_invariant_return.py)

These checks cover selected identities and numerical inequalities. The selection, geometry, analytic passage to growing scales and earlier results used here remain subject to review.
