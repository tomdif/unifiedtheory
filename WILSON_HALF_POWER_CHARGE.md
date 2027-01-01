# The separated charge bound up to the square-root scale

29 December 2026 · Analytic argument for review · [Prior cube-root bound](WILSON_THIRD_POWER_CHARGE.md) · [Signed curvature](WILSON_PLANAR_GAUGE_SPARSITY.md) · [Selection](WILSON_SELECTED_SQUARE_ROOT_GAUGE.md) · [Finite checks](scripts/wilson_planar_gauge_checks.py) · [Scalar Lean deductions](UnifiedTheory/Audit/WilsonPlanarGaugeBounds.lean)

## 1. The new coefficient

Use the [response hypotheses and definitions](WILSON_EXTENDED_CHARGE_COST.md#1-main-conclusion) on periodic four-dimensional $SU(2)$ Wilson lattices. In particular $|h|\le1$ is gauge invariant, $a_i=Q_i h$ is its residual under a one-link conditional update, $E=\sum_i\|a_i\|^2>0$, $\log(16n/E)=O(\beta)$ for $n$ sites, the periods exceed $4R+8$, $1/R=o((\log\beta)/\beta)$, $\beta\to\infty$. Use the critical assumptions $q=R^2\|\sum_i a_i\|^2/E\to0$, $2D/W\le1+o(1)$ for the [quadratic ball](WILSON_BALL_BOUNDARY_LAW.md#1-a-signed-limit). Set $\Delta=q/2+2(2D/W-1)$. For the ordered separated mixed statistic $N_R$ defined there by the linked [mixed difference proof](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality), and $0\le\gamma\le3/10$, we obtain
$$
 \boxed{\displaystyle
          \liminf\frac{\beta}{\log\beta}\left(\Delta-\gamma N_R/E\right)
                                 \ge\frac{1-\gamma}{3\pi^2}.}      \tag{1}
$$
This is a factor $3/2$ on the previous coefficient. In particular the coefficient at $\gamma=3/10$ is $7/(30\pi^2)$. The unscaled correction still tends to zero.

On any subsequence on which the scaled expression in (1) is bounded above, for every $0<a<b\le1/2$ we have
$$
 \boxed{\displaystyle
     \liminf\frac{\beta}{E\log\beta}
        \sum_{\beta^a<r_{ik}<\beta^b}r_{ik}^2\|Q_i Q_k h\|^2
                          \ge \frac{2(b-a)}{3\pi^2},}               \tag{2}
$$
where $r_{ik}$ denotes Euclidean distance of link midpoints in ticks. The endpoint $1/2$ in (2) is obtained by approaching from below. We do not claim small total action, or even a vanishing connection norm on a fixed multiple of $\sqrt\beta$.

## 2. Preparing the weights and the field

Fix $a<\lambda<\theta<b$, put $l=\lfloor\beta^\theta\rfloor$, $M=\lfloor\beta^\lambda\rfloor$ and take $2\theta<p<1$. Under the upper rate just specified, the [quantitative rows](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows) apply with $\varepsilon=\beta^{-p}$, and their (3) gives $N_R/E=O((\log\beta)/\beta)$ since $61/200>3/10$. By [selection (1)](WILSON_SELECTED_SQUARE_ROOT_GAUGE.md#1-the-weighted-estimate), under the color-squared law there is a gauge $g$ on the cube of radius $8l$ centered at the root with
$$
                   \sum_e |U_e^g-1|^4\le C\beta^{-4\eta}             \tag{3}
$$
with probability tending to one, for a fixed $\eta>0$. This follows by taking $w=\theta$ and using a fixed enlargement. In particular all the smaller cube plaquette chords tend uniformly to zero on this event. We may set the root frame to one by global left multiplication.

Normalize the color triples $c_i$ to total squared norm one. Their unweighted resampling cost $\mathcal A=\sum_{i,k}\|Q_k c_i\|^2$ tends to zero by [color stability](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling). For fixed large $m$ define
$$
 \begin{aligned}
    k_\beta&=\min(\log\beta,(\mathcal A+\beta^{-1})^{-1/2}),\qquad
        \ell_\beta=k_\beta\log\beta/\beta,\\
    b_m(r)&=\sqrt{m^2+r^2}-(m-1),\\
    \omega_{ik}&=b_m(r)^2
           \min\big(1,\ell_\beta e^{r/m},
                         \beta^{-\tau}e^{(r-\beta^a)_+/m}\big),
         \qquad r=r_{ik},\qquad 0<\tau<\min(\eta,1/2).
 \end{aligned}
$$
Use free links $F_i$ based in the cube of radius $2l$, the nonnegative configuration diffusion $L_i$ on these links at fixed exterior, $f_i=6\beta(L_i+6\beta)^{-1}c_i$, and $P=\sum_i\sum_{k\in F_i}\omega_{ik}\|Q_k c_i\|^2$. Then $\sum_i\|f_i-c_i\|^2=o(1)$. The [localized divergence bound](WILSON_EXTENDED_CHARGE_COST.md#3-smoothing-with-a-maximum-cutoff) with a cutoff $\chi_i$ at maximum local face price $\delta^2$ gives
$$
 (1-C(\delta+m^{-1})-o(1))\sum_i\mathbb E\chi_i^2
      \sum_{k\in F_i}\omega_{ik}|D_k f_i|^2
                                 \le (6+o(1))\beta P+o(1).         \tag{4}
$$
The extra plateau changes the log slope of the weight multiplier by at most $1/m$. The [nested cutoff remainder](WILSON_SEPARATED_CHARGE_COST.md#2-reduced-weights-at-the-innermost-links) is $O_\delta(P+l^2/\beta)$, admissible since $\theta<1/2$. By (3) the cutoff and the good-gauge event retain squared mass $1-o(1)$, also after smoothing.

For $r<2$, the part of $P$ is $O_m(\ell_\beta\mathcal A)=o((\log\beta)/\beta)$. For $2\le r\le\beta^a$, conditional Bessel bounds it by $O_m(\beta^{-\tau} N_R/E)=o((\log\beta)/\beta)$. For the remaining terms $r<\beta^b$ and $\omega_{ik}\le(1+o(1))r^2$, with the normalization of the original colors giving $\sum_i\|c_i^{\rm original}\|^2/E\to1$. Hence a lower bound on $\beta P/\log\beta$ carries over to the statistic in (2).

## 3. The root and the outer frame

In the gauge (3) the unmodified inverse-weight frame error satisfies
$$
   \sum_{r\le 2M}\frac{|1-U_k^g|^2}{b_m(r)^2}
      \le C_m (1+\log M)^{1/2}\beta^{-2\eta}                         \tag{5}
$$
by Cauchy. The factor $\beta^\tau$ is harmless. The reciprocal of $\ell_\beta$ at the innermost links requires a more accurate frame there.

Put $s_*=\lceil 6m\log\beta\rceil$. In the cube of radius $s_*$ use the path gauge from the root obtained by changing coordinates in fixed order along shortest segments. Outside use $g$. Write $g'$ for the combined gauge. Each inner vertex frame differs from that of $g$ by at most $C s_*\beta^{-\eta}$, since we can calculate the path product in the $g$ frame. Thus the part of (5) on affected links, including those crossing the interface, is bounded in the new frame by $C_m (1+s_*)^6\beta^{-2\eta}$. After multiplication by $1+\beta^\tau$ this is $o(1/\log\beta)$.

We claim also
$$
      \beta\sum_{r\le 2M}e^{-r/m}|1-U_k^{g'}|^2/b_m(r)^2
                                                 =O_{\Pr_c}(1).    \tag{6}
$$
Outside the inner cube and at its interface this follows from the exponential factor, bounded chords and at most $C(1+r)^3$ links per unit annulus. For an inner link the path gauge gives a loop filled by sliding that link past the ordered segments, canceling backtracks. The number of faces is $O((1+r)^2)$ even using a general coordinate sorting, within a cube of radius $C(1+r)$. The product chord is bounded by the sum of the individual chords, so its square is bounded by a fixed polynomial in $1+r$ times the sum of squared face chords there. Use the [common submeasure estimate (3)](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site). After discarding any prescribed small fraction of the color mass, the mean of $\beta$ times this last sum is at most $C'(1+r)^4$ simultaneously up to these logarithmic radii. The exponentially weighted series converges. Markov and then removal of the discarded mass prove (6). All these high-probability estimates transfer to the smoothed squared law by $L^2$ closeness. The reciprocal weight term from (6) is $O_{\Pr_c}(1/(k_\beta\log\beta))=o_{\Pr_c}(1/\log\beta)$.

## 4. Summing the scalar rotation

Identify the root with zero. For $M_0=\lceil2\beta^a\rceil$ let $\phi$ be one to Euclidean radius $M_0$, zero from $M$, and $\log(M/|y|)/\log(M/M_0)$ in between. Rotate by $b_y(e)=\phi(y)\operatorname{Ad}_{(g'_y)^{-1}}e$ at vertex $y$. The velocity on $k=(y,z)$ is $b_y U_k-U_k b_z$. In the common frame it is the scalar difference times an isometric image of $e$, plus an error of length at most $2|e|\,|1-U_k^{g'}|$. The squared operator norm of the latter map in inverse weights is $o_{\Pr_c}(1/\log\beta)$ by (5)–(6), using
$$
       1/\omega_{ik}\le b_m(r)^{-2}
                      (1+\beta^\tau+\ell_\beta^{-1}e^{-r/m}).
$$
The multiplier is one where $\phi$ changes. By the [radial sum](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant),
$$
           \sum_{k=(y,z)}\frac{|\phi(y)-\phi(z)|^2}{\omega_{ik}}
                          =\frac{2\pi^2+o_m(1)}{(\lambda-a)\log\beta}.
$$
Indeed the summand summed over outgoing directions and multiplied by $\log^2(M/M_0)$ is $|y|^{-4}+O_m(|y|^{-5})$ away from the two boundary layers. These layers only add bounded error before dividing by that logarithm squared.

On sets retaining squared mass $1-o(1)$ the combined map therefore has squared operator norm at most $(2\pi^2+o_m(1))/((\lambda-a)\log\beta)$. Its composition with the weighted differential of $f_i$ is $e\mapsto[e,f_i]$ by gauge covariance. Only the finitely many infinitesimal vertex identities are used at a fixed field. There is no derivative of the selected frames. The squared Hilbert–Schmidt norm of this commutator is $8|f_i|^2$ in the unit quaternion convention. Integrate with the cutoff in (4) to obtain
$$
        8(1-o(1))\le \frac{2\pi^2+o_m(1)}{(\lambda-a)\log\beta}
                   \frac{(6+o(1))\beta P+o(1)}
                        {1-C(\delta+m^{-1})-o(1)} .
$$
Send first $\beta\to\infty$, then $\delta\downarrow0$, $m\to\infty$ and $\lambda\uparrow b$ with intermediate exponents chosen before each mesh limit. This proves (2).

If (1) fails, pass to a subsequence bounded above in its scaled expression below the proposed floor. Apply the [overlap comparison](WILSON_EXTENDED_CHARGE_COST.md#5-removing-the-auxiliary-upper-rate-for-the-response) on the interval in (2) with $b=1/2$. The upper endpoint is $o(R)$ and the lower endpoint tends to infinity. Thus the retained coefficient is $1-\gamma-o(1)$ and the $O(1/R)$ remainder disappears after scaling. Send $a\downarrow0$ to reach a contradiction.

## 5. Where this argument stops

This uses a gauge on the actual unsmoothed Wilson field to rotate the colors. The [inverse-weight capacity obstruction](WILSON_GAUGE_CAPACITY_FLOOR.md#1-capacity-lower-bound) has the same leading cost $4\pi^2/\log\beta$ as the upper construction when $a\downarrow0$ and $\lambda\uparrow1/2$. Thus the coefficient in the rotation cost reaches a natural limit for this method. It gives a vanishing lower correction on the physical trajectory. A nonvanishing physical gap does not follow from (1). In particular [the non-strict response inequality](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs) and exclusion of the critical case still require independent work.

