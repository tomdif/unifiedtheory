# A lower bound for separated mixed differences of the original reading

28 December 2026 · Analytic argument for review · [Critical response](WILSON_CRITICAL_LINK_MOMENTS.md) · [First color bound](WILSON_QUARTER_POWER_CHARGE.md) · [Interior density](WILSON_ROOT_SCALE_TIGHTNESS.md)

## 1. The directly observable bound

Use gauge-invariant real readings $|h|\le1$ on periodic four-dimensional $SU(2)$ Wilson tori satisfying [the critical hypotheses](WILSON_CRITICAL_LINK_MOMENTS.md#1-hypotheses-and-conclusion), with $\beta\to\infty$, $\sqrt\beta=O(R)$ and $\log(16n/E)=O(\beta)$. Thus $Q_i$ is identity minus the one-link conditional projection, $E=\sum_i\|Q_i h\|^2>0$, and $n$ counts sites. With $d_{ik}$ the scalar distance between link midpoints, for **every fixed** $A\ge2$ and $0<\alpha\le1/4$,
$$
 \boxed{\displaystyle
     \liminf\frac{\beta}{E\log\beta}
         \sum_{i,k:\ A\le d_{ik}\le\beta^\alpha}
                          d_{ik}^2\|Q_iQ_k h\|^2
                         \ \ge\ \frac{2\alpha}{3\pi^2}.}            \tag{1}
$$
The pairs are ordered. They are conditionally independent links given the rest, so each squared norm is one quarter of the [mean square alternating difference](WILSON_BALL_MIXED_DIFFERENCES.md#3-what-the-cost-measures) on four readings. The lower bound cannot be accounted for solely by updating the marked link and its neighbors. The earlier estimate on $\mathcal A$ alone did not imply this.

It suffices to prove (1) with $Q_k c_i$ in place of $Q_iQ_k h$ and $C=\sum_i\|c_i\|^2$ in place of $E$, by [conditional Bessel and $C/E\to1$](WILSON_CRITICAL_LINK_COLOR.md#3-stability-under-resampling). Normalize $C=1$ for the proof. We use the full conclusion $\mathcal A=o(1)$ there, with no prescribed rate.

## 2. Reduced weights at the innermost links

Fix $0<\lambda<\theta<\alpha$. Set $l=\lfloor\beta^\theta\rfloor$, $M=2^{\lfloor\lambda\log_2\beta\rfloor}$. Use the [localized smoothing](WILSON_LOCAL_COLOR_SMOOTHING.md#1-the-localized-inequality) with free links $F_i$ based in $B_{2l}(i)$, giving $f_i=6\beta(L_i+6\beta)^{-1} c_i$. In particular $\sum_i\|f_i-c_i\|^2=o(1)$ and $\sum_i\|D_{F_i} f_i\|^2=O(\beta)$. The joint law with mass $|f_i|^2$ therefore differs in total variation by $o(1)$ from that with mass $|c_i|^2$.

For a fixed large $m$ use, at $r=d_{ik}$,
$$
 \begin{aligned}
    b(r)&=\sqrt{m^2+r^2}-(m-1),\\
    \omega_{ik}&=b(r)^2\min(1,\ell_\beta e^{r/m}),\qquad
           \ell_\beta=k_\beta\log\beta/\beta,\\
    k_\beta&=\min\{\log\beta,(\mathcal A+\beta^{-1})^{-1/2}\}.
 \end{aligned}
$$
Then $k_\beta\to\infty$ and $k_\beta\mathcal A\to0$. Define
$$
        P=\sum_i\sum_{k\in F_i}\omega_{ik}\|Q_k c_i\|^2 .
$$
For $r<A$ the total contribution is $O_{A,m}(\ell_\beta\mathcal A)=o(\log\beta/\beta)$. For $r\ge A$ the weights are at most $(1+A^{-2})r^2$, and everywhere in $F_i$ the distances are at most $\beta^\alpha$ for large $\beta$.

Let $\chi_i$ be the small-action cutoff of the localized smoothing proof with parameter $\delta$. We need
$$
 G_\chi=\sum_i\mathbb E\chi_i^2\sum_{k\in F_i}\omega_{ik}|D_k f_i|^2,\qquad
 (1-C_1(\delta+m^{-1})-o(1))G_\chi
                      \le (6+o(1))\beta P+o(1).                    \tag{2}
$$
Here the weights can be smaller than one. In [the localized divergence proof](WILSON_LOCAL_COLOR_SMOOTHING.md#3-testing-with-a-cutoff-inside-the-divergence), the relative comparison of neighboring square roots still holds since the added log slope has magnitude at most $1/(2m)$. The unweighted estimate for $f_i$ still uses the original, unmodified cost. The divergence proof through (3) there and the bounds following it yield
$$
 (1-C_1(\delta+m^{-1})-O(1/\beta))G_\chi
                \le 6\beta P+C_\delta G_{\chi'}/\beta ,
$$
where $\chi'$ is the same cutoff with $2\delta$ and equals one on the support of $D\chi$. This uses $|D\chi|\le C_\delta$. Apply the estimate again to $\chi'$ using $\chi''$ with $4\delta$. The unweighted bound gives $G_{\chi''}=O(l^2\beta)$ by the maximum weight. Thus the last error in the first bound is $O_\delta(P+l^2/\beta)$, proving (2) for small $\delta$ and large $m$. This extra use of the cutoff avoids any comparison by the reciprocal of the minimum weight.

## 3. Gauge rotations for the reduced weights

Use the construction of [the overlapping shells](WILSON_SHELL_GAUGE_FRAMES.md#3-interpolation). The scalar profile is now constant one through radius $M_0=\lceil 3m\log\beta\rceil$, zero from $M$ on, and $\log(M/r)/\log(M/M_0)$ in between, using Euclidean vertex radius for this profile. Wherever it varies across an edge the weight already equals $b(d_{ik})^2$. The [scalar calculation](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant), summing from $M_0$ in place of one, gives squared cost
$$
             \frac{2\pi^2+o_m(1)}{\log(M/M_0)}
                            =\frac{2\pi^2+o_m(1)}{\lambda\log\beta}.
$$
Indeed the sum of the $O_m(r^{-5})$ errors and two boundary layer errors before dividing by the squared log is $O_m(1)$.

For the variation of the frames at each dyadic scale $s\le M$ we can use $E_{64s}(i)$, the local sum of squared chords at that scale, by [the localized path count](WILSON_TRANSPORTED_FORCE_KERNEL.md#2-the-spatial-identity). Before choosing the paths, the mean squared cost for the frame part alone, in inverse weights, is bounded by
$$
        C_m\sum_{s=1,2,4,\ldots,M}
             (1+\ell_\beta^{-1}e^{-c s/m}) E_{64s}(i).              \tag{3}
$$
Indeed on each shell $1/\omega\le C_m s^{-2}(1+\ell_\beta^{-1}e^{-c s/m})$ for an absolute $c>0$. The two estimates (2) of the shell proof before averaging the maps, including the extra $1/s$ for the interpolation difference, now give (3). Choose a path realization at most its mean for each configuration.

Expression (3) is $o(1/\log\beta)$ in probability under the $|c_i|^2$ law. To see this, keep a submeasure of mass at least $1-3\eta$ as in [the root tightness proof (3)](WILSON_ROOT_SCALE_TIGHTNESS.md#2-tightness-near-the-marked-site), for arbitrary fixed small $\eta$. Since $\lambda<1/4$, all the indicated radii eventually fit in that estimate. The expectation of (3) times $\log\beta$ on the submeasure is at most
$$
        C_{\eta,m}\left(M^4\log\beta/\beta+1/k_\beta\right)=o(1),
$$
using summability of $s^4 e^{-cs/m}$. Apply Markov and then send $\eta$ to zero. This argument transfers to $|f_i|^2$ by total variation. Thus on sets carrying $1-o(1)$ of the mass the full squared operator norm of the gauge velocities in inverse weights is bounded by $(2\pi^2+o_m(1))/(\lambda\log\beta)$ by the triangle inequality. One may choose the vanishing error by a diagonal sequence from convergence in probability.

The same sets retain $1-o(1)$ of the cutoff mass since $\theta<1/4$ by [growing flatness](WILSON_GROWING_ROOT_FLATNESS.md). Apply the adjoint identity as in [the quarter-power proof](WILSON_QUARTER_POWER_CHARGE.md#2-proof), followed by (2). We obtain
$$
    8(1-o(1))\le
       \frac{2\pi^2+o_m(1)}{\lambda\log\beta}\,
       \frac{(6+o(1))\beta P+o(1)}{1-C_1(\delta+m^{-1})-o(1)} .
$$
Send $\delta\downarrow0$ and $m\to\infty$ after the lower limit. The lower bound for the sum in (1), with the normalization there, is at least $2\lambda/(3\pi^2(1+A^{-2}))$. We can use any larger fixed $A'$ instead of $A$ for a smaller nonnegative sum. Send $A'\to\infty$ and then $\lambda\uparrow\alpha$. This proves (1).

## 4. An explicit correction to the critical response

Use $N_R$ for the complete ordered sum of [the mixed difference estimate](WILSON_BALL_MIXED_DIFFERENCES.md#1-the-cost-discarded-in-the-overlap-inequality), and $q,D,W$ for the [zero-floor statistics](WILSON_BALL_BOUNDARY_LAW.md#1-a-signed-limit). Assume further $1/R=o((\log\beta)/\beta)$. Then for any fixed $0\le\gamma\le3/10$,
$$
 \boxed{\displaystyle
   \liminf\frac{\beta}{\log\beta}
     \left[\frac q2+2(2D/W-1)-\gamma\,\frac{N_R}E\right]
                                  \ge\frac{1-\gamma}{6\pi^2}.}      \tag{4}
$$

Here are the error and coefficient checks. In the [overlap proof](WILSON_PATCH_PROFILE_BOUND.md#2-summing-the-translated-forms), the integrals for the quadratic ball and its square have Riemann errors $O(1/R)$ after normalization. For displacement $u$ with $1\le |u|=o(R)$ the translation loss of the site profile is
$$
             I R^2 |u|^2(1+O((1+|u|)/R)),\qquad I=\pi^2/6 .
$$
Indeed use half the translated squared difference, expand the quadratic on the interior and pay the Lipschitz bound on the crossing layer of $O(R^3(1+|u|))$ sites. The squared directional derivative Riemann sum has $O(1/R)$ error uniformly in direction by the bounded derivative inside and the boundary layer. Zero displacement has zero loss. Thus all fixed-displacement errors in the matched coefficients, including any collinear excess, give $O(1/R)$ after normalization by $W$, using bounded degree and $q=O(1)$.

The coefficient of each mixed square in the normalized upper bound for $X_p/W$ is a subtraction of at least $(3/10)\min(d_{ik}^2,R^2)/E$ by [the global overlap loss](WILSON_MIXED_LINK_CRITERION.md#2-an-explicit-constant-for-the-overlap-loss). On $A\le d_{ik}\le\beta^{1/4}$ it is at least $(1-O(A^{-2})-o(1))d_{ik}^2/E$: the four endpoint offsets have mean squared length $d_{ik}^2+1/2$, the matching and directional corrections are $O(R^2)$ before normalization of overlaps, and $\beta^{1/4}/R\to0$. Use the exact inequality $3W-4D\le X_p$, retain the global part with coefficient $\gamma$ and apply (1) with $\alpha=1/4$ to the additional loss on this range. Sending $A\to\infty$ gives (4).

In particular a critical family cannot have both $q=o((\log\beta)/\beta)$ and $2D/W\le1+o((\log\beta)/\beta)$ under this extra size assumption. The [physical diagonal construction](WILSON_CRITICAL_MODE_EXCLUSION.md#2-a-diagonal-argument-that-retains-the-additive-errors) only supplies qualitative convergence. It takes the mesh limit at fixed spectral scale before sending that scale to zero. Nothing here permits imposing either rate on that diagonal. The correction in (4) vanishes in the continuum limit.

## 5. Distribution across powers of the coupling

If $N_R/E=O((\log\beta)/\beta)$, the lower bound can be localized to every fixed interval of log radii. For $0<a<b\le1/4$,
$$
    \liminf\frac{\beta}{E\log\beta}
       \sum_{\beta^a< d_{ik}<\beta^b} d_{ik}^2\|Q_i Q_k h\|^2
                        \ge \frac{2(b-a)}{3\pi^2}.                 \tag{5}
$$
The extra upper bound on $N_R/E$ is automatic when the extra size assumption of §4 holds and $\frac12 q+2(2D/W-1)=O((\log\beta)/\beta)$, by (4) with $\gamma=3/10$.

To prove (5), fix $a<\lambda<\theta<b$ and $0<\tau<1-4a$. In §2 modify the weights by taking
$$
 \omega_{ik}=b_m(r)^2\min\!\left(1,\ell_\beta e^{r/m},
          \beta^{-\tau}\exp((r-\beta^a)_+/m)\right),
 \qquad b_m(r)=\sqrt{m^2+r^2}-(m-1).
$$
The log slope comparison is unchanged. For $r<2$ use the same $\ell_\beta$ estimate. For $2\le r\le\beta^a$, the contribution to $P$ is at most $2\beta^{-\tau}N_R/C$ in the original normalization by conditional Bessel. This is $o((\log\beta)/\beta)$ by the extra hypothesis. All other terms of $P$ lie strictly in the claimed interval for large $\beta$ and have weight at most $(1+o(1))r^2$.

Set $M_0=\lceil 2\beta^a\rceil$. The scalar profile again varies only where the multiplier equals one. In (3) the additional inverse cost on shells $s\le 16\beta^a$ is bounded by $C_m\beta^\tau E_{64s}(i)$ per shell. On larger shells the extra multiplier exceeds one everywhere the comparison uses that scale, since the distances there are at least $s/2-O(1)$. Thus on the submeasure of §3 the additional expected cost times $\log\beta$ is at most $C_{\eta,m}(\log\beta)\beta^{\tau+4a-1}=o(1)$. Now $\log(M/M_0)/\log\beta\to\lambda-a$. The same proof yields (5) by sending $\lambda\uparrow b$.

Equivalently, any finite weak limit on $[0,1/4]$ of the measures putting mass $\beta d_{ik}^2\|Q_i Q_k h\|^2/(E\log\beta)$ at $\log d_{ik}/\log\beta$ for $2\le d_{ik}\le\beta^{1/4}$ dominates $2/(3\pi^2)$ times Lebesgue measure there. Indeed (5) passes to closed subintervals by the upper limit inequality on closed sets, and one can exhaust open intervals from inside. Equality in the total lower bound forces this uniform measure. This controls the distribution over powers of $\beta$, all still far below a physical radius when $\log R$ is proportional to $\beta$.
