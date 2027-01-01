# A longer interval of separated charges when the root sees regular rectangles

29 December 2026 · Conditional analytic result for review · [Force correction](WILSON_PAIRED_GAUGE_CAPACITY.md) · [Unconditional half-power estimate](WILSON_HALF_POWER_CHARGE.md) · [Checks](scripts/wilson_paired_gauge_checks.py) · [Scalar deductions](UnifiedTheory/Audit/WilsonPairedGaugeBounds.lean)

## 1. A bound with an explicit retained probability

Use exactly the [hypotheses of the half-power estimate](WILSON_HALF_POWER_CHARGE.md#1-the-new-coefficient), on a subsequence with
$$
       \frac{\beta}{\log\beta}(\Delta-\gamma N_R/E)
                              \quad\text{bounded above},\qquad
                    0\le\gamma\le 3/10.
$$
In particular $a_i=Q_i h$ for the conditional update residual $Q_i$, $E=\sum_i\|a_i\|^2$, and the adjoint triples $c_i$ are the [first conditional coordinates](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response). Normalize their total squared mass to one. Denote their joint probability on roots and configurations by $\nu$. For any
$$
              1/2\le a<v<b<3/5
$$
let $p_\beta=\nu(\mathcal H)$ for the event at exponent $v$ in [the force argument §2](WILSON_PAIRED_GAUGE_CAPACITY.md#2-a-differentiable-common-frame). Use $\epsilon=(3/5-v)/100$ in that event. Then
$$
 \boxed{\displaystyle
   \liminf\left[
       \frac{\beta}{E\log\beta}
           \sum_{\beta^a<r_{ik}<\beta^b}
                   r_{ik}^2\|Q_iQ_k h\|^2
              -\frac{2(v-a)}{3\pi^2}\,p_\beta\right]\ \ge 0.}       \tag{1}
$$
Taking $a=1/2$ and adding the earlier disjoint interval gives
$$
 \boxed{\displaystyle
   \liminf\left[
        \frac{\beta}{\log\beta}(\Delta-\gamma N_R/E)
          -\frac{1-\gamma}{3\pi^2}\big(1+(2v-1)p_\beta\big)
                                    \right]\ \ge 0.}              \tag{2}
$$
Thus any sequence saturating the earlier lower bound must put asymptotically **all** its color mass off $\mathcal H$, for each fixed $1/2<v<3/5$. Ordinary Wilson probability of that complement is smaller than every inverse power of $\beta$. This implication is unconditional under the indicated response and growth hypotheses. Replacing $p_\beta$ by one in the general estimate is an additional input. Even that replacement gives a correction tending to zero before rescaling.

## 2. Localizing the smoothing for one more step

Use $M,M_0,s,g,A,T$ and the larger plateau profile from [the rotation proof](WILSON_PAIRED_GAUGE_CAPACITY.md#3-approximating-the-connection-by-a-gradient-and-a-force), with $M_0=\lceil 2\beta^a\rceil$. Indices of these quantities and other root-specific functions are suppressed. The free links have tails of maximum radius $2M$. There is room for the larger rectangle cube since $1/R=o((\log\beta)/\beta)$. Fix large $m$ and small $\delta>0$. Use
$$
 \begin{gathered}
  \mathcal A=\sum_{i,k}\|Q_k c_i\|^2=o(1),\quad
  k_\beta=\min(\log\beta,(\mathcal A+\beta^{-1})^{-1/2}),\quad
  \ell=k_\beta(\log\beta)/\beta,\quad \tau=\epsilon,\\
  b_m(r)=\sqrt{m^2+r^2}-(m-1),\\
  \omega_{ik}=b_m(r)^2\min(1,\ell e^{r/m},
                    \beta^{-\tau}e^{(r-\beta^a)_+/m}),\qquad r=r_{ik},\\
  P=\sum_i\sum_{k\in F_i}\omega_{ik}\|Q_k c_i\|^2,\qquad
  f_i=6\beta(L_i+6\beta)^{-1} c_i .
 \end{gathered}                                                       \tag{3}
$$
Here $L_i$ is the nonnegative configuration diffusion on free links only. By the [quantitative rows](WILSON_QUANTITATIVE_MOMENT_ROWS.md#1-the-error-that-controls-all-three-rows), $N_R/E=O((\log\beta)/\beta)$. The contribution to $P$ at $r<2$ is $O_m(\ell\mathcal A)=o((\log\beta)/\beta)$. For $2\le r\le\beta^a$ use conditional Bessel to get $O_m(\beta^{-\tau}N_R/E)$. On the rest $b_m(r)^2\le(1+o(1))r^2$, all distances are below $\beta^b$, and the original total squared color mass is $(1-o(1))E$. Hence
$$
 P\le \frac{1+o(1)}E\sum_{\beta^a<r_{ik}<\beta^b}
                   r_{ik}^2\|Q_i Q_k h\|^2
       +o((\log\beta)/\beta)=O((\log\beta)/\beta).
$$

Let $\zeta_\delta$ be one when the largest face price $1-\operatorname{Re}U_p$ on the cube of radius $4M$ is at most $\delta^2$ and zero from $2\delta^2$, with derivative bounded by $C_\delta$. Set $G_\delta=\sum_i\mathbb E\zeta_\delta^2\sum_{k\in F_i}\omega_{ik}|D_k f_i|^2$. The [localized divergence calculation](WILSON_LOCAL_COLOR_SMOOTHING.md#3-testing-with-a-cutoff-inside-the-divergence) with the [reduced weights](WILSON_SEPARATED_CHARGE_COST.md#2-reduced-weights-at-the-innermost-links) gives
$$
       (1-C(\delta+m^{-1})-o(1))G_\delta
                   \le 6\beta P+C_\delta G_{2\delta}/\beta .
$$
This one-step inequality uses only local weight ratios and bounded cutoff derivative. Apply also at $2\delta$ and $4\delta$. Since $G_{8\delta}\le C M^2\beta$ by the unweighted resolvent estimate, the final remainder is $O_\delta(M^2/\beta^2)=o(1)$. Thus
$$
   (1-C(\delta+m^{-1})-o(1))G_\delta\le(6+o(1))\beta P+o(1).          \tag{4}
$$
Also $\sum_i\|f_i-c_i\|^2=o(1)$ by the unweighted estimate. No general small-action assertion at radius $M$ is used. The cutoff $\zeta_\delta$ equals one on $T\le2$ for large $\beta$, since every unit face is tested.

## 3. Paying for the small inner weights

Write $\Omega=\operatorname{diag}(\omega_{ik})$ including the color multiplicity. Two observations suffice for the residual estimate. First, on the varying part of $\phi$ the multiplier in (3) is exactly one for large $\beta$. Formula (10) of the rotation proof holds for these weights with the same leading coefficient, since $b_m(r)^2=r^2(1+O_m(r^{-1}))$ there. Second,
$$
  \omega_{ik}^{-1}\le C_m(1+r^2)^{-1}
                         (\beta^\tau+\ell^{-1}e^{-r/m}).             \tag{5}
$$
For the first term in (5), the square-root loss $\beta^{\tau/2}$ on the error in [the velocity estimate (9)](WILSON_PAIRED_GAUGE_CAPACITY.md#5-the-velocity-that-remains) is absorbed. Indeed the largest bulk power is at most $v-3/5+2\epsilon$ before that loss, up to logarithms. For the second term the part with nonzero profile difference or nonzero $C_l$ is exponentially suppressed since its radius is at least $M_0-s-3$. The constant per-slot errors cost at most
$$
             C_m\ell^{-1/2}(E_*+g^2s^2\log\beta)
                  =O_m(\beta^{-1/10+2\epsilon}\log\beta)
$$
in norm. In total, uniformly on $T\le2$,
$$
         \|e\mapsto\Omega^{-1/2}Y^e\|_{\rm op}^2
                \le \frac{2\pi^2+o_m(1)}{(v-a)\log\beta}.          \tag{6}
$$

For the integrated skew term $\Omega\ge c_m\ell W_0$, so its absolute pairing with the commutators in [the localized identity](WILSON_PAIRED_GAUGE_CAPACITY.md#6-localizing-before-integration) costs at most
$$
             C_m G_\delta/(\beta\ell)=O_{m,\delta}(1/k_\beta)=o(1).
$$
The cutoff derivative uses the one-sided bound
$$
       \|\Omega^{-1/2} M^e\|\le
          C_m(\beta^{\tau/2}s+\ell^{-1/2}\sqrt{\log(2s)}) .
$$
Indeed use (5) and the one-sided Green estimate for the first term. For the second, each block row of $M^e$ has squared Hilbert–Schmidt norm at most $C\log(2s)$ by summing the inverse fourth power up to $s$, and the exponential in (5) is summable. Since $|D\chi|\le C\sqrt\chi/(g A)$, the norm bound on $g^2 M^e D\chi$ after dividing by $\sqrt\chi$ and applying $\Omega^{-1/2}$ is
$$
       O_m\left(\frac{g}{A}
         (\beta^{\tau/2}s+\ell^{-1/2}\sqrt{\log(2s)})\right)
                     =o_m((\log\beta)^{-1/2}).
$$
Both pairings use derivatives only on $T\le2$, hence (4) applies. In particular they require no derivative of any choice of exceptional configurations under the selected law.

## 4. Conclusion

Set $U=\sum_i\mathbb E\chi_i |f_i|^2$. We have $U\ge p_\beta-o(1)$ by $L^2$ closeness. By (6) and the skew estimates,
$$
       8 U\le \sqrt{8 U G_\delta}\,
            \sqrt{\frac{2\pi^2+o_m(1)}{(v-a)\log\beta}}+o_{m,\delta}(1).
$$
Pass to subsequences with $U$ convergent. For a positive limit use (4), divide and square. For a zero limit (1) is automatic. Sending $\delta\downarrow0$ and $m\to\infty$ gives (1). To obtain (2), add [the half-power bound (2)](WILSON_HALF_POWER_CHARGE.md#1-the-new-coefficient) from any fixed exponent $a_0>0$ below $1/2$ to $1/2$. Use the [overlap comparison](WILSON_EXTENDED_CHARGE_COST.md#5-removing-the-auxiliary-upper-rate-for-the-response) on the union with the new interval. Both intervals lie at diverging distances $o(R)$, giving coefficient $1-\gamma-o(1)$ there and nonnegative remainder apart from $O(1/R)$. Take $a_0\downarrow0$ last.

For example, if $p_\beta\to1$ for each fixed $v$, the new coefficient in (2) approaches $2(1-\gamma)/(5\pi^2)$. To apply this to fully selected readings one would need control of long rectangles or a weaker substitute under their squared mass. The available bound $\log(16n/E)=O(\beta)$ permits exponentially large densities. The ordinary tail bound in the rotation proof does not by itself control such a change of law.

