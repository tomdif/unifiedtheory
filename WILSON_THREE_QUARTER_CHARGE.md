# Charge cost through radii below the three-quarter power

29 December 2026 · Analytic proof for review · [Earlier estimate](WILSON_TWO_THIRDS_CHARGE.md) · [Remainder and cutoff](WILSON_POTENTIAL_WEDGE.md) · [Checks](scripts/wilson_three_quarter_checks.py) · [Finite algebra](UnifiedTheory/Audit/WilsonThreeQuarterBounds.lean)

## 1. Statement

Use the ordinary periodic four-dimensional $SU(2)$ Wilson law, with coefficient $\beta$ multiplying half the trace. Fix $2/3<v<3/4$, $M=\lfloor\beta^v\rfloor$ and all periods larger than $10^4M$. At a marked link with tail zero let $r_k$ be distance in ticks between its midpoint and that of link $k$. On the positive links $F$ with tails of maximum radius at most $2M$, consider
$$
         G(f)=\mathbb E\sum_{k\in F}(1+r_k^2)|D_k f|^2 .
$$
Here $D$ is unscaled, in the round unit sphere convention. Let $f$ be a real color triple transforming by conjugation at zero and invariant at all other vertices of this patch, with finite first Sobolev norm. As in the [earlier formulation](WILSON_PAIRED_GAUGE_CAPACITY.md#1-a-localized-inequality), only the interior vertex identities out to radius $M+1$ are needed. Take $\mathcal H$ from [the potential estimate §5](WILSON_POTENTIAL_WEDGE.md#5-differentiating-the-remainder-without-a-probability-estimate). Then
$$
   \boxed{\displaystyle
       G(f)\ \ge\left(\frac{4v}{\pi^2}-o(1)\right)
                      \log\beta\,\mathbb E[1_{\mathcal H}|f|^2].}   \tag{1}
$$
The ordinary probability of the complement is $O_N(\beta^{-N})$ for every fixed $N$. For instance if $\|f\|_{2+\eta}/\|f\|_2$ grows at most polynomially for some fixed $\eta>0$, the indicator can be omitted by Hölder with a change to the $o(1)$ term. The attainable coefficients approach $3/\pi^2$. The field-dependent errors were estimated using [a divergence tail](WILSON_SCORE_TAILS.md), [quadratic products](WILSON_SCORE_PRODUCTS.md), [a comparison to auxiliary midpoint data](WILSON_MIDPOINT_FRAME_ERROR.md) and [a cancellation on elementary squares](WILSON_POTENTIAL_WEDGE.md#3-smoothing-the-quadratic-part). Only the ordinary probabilities in this statement involve those tails.

There is a separate consequence for the actual law selected by the first conditional color coordinates, stated in §3. Even if all its mass is retained, the resulting correction in the response goes to zero in physical scaling.

## 2. Integrated rotation estimate

Use $\delta=(3/4-v)/4$, $g=\beta^{-1/2}$, $s\asymp\beta^{1/4-\delta}$ dyadic, $t=s^2$, and the [frame conventions](WILSON_SCORE_TAILS.md#2-conventions-for-the-four-subsequent-estimates). Keep $\epsilon$ sufficiently small compared with $\delta$. As before let $\phi$ be one up to radius $M_0$, zero from $M$ and linear in the log radius between. Use either $M_0=1$ or $M_0=\lceil2\beta^a\rceil$ with $1/2\le a<v$. Put $\Phi_l=\phi_{x(l)}$ in tail coordinates and $W_0=\operatorname{diag}(1+r_l^2)$ including the three tangent directions at each link.

Use the skew block matrix $M^e$ of [the rotation identity (5)–(8)](WILSON_PAIRED_GAUGE_CAPACITY.md#4-the-skew-term-and-its-derivatives) with kernel $G_s$, common frames $O$, and $e'=e$ for any unit color $e$ at the root. Indeed $O_0=I$ on the support of $\chi$. Thus
$$
 M^e_{lk}=1_{k\parallel l}\,G_s(x(l)-x(k))
                  \frac{\Phi_k+\Phi_l}{2}
                         O_l^\top\operatorname{ad}_{e}O_k .
$$
Here $\operatorname{ad}_e u=[e,u]=2e\times u$, and parallel slots have the same positive orientation. We claim, on $T\le2$, the component bound
$$
           |Z_l(M^e)-(M^e D S)_l|\lesssim_* g^2 .                 \tag{2}
$$
The operator $Z$ is exactly (7) there, using unscaled left fields. Its derivative terms carry $g^2$. Differentiating the output frame costs $O_*(1)$ before this factor, by its bounded derivative row and the squared kernel sum $O(\log(2s))$. Differentiating each input frame on its own slot costs $O_*(g)$ after the contraction over colors by [the parallel derivative (5)](WILSON_SCORE_TAILS.md#4-two-consequences), with the scaled derivative there divided by $g$. Hence the sum of these terms costs $O_*(g s^2)=O_*(1)$. The bracket part is supported on the diagonal and costs $O(1)$ before the factor as well. This improves the earlier use of the full absolute sum for the input derivative.

On the support of $\chi$ take field-dependent vertex parameters $O_y b_y=\phi_y(e+[e,\xi_y-\xi_0])$ using the [longer potential](WILSON_POTENTIAL_WEDGE.md#1-approximation-to-be-used). The infinitesimal gauge velocity $V^e_l=b_y-\operatorname{Ad}_{U_l} b_z$ for $l=(y,z)$ then obeys
$$
 O_l(V^e-Z(M^e))_l=(\phi_y-\phi_z)e+\mathcal E_l,\qquad
   |\mathcal E_l|\lesssim_* h_*+g^2 s+g s|\phi_y-\phi_z|+|C_l| ,
$$
where $h_*=g\beta^\delta/s$ and
$$
         C_l=\sum_{k\parallel l}G_s(x(l)-x(k))(\Phi_k-\Phi_l) j_k .
$$
Indeed expanding the adjoint at $W_l$ gives $\Phi_l[e,u_l-\nabla\xi_l]$ in addition to the scalar difference, up to the indicated errors by $|\xi|\lesssim_* g s$. The transformed force term subtracts $\Phi_l[e,(G_s*j)_l]+\frac12[e,C_l]$. The residual has size at most $2h_*$.

For $C_l$ use [the one-difference calculation (4)](WILSON_PAIRED_GAUGE_CAPACITY.md#3-approximating-the-connection-by-a-gradient-and-a-force) with the present $s$. It only uses the small-link bound and $j=d^*d u+O_*(g^2)$. In particular
$$
   |C_l|\lesssim_* g\min(s,s^2/(1+r_l))+g^2s^2,
$$
and it vanishes up to radius $M_0-O(s)-3$ for the larger plateau. For a constant per-slot term, the weighted norm costs $O(M)$, since $\sum_{l\in F}(1+r_l^2)^{-1}=O(M^2)$. The absolute error $g^2s^2$ would pay this factor, giving the power $v-1/2-2\delta$ which is too large.

To keep the spatial decrease, use $j=d^*F_{\rm unit}+O_*(g^2)$ where $F_{\rm unit}=g F_{\rm scaled}$ has size $\lesssim_* g$. On the commutator the undifferentiated $O_*(g^2)$ always carries the factor $|\Phi_k-\Phi_l|$. At $r_l\ge C s+10$ it is at most $C s/(1+r_l)$ on the kernel support, elsewhere at most one. Thus its contribution is bounded by
$$
         O_*\big(g^2 s^2\min(1,s/(1+r_l))\big).
$$
Its weighted norm is $O_*(g^2s^3)$ by the same radial sum as for the first part. In particular use the bound
$$
 \boxed{\displaystyle
     \|W_0^{-1/2}\mathcal E\|_2
        \lesssim_* M(h_*+g^2s)+g s^2+g s+g^2s^3
                                     \lesssim_*\beta^{-2\delta}.}  \tag{3}
$$
This uses the commutator difference on the nonlinear part as well as the linear one.

For $M_0=1$ the scalar difference has squared norm $2\pi^2/\log M+O((\log M)^{-2})$. Use the [integrated commutator proof](WILSON_PAIRED_GAUGE_CAPACITY.md#6-localizing-before-integration) with $U_f=\mathbb E\chi |f|^2$. The skew term costs $C G(f)/\beta$ by the weighted Green bound. The cutoff derivative pairing costs at most $C g s\beta^{-\epsilon}\sqrt{U_f G(f)}$ by (5) of the potential estimate and the one-sided kernel bound. Thus
$$
     8U_f\le \sqrt{8U_f G(f)}
          \left(\sqrt{2\pi^2/\log M}+o((\log\beta)^{-1/2})\right)
                                            + C G(f)/\beta .
$$
Here the squared Hilbert–Schmidt norm of $e\mapsto[e,f]$ is $8|f|^2$, and the scalar difference map is a multiple of an isometry of the color input. The inequality first holds on smooth triples and extends by the Sobolev argument there. Divide through on a subsequence with $U_f>0$ and $G(f)/(U_f\log\beta)$ bounded. The last term divided by $U_f$ vanishes. Squaring proves (1) since $\chi=1$ on $\mathcal H$. If the ratio diverges the conclusion follows directly.

## 3. Effect on the selected response

Use the [symmetric charge hypotheses](WILSON_SYMMETRIC_COLOR_CHARGE.md#1-result-on-the-selected-law) along a subsequence where $\beta(\Delta-\gamma N_R/E)/\log\beta$ is bounded above, with $0\le\gamma\le3/10$. In particular $h$ is the bounded gauge-invariant reading, $Q_i$ subtracts its conditional mean omitting link $i$, $E=\sum_i\|Q_i h\|^2$, and $r_{ik}$ is the midpoint distance. For $1/2\le a<v<b<3/4$ let $p_\beta$ be the probability of the new event $\mathcal H$ under the normalized sum of the squared first conditional color triples with their respective roots. We obtain
$$
  \liminf\left[
     \frac{\beta}{E\log\beta}\sum_{\beta^a<r_{ik}<\beta^b}
            r_{ik}^2\|Q_iQ_k h\|^2
                    -\frac{2(v-a)}{3\pi^2}p_\beta\right]\ge0 .     \tag{4}
$$
For this statement also take $2/3<v<3/4$ as in §1.

Use the [smoothing and reduced weights (3)–(5)](WILSON_PAIRED_CHARGE_SELECTION.md#2-localizing-the-smoothing-for-one-more-step) with $\tau=\epsilon$. The auxiliary face cutoff parameter in that proof is independent of the exponent $\delta$ used here. For its weights $\Omega$ the multiplier is one throughout the varying part of the new plateau, and the scalar difference has squared norm $(2\pi^2+o_m(1))/((v-a)\log\beta)$. In (3) the polynomial loss $\beta^{\epsilon/2}$ from the first part of the inverse-weight bound is harmless. For the exponentially decreasing part with factor $\ell^{-1}$, the profile differences and commutator vanish up to $M_0-O(s)-3$. The other terms cost $O_{*,m}(\ell^{-1/2}(h_*+g^2s))$ in norm, which vanishes by a power since $\ell\ge(\log\beta)/\beta$. For the cutoff use precisely [the one-sided bound](WILSON_PAIRED_CHARGE_SELECTION.md#3-paying-for-the-small-inner-weights), with the present $s$. Its cost
$$
        O_m\left(g\beta^{-\epsilon}
             (\beta^{\epsilon/2}s+\ell^{-1/2}\sqrt{\log(2s)})\right)
$$
is $o_m((\log\beta)^{-1/2})$. The integrated skew pairing costs $O_{m,\delta_{\rm face}}(1/k_\beta)=o(1)$ as there. The ordinary resampling energy of the smoothed list has leading multiplier $6\beta$ on the weighted sum. Hence the [same final division and limits](WILSON_PAIRED_CHARGE_SELECTION.md#4-conclusion), with retained mass at least $p_\beta-o(1)$, prove (4).

Add [the symmetric estimate](WILSON_SYMMETRIC_COLOR_CHARGE.md) below $1/2$ and use the [overlap comparison](WILSON_EXTENDED_CHARGE_COST.md#5-removing-the-auxiliary-upper-rate-for-the-response) on the combined interval. With $a=1/2$ this gives
$$
   \boxed{\displaystyle
     \liminf\left[
       \frac{\beta}{\log\beta}(\Delta-\gamma N_R/E)
        -\frac{1-\gamma}{3\pi^2}\big(2+(2v-1)p_\beta\big)
                                         \right]\ge0 .}            \tag{5}
$$
The base coefficient from the symmetric estimate is unconditional under these response hypotheses. We do not set $p_\beta=1$. Its actual value is needed, since the change of law can have exponentially large density. For example if it tends to one for every fixed $v$, (5) yields at least $5(1-\gamma)/(6\pi^2)$ after the indicated rescaling. The contribution to the original response would still be of order $(\log\beta)/\beta$. Removing that loss and proving the underlying physical response estimate remain open.
