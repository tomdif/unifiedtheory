# Charge estimates out to powers below two thirds

29 December 2026 · Analytic argument for review · [Two radii](WILSON_TWO_RADIUS_ROTATION.md) · [Skew integration](WILSON_PAIRED_GAUGE_CAPACITY.md) · [Checks](scripts/wilson_rooted_frame_checks.py) · [Finite deductions](UnifiedTheory/Audit/WilsonRootedFrameBounds.lean)

## 1. Ordinary weighted gradient

Use the hypotheses of the [localized gauge inequality](WILSON_PAIRED_GAUGE_CAPACITY.md#1-a-localized-inequality) for the four-dimensional periodic $SU(2)$ Wilson law, replacing $3/5$ by $2/3$. In particular $1/2<v<2/3$, $M=\lfloor\beta^v\rfloor$, all periods exceed $10^4M$, $f$ is an adjoint triple at zero neutral at the other required vertices, and
$$
     G(f)=\mathbb E\sum_{k\in F}(1+r_k^2)|D_k f|^2
$$
uses positive links with tails in the cube of radius $2M$ and midpoint distances from a marked link out of zero. Use the [event and cutoff](WILSON_TWO_RADIUS_ROTATION.md#2-a-second-cutoff) with $\epsilon=(2/3-v)/100$. Then
$$
 \boxed{\displaystyle
       G(f)\ge \left(\frac{4v}{\pi^2}-o(1)\right)
                  (\log\beta)\,\mathbb E[1_{\mathcal H}|f|^2].}       \tag{1}
$$
The limiting coefficient is $8/(3\pi^2)$ as $v\uparrow2/3$. If $\|f\|_{2+\delta}/\|f\|_2$ has at most polynomial growth for some fixed $\delta>0$, Hölder and (4) of the two-radius note permit the full squared mass with an $o(1)$ change.

Here are the changes in the proof, including those needed for smaller weights. Use $\phi$ equal to one through $M_0=1$ or $M_0=\lceil 2\beta^a\rceil$ with $1/2\le a<v$, zero from $M$, logarithmically interpolated. Use the [skew form (5) and divergence (7)](WILSON_PAIRED_GAUGE_CAPACITY.md#4-the-skew-term-and-its-derivatives) with **only** $K=G_s$, the new $O$, and $s\asymp\beta^{1/6}$. Thus the norm bounds (6) there are unchanged and the discrepancy between $Z(M^e)$ and $M^e J$ in each slot is at most $C g^2 s^2$ by the uniform one-link bound from (2) of the two-radius note. The skew form can include links on the plateau. For the gauge velocity $V^e$ set
$$
    e'=O_0 e,\qquad O_y b_y=\phi_y(e'+[e',\xi_y-\xi_0])
$$
on the cutoff support, using the potential at $t\asymp\beta^{1/3}$. Elsewhere use the velocity at the root alone. The support of the velocity and skew corrections is inside maximum radius $3M/2$. With $Y^e=V^e-Z(M^e)$ one has on the support
$$
 \begin{split}
     O_y Y^e_l&=(\phi_y-\phi_z)e'+\mathcal E_l^e,\qquad l=(y,z),\\
     |\mathcal E_l^e|&\le C |e|\left(
         h_*+g A t|\phi_y-\phi_z|+
         g A\min(s,s^2/(1+r_l))\,1_{\{r_l\ge M_0-s-3\}}\right).
 \end{split}                                                       \tag{2}
$$
In the expansion of $b_y-\operatorname{Ad}_{U_l}b_z$ the cross term with $\xi$ costs $C g^2 A^2 t$ and is included in $h_*=\beta^{-2/3+4\epsilon}$. The term with $G_s*j$ from [the split (5)](WILSON_TWO_RADIUS_ROTATION.md#3-splitting-the-two-parts-of-the-hodge-identity) cancels the part of $M^eJ$ with coefficient $\phi_y$. For the other part use the [same difference estimate (4)](WILSON_PAIRED_GAUGE_CAPACITY.md#3-approximating-the-connection-by-a-gradient-and-a-force), absorbing $g^2 A^2s^2$ in $h_*$. No differentiation of $\xi$ in configuration space is used.

Write $W_0$ for the diagonal weights $1+r_l^2$. The operator norm of $e\mapsto W_0^{-1/2}\mathcal E^e$ is at most
$$
       C(M h_*+g A t+g A s^2\sqrt{\log\beta})=O(\beta^{-\rho})
$$
for some $\rho>\epsilon$ by (2) and the four-dimensional radial sums. The leading part is a scaled isometry with squared norm $2\pi^2/\log(M/M_0)+O((\log\beta)^{-2})$. Moreover
$$
   g^2\|W_0^{-1/2} M^e D\chi\|\le C\sqrt\chi\,|e|\,g s/A
$$
by (4) of the two-radius note. Therefore [the integrated commutator inequality (12)](WILSON_PAIRED_GAUGE_CAPACITY.md#6-localizing-before-integration) holds unchanged for $U_f=\mathbb E\chi |f|^2$. With $M_0=1$ this proves (1).

## 2. Conditional resampling at a selected link

Use [the symmetric charge hypotheses](WILSON_SYMMETRIC_COLOR_CHARGE.md#1-result-on-the-selected-law) along a subsequence where $\beta(\Delta-\gamma N_R/E)/\log\beta$ is bounded above. Let $p_\beta$ be the mass of $\mathcal H$ under the normalized sum of squared first conditional triples with their respective roots, as in [the earlier selected estimate](WILSON_PAIRED_CHARGE_SELECTION.md#1-a-bound-with-an-explicit-retained-probability), using now the event at the two radii. For $1/2\le a<v<b<2/3$,
$$
 \boxed{\displaystyle
     \liminf\left[
      \frac{\beta}{E\log\beta}\sum_{\beta^a<r_{ik}<\beta^b}
        r_{ik}^2\|Q_i Q_k h\|^2-\frac{2(v-a)}{3\pi^2}p_\beta
                   \right]\ge0.}                                   \tag{3}
$$
Consequently at $a=1/2$,
$$
 \boxed{\displaystyle
  \liminf\left[\frac{\beta}{\log\beta}(\Delta-\gamma N_R/E)
    -\frac{1-\gamma}{3\pi^2}\big(2+(2v-1)p_\beta\big)\right]\ge0.}    \tag{4}
$$
In particular saturation of the symmetric coefficient forces $p_\beta\to0$ for every fixed $1/2<v<2/3$. If $p_\beta\to1$ for every such $v$, the lower coefficient in (4) reaches $7(1-\gamma)/(9\pi^2)$ in the limit. The statement about the general response is (4) with the actual $p_\beta$.

For the proof, use the larger plateau in §1 and [the smoothing and weights (3)–(5)](WILSON_PAIRED_CHARGE_SELECTION.md#2-localizing-the-smoothing-for-one-more-step) with $\tau=\epsilon$. The larger box still has $M^2/\beta^2=o(1)$, $M=o(R)$ and $2M$ times the fixed geometric factors is below $\beta^b$ eventually. All cutoff events used above imply $T\le2$ on their support, so the face cutoff in the localized smoothing bound is one there. The radial part of (2) is unchanged to leading order for the new weights $\Omega$, since these agree with $r^2(1+o(1))$ on its support. The bound
$$
         \Omega^{-1}_{ll}\le C_m(1+r_l^2)^{-1}
                         (\beta^\epsilon+\ell^{-1}e^{-r_l/m})
$$
applied to the errors costs first $\beta^{\epsilon/2}$ against $O(\beta^{-\rho})$, then $O_m(\ell^{-1/2}h_*)$ plus an exponentially small term at $M_0-s-3$. Both decay by a fixed power since $\ell\ge(\log\beta)/\beta$ eventually. The differentiated cutoff costs at most
$$
    C_m \sqrt\chi\, |e|\,\frac gA
       (\beta^{\epsilon/2}s+\ell^{-1/2}\sqrt{\log(2s)})
                            =o_m(\sqrt\chi\,|e|/\sqrt{\log\beta})
$$
by the [one-sided bound with the row estimate](WILSON_PAIRED_CHARGE_SELECTION.md#3-paying-for-the-small-inner-weights). The integrated skew pairing still costs $O_{m,\delta}(1/k_\beta)=o(1)$ as there. This gives (3) by the same limiting division with $U\ge p_\beta-o(1)$ and localized gradient cost at most $(6+o(1))\beta P$ after taking the auxiliary limits. Add [the symmetric bound (2)](WILSON_SYMMETRIC_COLOR_CHARGE.md#1-result-on-the-selected-law) up to exponent $1/2$ and apply the [overlap comparison](WILSON_EXTENDED_CHARGE_COST.md#5-removing-the-auxiliary-upper-rate-for-the-response) to the union to obtain (4).

The ordinary tail bound in §1 does not justify setting $p_\beta=1$ in (3) or (4). Also, (4) is a correction of order $(\log\beta)/\beta$ before rescaling. A positive lower response on a fixed physical band as in the [band criterion](WILSON_BAND_MASS_CRITERION.md) remains to be shown.
