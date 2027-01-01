# Positive weight at almost every spatial momentum in a populated mass band

26 December 2026 · Proof for review · [Two-leg contour](WILSON_MASS_ORBITS.md) · [Four axial readings](WILSON_SPECTRAL_ROUNDNESS.md) · [First cone](WILSON_MOMENTUM_UPPER.md)

## 1. Statement

Use the ordinary periodic Wilson limits and hypotheses of the first link. For **one fixed** limiting reflected measure $\nu$ and any open $I\subset\mathbb R$, let
$$
     \rho_I(A)=\nu\{E>0,\quad E^2-|\mathbf p|^2\in I,\quad \mathbf p\in A\}.
$$
Then
$$
   \boxed{\qquad \rho_I=0\quad\text{or}\quad
            \rho_I\ \text{and spatial Lebesgue measure are equivalent}.\qquad} \tag{1}
$$
In particular if an open band of invariant mass squared is populated at all, every measurable spatial patch of positive Lebesgue volume sees some of it. To cover the null shell use $0\in I$. No size-independent positive lower bound on its weight is implicit. Merely having the full support in [the orbit theorem](WILSON_MASS_ORBITS.md#1-statement) would allow a zero density on a closed nowhere dense set of positive volume.

Here are the analytic inputs to the proof, so that the result applies also to conditional measures. Require a finite positive forward measure on $E\ge|\mathbf p|$, giving the forward reading for $t>0$. For each coordinate plane consisting of time and one spatial direction, require the other three finite, possibly complex, separated expansions of [§2 here](WILSON_SPECTRAL_ROUNDNESS.md#2-four-readings-of-the-same-pair), including their directional cone bounds and agreement on the real overlaps. Use finite displacements of the cuts as in that section. These conditions suffice by themselves. In particular we will obtain absolute continuity again without assuming it on conditional measures.

## 2. A line and its invariant variable

Fix one spatial coordinate with Fourier variable $p$, and write $q$ for the other two momenta. Disintegrate all four finite measures over $q$, with the signs of the transverse characters already aligned. As common base use the sum of the projections of their variations. Thus the four conditional measures have total variations at most one almost everywhere. On each real overlap, equality against all smooth compact spectator filters is equality of finite measures in $q$. Use countably many dense real separated pairs, then continuity at strictly separated pairs, to retain the equalities off one null set. We can now work with $q$ fixed using the same four holomorphic readings and the same gluing proof. Call the positive conditional forward measure $\mu(dE,dp)$.

Write $H$ for the holomorphic continuation of [the two-leg transform, (3)–(5)](WILSON_MASS_ORBITS.md#2-the-two-vertical-legs-and-a-connector). In variables $(z,w)$ it is holomorphic for $z^2-w^2\notin[0,\infty)$ by [Bros–Epstein, Property B](https://arxiv.org/pdf/hep-th/0204118#page=13). We need only that completion and the elementary bounds on the original tubes. Put
$$
      \zeta=E^2-p^2,\qquad
      L(\xi,w)=\frac{H(\sqrt{\xi+w^2},w)}{2\sqrt{\xi+w^2}}.
$$
On any compact positive interval of $\Re\xi$ and any bounded real interval of $p$, the positive square root continues to a common complex neighborhood of that momentum interval, independent of $0<|\Im\xi|\le\delta_0$ for small fixed $\delta_0$. Indeed keep $\Re(\xi+w^2)>0$. The argument of $H$ still has squared invariant $\xi$. Thus for any fixed nonzero height in this range $L$ is bounded on a slightly smaller closed complex neighborhood. For **real** $p$ we have in addition
$$
     |L(u+\mathrm i v,p)|\le C|v|^{-2},\qquad
     \frac{L(u+\mathrm i0,p)-L(u-\mathrm i0,p)}{(2\pi)^2\mathrm i}
          =[(E,p)\mapsto(\zeta,p)]_*\mu\quad (u>0).                 \tag{2}
$$
The first bound follows by integrating the translated connector estimate in the first link over the real spatial line, using $|\Im\sqrt{\xi+p^2}|\asymp |v|$. The second identity is local in distributions and uses the positive-energy root.

For detail on the change of variables, at nonreal $z$ and real $p$ the unshifted transform in that link is the sum of a connector entire in $z$ with values in distributions of $p$, and
$$
       -2\pi e^{bz}\int\frac{d\lambda_+(E,p)}{z-E}
       +2\pi e^{-bz}\int\frac{d\lambda_-(E,p)}{z+E},
$$
where $\lambda_+=e^{-bE}\mu$ and $b$ is the chosen cut parameter. These are distributional formulas in $p$. Substitution of $z=\sqrt{\xi+p^2}$ is legitimate off the cut. For example on a small real momentum interval expand both sides in a disk in $z$ avoiding the real line, substitute the smooth root and use convergence with every fixed finite number of $p$ derivatives of the multipliers on a smaller disk. The connector after substitution continues across the tested real rectangle by the same argument with disks in the whole plane. The reversed leg is regular there. Localize the forward leg to $E$ bounded and close to the tested positive roots. The rest is regular as well. In the localized part
$$
     \frac{e^{b(z-E)}}{2z(z-E)}
        =\frac{1}{\xi-(E^2-p^2)}
             +\frac{e^{b(z-E)}(z+E)/(2z)-1}{(z-E)(z+E)}.
$$
The second term is regular since the numerator vanishes at $z=E$. The first has the usual Cauchy jump, proving (2), including its normalization and convergence when the compact smooth tests vary convergently with the height. The localization can be made on finitely many smaller rectangles.

## 3. Localizing the mass at exponential accuracy

Let $J\subset(0,\infty)$ be open. We claim that the $p$ marginal on $\zeta\in J$ is absolutely continuous and if nonzero is positive almost everywhere. For the latter conclusion take a support point $(u_0,p_0)$ of the pushed measure with $u_0\in J$. Choose $0\le\chi\le1$ smooth and supported inside a compact interval $[a,c]\subset J$ with $\chi=1$ on $|u-u_0|\le d$, $d>0$. For $n=0,1,\ldots$ consider the measures
$$
          g_n(dp)=\int \chi(\zeta)e^{-n(\zeta-u_0)^2}\,d\mu(E,p).
$$
On each bounded real momentum interval $K$, and for every sufficiently small $\delta>0$, these have continuous densities of the form
$$
       g_n(p)=A_{n,\delta}(p)+r_{n,\delta}(p),\qquad
       |r_{n,\delta}(p)|\le C e^{-n d^2/2}\quad (p\in K),             \tag{3}
$$
where $A_{n,\delta}$ is holomorphic on a **fixed** neighborhood $D$ of $K$ in the complex plane and
$$
                  \sup_D |A_{n,\delta}|\le C_\delta e^{n\delta^2}.     \tag{4}
$$
In particular the $n=0$ assertion with countably many such cutoffs gives absolute continuity on $J$ even without a chosen support point.

To see this, extend the cutoff to $\xi=u+\mathrm i v$ by
$$
             \widetilde\chi(\xi)=
                   \sum_{\ell=0}^3\frac{(\mathrm i v)^\ell}{\ell!}
                                                        \chi^{(\ell)}(u).
$$
Define $A_{n,\delta}$ by the difference of the upper and lower horizontal integrals of
$\widetilde\chi(\xi)e^{-n(\xi-u_0)^2}L(\xi,p)$ from left to right at heights $\pm\delta$, divided by $(2\pi)^2\mathrm i$. Take $D$ with closure in the common neighborhood in §2. This gives (4). Move the lines from heights $\pm\varepsilon$ out to $\pm\delta$ by the Cauchy–Green formula. The side integrals vanish. In the area terms the only antiholomorphic derivative hits the extended cutoff. It is bounded by $C|v|^3$ and supported where $|u-u_0|\ge d$. For $\delta<d/2$ the product with the Gaussian and $L$ is therefore bounded at real momenta by $C'|v|e^{-nd^2/2}$. These integrals converge continuously on $K$ as $\varepsilon\downarrow0$ by domination. The initial horizontal difference converges distributionally to $g_n$ by (2). This proves (3).

Suppose the marginal on $J$ vanishes on a set of positive length. Restrict to a bounded piece and take $K$ large enough to contain that piece and a neighborhood of $p_0$. Since all $g_n$ vanish there almost everywhere, there is a compact set $S$ of positive length in the interior of $K$ on which the continuous densities vanish for **every** $n$. Equations (3)–(4) will force exponential smallness of $g_n$ throughout $K$.

Indeed take a bounded smooth simply connected domain $D'$ with $K\subset D'\Subset D$. With the positive Dirichlet Green function of $D'$ put
$$
           V(w)=\int_S G_{D'}(w,x)\,dx,\qquad
           h=V/\max_{\overline{D'}}V .
$$
The logarithmic singularity is uniformly integrable against length on the line (its integral over distance $<r$ is $O(r(1+|\log r|))$). Thus $0\le h\le1$ is continuous, zero on the outer boundary, positive in the interior, harmonic off $S$, and $\kappa=\min_K h>0$. Comparing $\log |A_{n,\delta}|$ on $D'\setminus S$ to a harmonic majorant using (3) on $S$ and (4) on the outer boundary gives
$$
      |A_{n,\delta}(p)|\le C'_\delta
                \exp\{n[(1-h(p))\delta^2-h(p)d^2/2]\}\quad(p\in K).
$$
Choose $\delta$ **after** $D'$ and $h$, with $\delta^2<\kappa d^2/4$. Then $\int_K g_n(p)\,dp\le C''e^{-\epsilon n}$ for some $\epsilon>0$. But for $0<r<d$ the set $|\zeta-u_0|<r,\ p\in K$ has positive mass by the support condition. It contributes at least that mass times $e^{-nr^2}$. Taking $r^2<\epsilon$ is a contradiction. This proves the line claim.

## 4. From lines to three momenta

First, for each axis $i$, the part with $E>0$ and $E^2-p_i^2>0$ is absolutely continuous along that axis conditional on the other two momenta, by §3 with $J=(0,\infty)$. The possible exception $E=|p_i|>0$ has the other two momenta zero, by the full cone. It has zero measure by applying the same absolute continuity in either perpendicular axis, where the strict inequality holds and the tested coordinate is zero. Thus there is no exception on the positive-energy part, even in the presence of null states.

For $\rho_I$ the line claim applies with $J=(I+|q|^2)\cap(0,\infty)$ at fixed spectator $q$. The proof for each good $q$ works for every open $J$. Where the corresponding marginal is nonzero we may normalize by its total mass to obtain the usual conditional law. It is equivalent to length. This is valid for each of the three choices of coordinate.

For clarity, if a finite nonzero measure on three coordinates has this property, it is equivalent to length in the first coordinate times its marginal on the other two. That marginal has the same conditional equivalence along the second coordinate, since regular conditional laws given just the third are mixtures of the laws given the first and third. The last marginal is itself equivalent to length by mixing the third-coordinate laws. These equivalences follow by testing measurable sets and integrating their sections. This proves (1).

The argument uses a positive forward jump but places no sign condition on the reversed leg or on a spatial reading. It establishes no exclusion of a populated low-mass band. Its use in a gap test is that a genuine zero on **any** positive-volume measurable patch, common to the required family of readings, would suffice for that exclusion.
