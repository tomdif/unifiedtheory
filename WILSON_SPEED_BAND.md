# One arbitrarily narrow speed test at low lattice energy

29 December 2026 · Conditional theorem for review · [Holomorphic test](WILSON_SPEED_STRIP.md) · [With explicit constants](WILSON_SPEED_ANNULUS.md) · [Continuum version](WILSON_SOFT_CONTINUUM_CONE.md)

## 1. A sufficient condition

Use any translation-invariant infinite lattice theory with the axial and diagonal reflection hypotheses of [the clock comparison](WILSON_CROSS_CLOCK_SPECTRUM.md#1-reflected-spaces). No constants in the next statement depend on the theory. Fix a direction $p_1$, two numbers $0<A<B$ and $0<\lambda<1$. There exist $c,\epsilon_0>0$ depending only on $A,B,\lambda$ such that, for every $0<\epsilon<\epsilon_0$, the following implication holds for the full joint energy and momentum spectrum:
$$
 \boxed{\displaystyle
 \mathbf 1_{\{A\epsilon<2|\sin p_1|< B\epsilon,\ 
                  2|\sin p_1|>\lambda(1-e^{-2E})\}}=0
             \quad\Longrightarrow\quad
                \gamma_t\ge c\epsilon .}                           \tag{1}
$$
Here $\gamma_t$ is the positive energy infimum in the axial time direction. The left side denotes a zero spectral projection. This condition for the Wilson law is open at the scales needed for a physical mass bound.

In particular a family with $\gamma_t/\epsilon\to0$ and $\epsilon\to0$ must have spectral support approaching every point $(s,\pm s,0,0)$, $s>0$, after division of energy and momenta by $\epsilon$. The assertion for one sign uses the ordinary spatial reflection symmetry, which holds for the stated laws. This is about support. The weights seen by a fixed vector could go to zero on these neighborhoods. A separate argument for limiting **measures** is given in [the continuum comparison](WILSON_SOFT_CONTINUUM_CONE.md).

## 2. The first change of clock

Use $c'=t+x_1$ as the diagonal clock and $u=t-x_1$ as its wall direction. Set
$$
        z=e^{-E_{c'}+i p'(u)},\qquad
          X=e^{-2E},\quad W=e^{2ip_1},\qquad
                 x=(1-X)/\epsilon,\quad v=(1-\bar W)/\epsilon .
$$
Choose $G_M$ from [the sign estimate (9)](WILSON_SPEED_STRIP.md#3-bounded-tests-that-also-work-on-the-lattice), with $M$ sufficiently large and then fixed. By the one-component dispersion bound and the hypothesis in (1),
$$
                        G_M(x)+\Re G_M(v)\ge0
$$
on the entire axial spectrum. A possible $X=0$ is harmless for small $\epsilon$, even if present in the transfer spectrum. Apply the lower inequality of [the analytic comparison (2)](WILSON_NARROW_CONE.md#1-an-inequality-for-analytic-tests) to $F(\zeta)=G_M((1-\zeta)/\epsilon)$ in the second row of the clock table. It follows on the diagonal finite-energy spectrum that
$$
                             \Re G_M((1-z)/\epsilon)\ge0 .         \tag{2}
$$

By dispersion in that clock, $|\arg(1-z)|\le\pi/4$ for $z\ne1$. Uniformly at small arguments in this sector,
$$
             G_M(V)=e^{-\eta m} V^{2+\eta}(1+o(1))
$$
with the positive $\eta$ and real $m$ of [the strip calculation (3)–(5)](WILSON_SPEED_STRIP.md#2-a-strictly-stable-sign-on-the-boundary). Choose $\theta_0$ strictly between $\pi/(2(2+\eta))$ and $\pi/4$. The cosine of $(2+\eta)\theta$ is strictly negative on $[\theta_0,\pi/4]$. Thus there is a fixed $a>0$ such that
$$
               0<|1-z|\le a\epsilon
                    \quad\Longrightarrow\quad|\arg(1-z)|<\theta_0 .
$$
Consequently for some $\lambda'<1$, some $h>0$ and all sufficiently small $\epsilon$ the diagonal spectrum satisfies
$$
       1-e^{-E_{c'}}\le h\epsilon\quad\Longrightarrow\quad
          |1-e^{ip'(u)}|\le\lambda'(1-e^{-E_{c'}}).               \tag{3}
$$
Indeed $|1-z|\le\sqrt2(1-e^{-E_{c'}})$, and the ratio on the right when dividing the chord by the cost is at most $(1+o(1))\tan\theta_0$. This follows by the tangent formula in [the angle argument](WILSON_SPEED_FILTER.md#3-four-angle-restrictions-in-the-diagonal-spectrum), uniformly by the cone bound. At $z=1$ both sides vanish.

## 3. Two more changes of clock

Here are details of the amplification to avoid any inference of a gap from (3) alone without using the second clock. In general suppose the input variables $X,W$ of the [analytic comparison](WILSON_NARROW_CONE.md#1-an-inequality-for-analytic-tests) satisfy
$$
               |1-W|\le\lambda'(1-X)
                          \quad\text{when }1-X\le H
$$
with $0<H\le1/2$. For the output variable $z_0=q_0 e^{i p_0}$ assume $q_0^{1/2}|1-e^{ip_0}|\le1-q_0$, the one-component bound. Then for some fixed $c_1>0$ depending only on $\lambda'$,
$$
            |1-e^{ip_0}|\le(1-q_0)/32
                           \quad\text{if }1-q_0\le c_1 H.          \tag{4}
$$
To verify it, take $\delta$ as in [the four tests](WILSON_SPEED_FILTER.md#1-two-scales-and-four-tests) for $\lambda'$, use $R=(512/\delta)^{1/\delta}$ and filter scale $H/R$. Use powers $4,8,16,32,64$. For the input pair use the magnitude inequality (3) there throughout $1-X\le H$. No low-end sign calculation is needed since the speed deficit holds all the way down. For $1-X\ge H$ the high-energy proof is unchanged since $c_\delta\delta/64>\delta/512$. Thus each output real part is nonnegative. The extra angle halving gives $|\arg(1-z_0)|\le\pi/128+1/512$ when $1-q_0\le H/(2R^2)$. The same chord conversion as in §3 there gives (4), since $(50/49)\tan(\pi/128+1/512)<1/32$. In particular one can take $c_1=1/(2R^2)$.

Apply (4) from the diagonal input in (3) to the axial output, using the **first** row of the clock table. With $q=e^{-E}$ and $l=c_1 h\epsilon$ this yields
$$
                 |1-e^{ip_1}|\le(1-q)/32\quad (1-q\le l).
$$
Hence $|1-e^{2ip_1}|\le (1-q^2)/16$ whenever $1-q^2\le l$. This gives exactly the input of [the narrow-cone test (3)–(4)](WILSON_NARROW_CONE.md#2-an-explicit-test-for-a-gap), now in the **second** row. We conclude that the diagonal clock has no finite spectral point with $0<|1-z|\le l/64$. By its one-component dispersion inequality again, $\gamma_{c'}\ge l/128$. The [upper comparison (6)](WILSON_SPECTATOR_MASS.md#3-what-the-lower-edge-does-under-a-change-of-clock) gives $\gamma_{c'}\le 2\gamma_t$, since $\cosh^2(\gamma_t/2)\le\cosh\gamma_t$. Thus $\gamma_t\ge c_1 h\epsilon/256$, proving (1).

## 4. Consequence for moving support

If $\gamma_t/\epsilon\to0$ with $\epsilon\downarrow0$, (1) fails on its left for each fixed $A,B,\lambda$ eventually. Pick $A<2s<B$ arbitrarily close to $2s$ and $\lambda$ close to one. A violating point has $1-e^{-2E}< B\epsilon/\lambda$, so $E=O(\epsilon)$ and all principal momenta are $O(\epsilon)$ by [the joint cone](WILSON_SPECTATOR_MASS.md#2-iteration-in-four-dimensions). In particular a multiple of $\pi$ cannot alias into this band from large momentum. The possible limits satisfy
$$
              A/2\le |p_1|/\epsilon\ \le E/\epsilon\le B/(2\lambda)
$$
in the limit, with the Euclidean norm bound as well. Taking the intervals down to $2s$, then $\lambda\uparrow1$, proves intersection with every fixed neighborhood of the stated lightlike point eventually. The argument uses no premise of particles, smooth dispersion curves or asymptotic completeness.

