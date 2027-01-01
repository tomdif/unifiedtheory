# A patch estimate averaged over equilibrium boundaries

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Uniform patch test](WILSON_PATCH_GAP.md) · [Finite checks](scripts/wilson_typical_patch.py) · [Record](data/wilson_typical_patch.json) · [Lean](UnifiedTheory/Audit/WilsonTypicalPatch.lean) · [Memory and the corner limitation](WILSON_PATCH_EXIT.md)

One can allow exceptional boundaries **and** functions concentrated on rare events. This costs an additional condition on stochastic memory in each fixed physical volume. There is no required rate for losing this memory as a function of the physical volume. The two estimates below are sufficient for a physical gap under the field hypotheses. They remain to be proved on the refining Wilson sequence.

## 1. The two inputs

Use the ordinary isotropic periodic $SU(2)$ Wilson measure and the [patch weights](WILSON_PATCH_GAP.md#1-a-concrete-sufficient-inequality). Use $D$ lattice ticks per physical unit. Take the cutoff limit at each fixed sufficiently large physical box before sending that box to infinity. Use an even time period and a common choice $L=L(D)$ with
$$
                 0<l_0\le L/D\le U<\infty .
$$
Thus eventually $L\ge1000$, each side can be taken at least $2L+4$, and the site count $V$ is $O(L^4)$ at each fixed physical box. Put $Q_e=I-E_e$ with $E_e$ the single-link heat bath, $H=\sum_e Q_e$, $H_z=\sum_e w(e-z)Q_e$ and $\lambda=2/L^2$. The weighted patch generator $H_z$ acts conditionally on the exterior. Write $\operatorname{Var}_z$ for conditional variance over the patch and $\langle\ ,\ \rangle$ for the full equilibrium inner product.

**Local input.** For every real $|h|\le1$, allow a common additive error in the averaged conditional inequality
$$
 \boxed{\quad \mathbb E\operatorname{Var}_z h
       \le \lambda^{-1}\langle h,H_z h\rangle +\delta_D,\qquad
                       \delta_D\longrightarrow0 .\quad}            \tag{1}
$$
All translates have the same optimal error. For example, if the uniform patch inequality holds except on a set of exteriors of probability $\varepsilon_D$, then $\delta_D\le\varepsilon_D$. No union bound over the number of positions is needed.

**Memory input.** For a bounded real cylinder approximation take its difference $F$ with a fixed time translate. Scale it so $|F|\le1$. This is centered. Write $B=L^2H$, $R_a=(I+aB)^{-1}$ and require
$$
 \boxed{\quad \lim_{a\to\infty}\limsup_{D\to\infty}
                 \langle F,R_a F\rangle=0 .\quad}                   \tag{2}
$$
The resolvent is the stationary heat-bath autocorrelation operator at an independent exponential time of mean $aL^2$, using unit rate per link. This follows by integrating $\exp(-s aB)$ against $e^{-s}ds$. It suffices to use the bounded approximations and their time differences needed for reconstruction. No mixing-time bound uniform in physical volume or in the class of readings is required. The displayed order matters. Mixing at each finite cutoff alone gives the reverse order.

**Conclusion.** For the reflection $G$ of $F$ in the opposite slab, with free distance $t=T/2-w$ on each side and $t/D\to d>0$, one obtains
$$
 \limsup_{D\to\infty}|\langle F,G\rangle|
 \le 2e^{-d\sqrt{0.52}/(12U)}\limsup_{D\to\infty}\|F\|_2^2 .       \tag{3}
$$
Under the common-parameter, approximation, reflection, density and ordered-limit hypotheses in [the physical passage](WILSON_PATCH_GAP.md#5-what-remains-at-a-physical-scale), this gives a positive-spectrum floor of at least $0.06/U$. As in that argument, take distant reflected copies, interpolate by positivity with the zero-separation pairing and use that a nonzero time difference detects every strictly positive energy. This route gives an estimate on bounded physical tests. It allows invisible small eigenvalues at finite cutoff.

## 2. Why the exceptional probability need only vanish

Let $h$ be real with $|h|\le1$ and $E=\langle h,H_z h\rangle$. The image $H_z h$ has conditional mean zero. By Cauchy–Schwarz and (1),
$$
 2\lambda E\le \|H_z h\|^2+\lambda^2\mathbb E\operatorname{Var}_z h
             \le \|H_z h\|^2+\lambda E+\lambda^2\delta_D.
$$
Thus the loss in the squared operator is only $\lambda^2\delta_D$ per translate. Summing and using [the same upper bound on the sum of squares](WILSON_PATCH_GAP.md#matching-both-types-of-noncommuting-pairs), including the positive directional squares, gives
$$
 \boxed{\quad \|B h\|^2\ \ge\ c\langle h,B h\rangle-\eta,\qquad
       c=0.52,\qquad \eta=4(V/A)\delta_D .\quad}                     \tag{4}
$$
Here $A$ is the overlap coefficient in that proof, $A/L^4\to(146/315)^4>0$. Indeed the loss after scaling is $L^4 V\lambda^2\delta_D/A$. Thus $\eta\to0$ in the stated order.

Apply (4) to $R_a^{1/2}h$. This is still bounded by one since the inverse square root is the average of the same Markov semigroup against $s^{-1/2}e^{-s}ds/\sqrt\pi$. The scalar inequality
$$
 c(1-1/(1+ax))-x\le a(cx-x^2)/(1+ax),\qquad x\ge0,
$$
then gives
$$
 \|h\|^2\le c^{-1}\langle h,B h\rangle
                  +\langle h,R_a h\rangle+a\eta/c .              \tag{5}
$$
The boundedness condition on $h$ is crucial. Spectral projections need not preserve it.

## 3. A finite upper bound on the surviving signal

Use the [ordered sweep](WILSON_PATCH_GAP.md#an-ordered-sweep) $S$ and $P=S^*S$. Let $\sigma_F$ be the spectral measure of $P$ in $F$ on $[0,1]$. Choose
$$
 u=\frac{144}{144+c/L^2},\qquad u<v<1,\qquad j=0,1,\ldots,\qquad a>0.
$$
Put
$$
 \mathcal D=\left(\sqrt{\langle F,R_a F\rangle}
           +\frac{1+2\sqrt j}{\sqrt a L}\|F\|\right)^2+\frac{a\eta}c .
$$
The following bound holds at each cutoff, even when (1) has a large error,
$$
 \boxed{\displaystyle
 \sigma_F([v,1])
 \le \frac{(1-u)\mathcal D+u^{2j+1}\|F\|^2/(2j+1)}
              {(v-u)v^{2j}} .}                                  \tag{6}
$$

To prove it, first take any $f$ and write $b=\|f\|^2-\|Sf\|^2$. The individual differences $d_i$ along the sweep belong to the ranges of $Q_i$ and satisfy $\sum_i\|d_i\|^2=b$. Thus
$$
 \|(I-S)f\|^2+b=2\sum_i\langle Q_i f,d_i\rangle
                \le 2\sqrt{b\langle f,H f\rangle}.
$$
Completing the square gives $\|(I-S)f\|^2\le\langle f,H f\rangle$, also for the reverse sweep, and $I-P\le4H$. Since $(1-x^j)^2\le j(1-x)$ on $[0,1]$,
$$
 \|(P^j S^*-I)R_a^{1/2}\|\le\frac{1+2\sqrt j}{\sqrt a L}.
$$
In detail expand $P^j(S^*-I)+(P^j-I)$ and use $H R_a\le I/(aL^2)$. Taking adjoints bounds $\|R_a^{1/2}(SP^j-I)\|$ by the same number. This transfers the memory estimate on the original reading to the swept one.

Now $h=SP^j F$ remains bounded by one and satisfies
$$
 \langle h,Bh\rangle\le144L^2\langle P^j F,(I-P)P^j F\rangle
$$
by the sweep estimate on the residuals, which uses no gap. Inserting it into (5) yields
$$
             \int \frac{x-u}{1-u} x^{2j}\,d\sigma_F(x)\le\mathcal D .
$$
For $x\le u$, $(u-x)x^{2j}\le u^{2j+1}/(2j+1)$ by factoring the difference of powers. The interval $[u,v]$ contributes nonnegatively, and above $v$ the integrand is at least $(v-u)v^{2j}/(1-u)$. This proves (6). More precisely one may **add** $u^{2j+1}/(2j+1)$ to the denominator in (6), since only the mass outside $[v,1]$ can incur the negative contribution.

For $t\ge2$ let $k=\lfloor(t-2)/2\rfloor$, $g_v=\operatorname{arcosh}(1/\sqrt v)$. The polynomial $T_k(2x/v-1)/T_k(2/v-1)$ preserves the pairing of the two separated slab readings by [time propagation](WILSON_PATCH_GAP.md#time-propagation). Its absolute value is at most $2e^{-2kg_v}$ on $[0,v]$ and at most one on $[v,1]$. Using the spectral projections only in this pairing gives
$$
 |\langle F,G\rangle|\le 2e^{-2kg_v}\|F\|^2+
                                 \sqrt{\sigma_F([v,1])}\|F\|.     \tag{7}
$$
No symmetry of the sweep under reflection is needed. In particular the signed spectral mass of $F$ below $\mu$ in the [touching representation](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling) is at most $e^{t\mu}$ times the right side, with (6) available for its last term.

### Passing to physical units

Take $v=1-\theta(1-u)$ with $0<\theta<1$, $j=\lfloor r L^2\rfloor$ for fixed $r>0$, and write $d_0=c/144$. Then $L^2(1-u)\to d_0$. The first term in (6) has multiplier tending to $e^{2r\theta d_0}/(1-\theta)$ on $\mathcal D$. For each $r,\theta$ the latter error vanishes when taking the cutoff limit superior followed by $a\to\infty$, by (1) and (2). The second term is bounded in limit superior by
$$
       \frac{\exp(-2r(1-\theta)d_0)}{2r(1-\theta)d_0} .
$$
Let $r\to\infty$. Thus $\sigma_F([v,1])\to0$ for every fixed $\theta<1$. Since $Lg_v\to\sqrt{\theta d_0}$, taking $\theta\uparrow1$ in (7) proves (3).

## 4. What could still carry the signal?

Under (1) alone, take any subsequential weak limit of the spectral measures of $B=L^2 H$ in $F$ on the compactified half-line $[0,\infty]$. Every such limit $\rho$ satisfies
$$
                       \rho((0,c))=0 .
$$
Indeed apply (4) to $e^{-sB}F$ at fixed $s>0$ and pass to the limit, obtaining $\int x(x-c)e^{-2sx}\,d\rho(x)\ge0$. The integrand is continuous with value zero at infinity. Mass on any closed interval $[l,b]\subset(0,c)$ would give a negative contribution of magnitude at least $l(c-b)e^{-2sb}\rho([l,b])$. The positive contribution is $O(e^{-2sc})$ for $s\ge1$, by bounding $x(x-c)e^{-2(x-c)}$ on $x\ge c$. This is impossible as $s\to\infty$.

The only obstruction to (2) is now an atom at zero. For example the stationary autocorrelation at deterministic stochastic time $sL^2$ has subsequential limit between $\rho(\{0\})$ and $\rho(\{0\})+e^{-cs}$ for $|F|\le1$. The resolvent has subsequential limit between $\rho(\{0\})$ and $\rho(\{0\})+1/(1+ac)$. Consequently (2) is equivalent to absence of this atom on every extraction. The possible atom at infinity does not enter either estimate.

### A single lag can grow with the cutoff

Under (1) it also suffices to find $a_D\to\infty$ such that
$$
        a_D \delta_D\to0,\qquad
        \langle F,R_{a_D}F\rangle\to0 .
$$
In (5) use $h=e^{-sB}F$ for fixed $s>0$ and $a=a_D$. Its memory is at most that of $F$ by spectral calculus. Also $a_D\eta\to0$ at each fixed box. Passing along any extraction gives
$$
       \int e^{-2sx}\,d\rho(x)\le c^{-1}\int x e^{-2sx}\,d\rho(x) .
$$
The right side is at most $1/(2ces)$, so $\rho(\{0\})=0$ by letting $s\to\infty$. Conversely, if (2) holds, monotonicity in $a$ gives the required memory limit for any diverging $a_D$, and one can choose the growth slowly enough for the product condition. This gives an equivalent test at one stochastic time scale per cutoff.

### A sufficient test with one time slice held fixed

One way to prove (2) uses a weaker estimate on a larger set. Conditional on the spatial links at a single time cut $i$, suppose every $|h|\le1$ obeys
$$
 \mathbb E\operatorname{Var}(h\mid\text{cut }i)
   \le C_{\rm box} L^2\sum_{e\ \mathrm{off\ cut}}\|Q_e h\|^2
       +o_D(1) .                                                 \tag{8}
$$
Here the error is uniform in the bounded readings and $C_{\rm box}$ can be arbitrarily large at each fixed physical box, provided it is finite and independent of cutoff. By translation one cut suffices. This is an averaged estimate, with all temporal links still updated.

Let $\Theta_i$ be time reflection in that cut, reversing temporal orientations. It preserves the Wilson law, fixes every spatial link on the cut and commutes with $H$ by permuting updates. For a bounded odd reading $Y=-\Theta_i Y$, $|Y|\le1$, the function $h=R_a Y$ is odd and has conditional mean zero given the cut. Its energy satisfies $\langle h,B h\rangle\le1/(4a)$ by $x/(1+ax)^2\le1/(4a)$. Thus (8) gives $\|R_a Y\|^2\le C_{\rm box}/(4a)+o_D(1)$, which implies (2) for $Y$ by Cauchy–Schwarz.

A translation through an even number of ticks is a product $\Theta_j\Theta_i$. Its difference on any bounded reading $X$ is a sum of two odd readings,
$$
             X-\Theta_j\Theta_i X=(X-\Theta_i X)
                                +(\Theta_i X-\Theta_j\Theta_i X).
$$
Rescale each summand and apply the preceding estimate. This proves (2) for the required differences if the field approximations allow translations rounded to even ticks. Even a positive physical translate exactly represented on an even subsequence suffices when the same field limit holds there.

In fact one can let the constant in (8) grow with cutoff to any $C_D\ge1$ satisfying $C_D\delta_D\to0$. In the single-lag test take
$$
        a_D=\sqrt{C_D/(\delta_D+1/(D C_D))}.
$$
Then $C_D/a_D\to0$ and $a_D\delta_D\to0$. The same odd-reading argument gives vanishing memory at this lag. For example if the patch error is $O(D^{-p})$ for $p>0$, any bound (8) with $C_D=O(D^q)$ and $0\le q<p$ suffices. This allows a one-cut relaxation time longer than the diffusive scale.

The first input (1) fixes a quantitative threshold at one physical scale. The second input can be tested by (8) with no specified lower rate as the box grows. A very slow process can retain nonzero memory after refinement even if each individual chain is ergodic. The estimate (4) alone cannot rule this out.

### A check on the zero mode

For a separate control take two unbiased binary spins $X,Y$ of correlation $r=-1+1/(2L^4)$. Use the sum of the two coordinate heat-bath generators as $H$. On $X-Y$, $X+Y$ and $XY-r$ the rates of $B=L^2H$ are respectively $b=1/(2L^2)$, $L^2(1-r)$ and $2L^2$, by conditioning each spin on the other. Thus (4) holds for every bounded reading with error $b(c-b)$ tending to zero. Yet the odd reading $F=(X-Y)/2$ has memory
$$
                   \langle F,R_a F\rangle=\frac{1-r}{2(1+ab)}
                          \ \longrightarrow\ 1
$$
at every fixed $a$. This example tests the logic of (4) separately from the Wilson geometry. In particular a proof using just the squared-generator estimate would need an additional argument at zero.

The [exact checks](scripts/wilson_typical_patch.py) include 360 moment comparisons on spin pairs and 1200 scalar controls. The [Lean audit](scripts/CheckWilsonTypicalPatch.lean) checks 22 declarations on finite inequalities and spectral tail integration under their inputs. The patch conditional estimates and the physical limit are analytic work for review.
