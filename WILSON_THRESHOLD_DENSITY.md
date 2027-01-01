# One bounded event must see a whole energy interval if the gap is smaller

27 December 2026 (New York) · Conditional proof for review · [Projection and hypotheses](WILSON_LOCAL_PROJECTION.md) · [Common-zero theorem](WILSON_ONE_ENERGY_GAP.md) · [Antipodal cuts](WILSON_PAIR_FREQUENCY_TEST.md)

## 1. Lower bound from a single event family

Use the assumptions of the projection and common-zero arguments including their reconstruction and sampling inputs, on the **same** original Wilson four-cubes. Fix a physical open rectangular box $B$ with compact closure in positive time. Use site reflection $\Theta$ at zero. For a fine event $A$ in $B$ let $\nu_A$ be the nonnegative thermal measure of the signed energy differences in
$$
                 C_A(r)=\Pr(\Theta A,\tau_r A)
                         =\int e^{-rE}\,d\nu_A(E),                  \tag{1}
$$
at fixed nonnegative integer physical delays $r$ once the period is sufficiently large. This is the exact [reflected transfer measure](WILSON_THERMAL_HOLE.md#3-direct-convergence-of-a-joint-spectral-test) at zero extra delay, with complex conjugation on the bra for general readings. Use the same bounded slab with empty padding in all comparisons. All lower limits below take the fine mesh limit first and the physical period limit second on the given subsequences. The label $A$ may denote an event family depending on those two indices.

Suppose the selected Wightman theory has spectrum strictly between zero and $M>0$. Then there are an open interval $I$ about $M$ with compact closure in $(0,\infty)$, a number $c>0$, and **one event family** $A$ in $B$ such that for every continuous nonnegative compactly supported $f$ on $(0,\infty)$,
$$
 \boxed{\displaystyle
        \liminf_P\liminf_D\int f(E)\,d\nu_A(E)
                      \ge c\int_I f(E)\,dE .}                     \tag{2}
$$
The events have one recipe at a fixed intermediate level $h$, with one private link. They can be chosen before the energy width, the polynomial degree or the choice of $f$. No assertion that a finite-cutoff measure dominates a continuous density is intended. The cutoff and volume needed for a particular approximation can depend on the test.

For $M=(\log 2)/\ell$ with $\ell$ a positive integer put
$$
       J_n(A)=4^n\sum_{j=0}^n(-1)^j{n\choose j} C_A((n+j)\ell).
$$
The **same** family in (2) obeys
$$
       \liminf_{n\to\infty,\ n\ {\rm even}}\sqrt n\
             \liminf_P\liminf_D J_n(A)\ \ge\ c\,\frac{\sqrt\pi}{\ell}.
                                                                     \tag{3}
$$
Therefore if for some unbounded sequence of even $n$,
$$
               \sqrt n\,\liminf_P\liminf_D\sup_A J_n(A)\to0,       \tag{4}
$$
the full selected gap is at least $(\log 2)/\ell$. In fact it would be enough to have the vanishing lower limit separately on the fixed recipes of §3. There is **no prescribed speed** beyond convergence to zero in (4). Compare [the earlier probability estimate](WILSON_ONE_PROBABILITY_AVERAGE.md), which required a further factor and an explicit absolute allowance. We have not shown the vanishing in (4) for the Wilson measures.

## 2. The spectral measure in the projected subspace

Take any common ordered ultralimit of §2 of [the projection argument](WILSON_LOCAL_PROJECTION.md#2-embedding-by-strict-smearing). For bounded readings $F$ with sup norm at most one, let $\eta$ be the limiting thermal measure in $x=e^{-E}$. Its moments at nonnegative integers are the ultralimits of (1). Indeed the zeroth and all fixed higher moments are eventually at most one in absolute value. Tightness and uniform integrability at each fixed degree follow by the next moment. One may first take weak limits on the compactification $[0,\infty]$ and then remove infinity. The bounds on all moments imply support in $[0,1]$ in the limit, possibly including zero.

Let $\eta_0$ be the measure of $e^{-H}$ at $\mathcal P F$ in the unselected OS space. For every polynomial $q(x)=\sum_j a_j x^j$ we have
$$
 \begin{aligned}
 \int |q|^2\,d\eta_0
   &=\left\|\mathcal P\left(\sum_j a_j\tau_j F\right)\right\|^2\\
   &\le\lim_{\mathcal U}
        \left(\sum_j a_j\tau_j F,\sum_j a_j\tau_j F\right)_N\\
   &=\int |q|^2\,d\eta .
 \end{aligned}                                                       \tag{5}
$$
This is (2) of that argument, reflection and ordinary translation invariance. Approximate square roots of continuous nonnegative functions uniformly on $[0,1]$. It follows that $\eta\ge\eta_0$ as measures. In particular an additional orthogonal component of a cutoff reading can only increase the limiting spectral weights. The same reasoning applies to arbitrary common finite sup bounds by scaling.

## 3. Getting an event that works for every width

Take a smaller box with its closure in $B$ and leave a separate open region in $B$ for one link. By [the common-zero theorem](WILSON_ONE_ENERGY_GAP.md), some strictly ordered continuum word $V$ in the smaller box has $\rho_V(M)>0$. By continuity choose $I$ with $\sqrt{\rho_V(E)}\ge4d>0$ on $\overline I$.

We may take a real linear reading here, in the following precise sense. Complex conjugation of the cutoff readings, accompanied by conjugation of their coefficients, induces the isometric conjugation of the OS space from the Euclidean real form. This follows first on strict smearings from the cutoff reality law and then by completion. The conjugation commutes with $e^{-H}$ and with the rotations by their real label law. On the OS space split $V=V_1+iV_2$ into its two real parts using that conjugation. At least one part has positive density at $M$ by the density seminorm. Use it and shrink $I,d$ as necessary. Thus below $V$ and its approximations can be the same fixed real part or imaginary part of the original word and its readings. Equivalently one may use real linear combinations of words in real labels.

Apply [graph convergence](WILSON_LOCAL_PROJECTION.md#5-convergence-of-the-primary-approximations-on-a-fixed-box). With **one sufficiently large fixed $h$** we have
$$
              \sqrt{\rho_{\mathcal P V_h}(E)}\ge 2d
              \qquad (E\in\overline I)
$$
for every ordered ultralimit. Uniformity follows from the estimates (6)–(8) there, the lower bound on $E$ and the seminorm inequality (4) of [the quadrant proof](WILSON_QUADRANT_CORE.md). Put $F=V_h/R$ with a fixed $R\ge1$ bounding the sup norm for that $h$.

Use the private endpoint [gauge randomization](WILSON_THREE_PROBABILITIES.md#2-why-events-suffice) to make a real uniform random variable $U$ on one unused link, and define $A=\{U\le(1+F)/2\}$. The site gauge average at its private endpoint leaves the other reading and its reflected copy unchanged. The two reflected randomizers are independent under those averages. Thus
$$
       C_A(r)=(1+2\mathbb E F+C_F(r))/4 .
$$
Also $\mathcal P\mathbf1_A=(\Omega+\mathcal P F)/2$: in the reflected product against any strict positive-time smearing the reflected randomizer is on the opposite side, away from all the positive-time insertions and the rest of its own reading. The gauge averaging works without any independence of the physical fields. Hence on $I$
$$
                   \rho_{\mathcal P\mathbf1_A}\ge d^2/R^2 .
$$
The stationary vacuum summand has zero positive-energy measure. The construction can additionally use the gauge average of $F$ before the randomization, since it gives the same reflected pairings against the gauge-invariant smearing probes. This option does not make the private-link event gauge invariant.

Use (5) with $c=d^2/R^2$. Every ordered ultralimit satisfies (2). To see the lower-limit assertion explicitly, on a violating sequence of periods choose successively fine meshes approaching their inner lower limits and take the limits along those sets. Equivalently use an ultrafilter on the pairs containing all ordered eventual sets and the violation set. This preserves all inputs and contradicts the same uniform $c$. This argument permits also the [fixed-order polynomial](WILSON_SPECTRAL_BINOMIAL.md) $[4x^\ell(1-x^\ell)]^n$ at every even $n$, with convergence of fixed moments as in §2. Its integral on $I$ times $\sqrt n$ tends to $\sqrt\pi/\ell$ by the change of variables $v=2e^{-\ell E}-1$. This gives (3).

## 4. One fixed pair of time steps

For this form assume in addition the hypotheses and conclusion of [the antipodal translation comparison](WILSON_PAIR_TRANSLATION.md). At one positive integer physical spacing $t$ take the full spatial cuts $X_s$, $Z_s=(X_s,X_{s+P/2})$, and
$$
           Qg(Z_0)=\mathbb E[g(Z_t)\mid Z_0],\qquad
           L=I-2Q^2,\qquad v_A(Z_0)=\Pr(A\mid Z_0).
$$
Let $M=(\log2)/(2t)$. If there is selected spectrum in $(0,M)$, then for the same fixed event family of §3 and all sufficiently small $u>0$,
$$
 \boxed{\displaystyle
       \liminf_P\liminf_D
         \|\mathbf1_{[-u,u]}(L)v_A\|^2
           \ \ge \frac{c}{2t}\log\frac{1+u}{1-u}\ \ge\frac ct u.}   \tag{6}
$$
Indeed every fixed polynomial in $Q$ on this vector has the limiting pairing of the corresponding polynomial in $e^{-tE}$ under the thermal measure by the translation comparison. The spectrum of $Q$ is in $[-1,1]$, so polynomial approximation identifies the whole limiting measure on continuous tests. Its pushforward by $y=1-2x^2$ for $x=e^{-tE}$ dominates the pushforward of $c\,dE$ on $I$ by (2) or (5). Test by continuous minorants of the open window $(-u,u)$ and let them increase to its indicator. The length of the preimage is exactly the first factor multiplying $c$ in (6), since $dE/dy=1/[2t(1-y)]$.

Consequently **any** $o(u)$ upper bound on those squared norms, even on a sequence of widths and after the ordered limits, would suffice if uniform over the event families of §3. Equivalently it suffices that
$$
      \liminf_{u\downarrow0}\frac1u
       \liminf_P\liminf_D
       \sup_{\substack{A,\ \|g\|_2=1\\\|Lg\|_2\le u}}
                       |\mathbb E[\mathbf1_A g(Z_0)]|^2=0 ,          \tag{7}
$$
taking the supremum to be zero if there is no such vector. In fact when (6) holds take $g$ equal to the normalization of the window projection. It is real by the real operator calculus and has residual norm at most $u$. Its squared correlation equals the squared norm in (6). The event has $p(A)=\|v_A\|^2$ bounded below independently of all smaller widths in the ordered limits, by taking just one fixed admissible width in (6).

Relative to [the previous residual obstruction](WILSON_PAIR_FREQUENCY_TEST.md#3-a-quantitative-consequence-if-the-selected-gap-is-smaller), there is no stretched exponential loss and there is one event recipe for all widths. The left side of (7) is still an open dynamical quantity. Neither the angle estimate nor the representation of point words supplies the required strict gain.

