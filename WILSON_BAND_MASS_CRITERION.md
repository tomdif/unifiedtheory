# A mass test on one nonzero interval of temporal frequencies

29 December 2026 · Conditional Wilson implication · [One lifetime](WILSON_ONE_LIFETIME_CRITERION.md) · [Frequency law](WILSON_PAIR_CUT_FREQUENCIES.md) · [Response limit](WILSON_PAIR_RESPONSE_LIMIT.md) · [Calculations](scripts/wilson_pair_response_checks.py) · [Finite deductions](UnifiedTheory/Audit/WilsonPairResponseBounds.lean)

## 1. The estimate

Take exactly the ordinary cubes and field inputs of [the lifetime criterion](WILSON_ONE_LIFETIME_CRITERION.md#1-the-new-input). Fix a positive temporal frequency interval $I=[a,b]$, $0<a<b<\infty$, measured in physical angular units. For a local event $A$ in the fixed positive-time box use the conditional probability $v_A$ on the antipodal pair of cuts, and put
$$
       f_A=\sum_{\omega_k\in I} (v_A)_k^\wedge,\qquad
                       \omega_k=2\pi k/P .
$$
These are orthogonal translation projections at one-tick resolution. Both signs can be used instead by adding the complex conjugate. Use the stochastic generator $L$ and cost $\mathcal D_s$ of that criterion at $s=3 b_*q^2/(2D^2)$, $q>0$.

Suppose for some $0<r<1$,
$$
      \limsup_P\limsup_D\sup_A
             \big[r\|f_A\|^2-\mathcal D_s(f_A)\big]\le0 .           \tag{1}
$$
This only tests the response on the positive interval. The entire static sector can be left uncontrolled. A sufficient consequence for the selected mass, whenever the expression under the radical is positive, is
$$
       \boxed{\displaystyle
              m_{\rm sel}\ge
       \sqrt{\frac{r q^2}{1-r}-\frac{a^2+ab+b^2}{3}} .}            \tag{2}
$$
For example the half-response test $r=1/2$ on $[1/4,3/4]$ with $q=5/4$ gives $m_{\rm sel}\ge \sqrt{31/24}>1$. For unit-rate link replacement the mean observation time is $32D^2/75$.

In particular (1) holds if the scalar spectrum on the corresponding time frequencies is bounded below by $\lambda b_*/D^2$ with $\lambda>0$, taking $r=\lambda/(\lambda+3q^2/2)$. Thus $2\lambda/3>(a^2+ab+b^2)/3$ suffices in this version. One may restrict to gauge and time-center invariants and to the time-even real part of the two signs together, by time reversal about the two cuts. Indeed the conditional expectation of any event is a function of the two cuts fixed by this reversal. For events not themselves gauge invariant, local gauge changes of the cut variables can be made without touching the event for sufficiently fine meshes. This also gives gauge invariance. The real sum of the two frequency signs has twice the norm squared and twice the Dirichlet cost of the single sign by orthogonality for large $D$. The same conclusion holds with any vanishing absolute allowance on these readings. **These lower estimates have not been proved.**

## 2. Integration of the sharp bound

The encoding with a private link in [the event argument](WILSON_ONE_LIFETIME_CRITERION.md#2-an-event-test-controls-the-positive-spectrum) gives (1) for all bounded real readings. For complex readings use both signs of the interval symmetrically before splitting into real and imaginary parts. By [the frequency law](WILSON_PAIR_CUT_FREQUENCIES.md) and [the weighted response estimate](WILSON_PAIR_RESPONSE_LIMIT.md#4-separate-energies-without-conditioning-the-probability-law-on-an-energy), the following multiplier has nonnegative integral on every limiting reflected measure:
$$
        B(E)=\int_a^b\frac{E}{\pi}
              \left[\frac1{E^2+\omega^2+q^2}
                            -\frac r{E^2+\omega^2}\right]d\omega .
$$
The two signs give identical bounds on the limiting energy side. The multiplier vanishes continuously at both zero and infinity. For $E>0$ the ratio of the two unscaled integrals is
$$
        R(E)=\frac{\int_a^b (E^2+\omega^2+q^2)^{-1}d\omega}
                    {\int_a^b (E^2+\omega^2)^{-1}d\omega}.
$$
This is the average of $x/(x+q^2)$ with $x=E^2+\omega^2$ under weights proportional to $1/x$. By concavity and the harmonic-arithmetic mean inequality,
$$
              R(E)\le\frac{E^2+(a^2+ab+b^2)/3}
                                 {E^2+(a^2+ab+b^2)/3+q^2}.
$$
Now $B(E)<0$ below (2) on the open positive axis. The [passage to primary words](WILSON_ONE_LIFETIME_CRITERION.md#3-passing-a-possibly-discontinuous-test-to-primary-words) and the selected-spectrum hypotheses give the result.

A sharper bound uses the unique positive solution $R(M)=r$ when
$$
         r>R(0)=
             \frac{\arctan(b/q)-\arctan(a/q)}{q(1/a-1/b)} .
$$
Indeed $R$ increases strictly with $E>0$. Increasing $E$ increases the averaged function pointwise while the relative weight $(E_1^2+\omega^2)/(E_2^2+\omega^2)$ for $E_2>E_1$ increases with $\omega$. The latter reweighting also increases the mean by the two-copy covariance formula. The limit at infinity is one. At any fixed $b,q>0$, the threshold $R(0)$ tends to zero as $a\downarrow0$. A lower estimate with **any** common positive fraction on such a family of punctured intervals would therefore suffice by taking just one interval with positive lower endpoint.

This implication uses the pressure and reconstruction inputs cited in §1. It does not infer a physical mass from a lattice mass staying positive at a fixed bare coefficient.
