# Deriving the clock dependence and the vacuum law together

The half-space wave model also works as an inverse problem in which the clock profile is unknown. Couple two independent centered, symmetric, identically distributed unit-variance controls through their product \(W=XY\). At any one clock reading the local bulk squared mass is \(x(T)W^2\), where \(x>0\) is an arbitrary twice continuously differentiable function on a connected open interval. Keep the same boundary energy, readout and real parallel transport. Assume that the control probability density is continuous with a finite strictly positive value at zero, and that every positive integer spatial frequency has the same inferred local wave potential on this interval.

These assumptions fix both the profile and the boundary probability law. The profile is \(x(T)=1/[4(T-T_0)^2]\) on one side of a clock origin \(T_0\). Each control has the standard normal distribution. In particular the inverse clock dependence in the forward model can be dropped as an input. The assumption on propagation is exact, at every wavelength. The coordinate \(T\), the product coupling, and the microscopic Hamiltonian and readout architecture still enter the theorem.

## Two dispersion coefficients determine the clock

Translation invariance and the half-line norm give the variance of each mode
\[
 \sigma_n=\frac{1}{2n}\mathbb E[(1+x(T)W^2/n^2)^{-1/2}].
\]
The projected energy is \((2\sigma_n)^{-1}\) and the real readout is \(\sqrt{\sigma_n}\). Thus the measured potential is
\[
 V_n=\frac{1}{4\sigma_n^2}-n^2-\frac{\sigma_n''}{2\sigma_n}
                      +\frac{(\sigma_n')^2}{4\sigma_n^2}.
\]
Set \(B=\mathbb E W^4>1\) and \(D=\mathbb E W^6\). These moments must be finite if exact locality holds, as shown below. The strict inequality follows from the positive density and \(\mathbb E W^2=1\). Expand \(2n\sigma_n=1-x/(2n^2)+3Bx^2/(8n^4)-5Dx^3/(16n^6)+o(n^{-6})\). Differentiating under the integral gives separate expansions to the required orders for the derivatives. The leading term of \(V_n\) is \(x\). Its next two coefficients are
\[
 \begin{aligned}
 [n^{-2}]V_n&=\frac{x''-3(B-1)x^2}{4},\\
 [n^{-4}]V_n&=\frac{4-9B+5D}{8}x^3+
              \frac{1-6B}{16}(x')^2+\frac{1-3B}{8}xx'' .
 \end{aligned}
\]
If all modes have the same potential then it equals \(x(T)\), and both coefficients must vanish. The first integrates to
\[
 x''=3(B-1)x^2,\qquad (x')^2=2(B-1)x^3+C.
\]
Substitution into the second gives \(5(D+2B-3B^2)x^3/8+(1-6B)C/16\). The positive function \(x\) cannot be constant anywhere on an interval since \(x''>0\). Hence both coefficients vanish separately, \(D=3B^2-2B\) and \(C=0\). Integration now gives
\[
 x(T)=\frac{2}{(B-1)(T-T_0)^2}.
\]
This step leaves a clock translation and its increasing or decreasing branch. No endpoint or large-time decay condition on the original \(x\) was used. It already excludes a broad class of smooth schedules that agree with the desired high-frequency behavior through first subleading order.

The [Lean formalization](UnifiedTheory/Audit/GowdyClockProfileRigidity.lean) starts with the two vanishing dispersion coefficients, the positivity assumptions, and the derivative data on a nonempty connected open interval. It proves the conserved first integral, the identity for \(D\), and a single pole outside the interval. The asymptotic expansion, the spatial commutator argument and the probability-law identification are analytic arguments in these notes.

## Why the large-momentum coefficients exist

Write \(Z=W^2\), \(z=x/n^2\), \(F(z)=\mathbb E(1+zZ)^{-1/2}\), with \(\mathbb EZ=1\). Then \(F'(0+)=-1/2\) and \(zF''(z)\to0\) by dominated convergence using \(Z\). This gives \(V_n\to x\). If \(\mathbb E Z^2=\infty\), the positive second Taylor remainder and Fatou's lemma give \((F-1+z/2)/z^2\to+\infty\). Expanding the smooth outer function \(F^{-2}\) at one now forces \(n^2[n^2(F^{-2}-1)-x]\to-\infty\). The time-derivative part of \(n^2V_n\) stays bounded because \(n^2\partial_T^2F=x''F'+(x')^2 F''/n^2\). This contradicts locality. Thus \(B\) is finite.

With \(B<\infty\) one has \(F''(0+)=3B/4\) and \(F'=-1/2+3Bz/4+o(z)\). If \(\mathbb E Z^3=\infty\), the signed third Taylor remainder instead gives \((1-z/2+3Bz^2/8-F)/z^3\to+\infty\). The cubic coefficient of \(F^{-2}\), after subtracting its lower polynomial, diverges to \(+\infty\). In \(V_n\) the terms from time derivatives have finite coefficients through \(n^{-4}\) by the two derivative estimates. They cannot offset this divergence, so \(D\) is finite. Taylor expansion with dominated remainders now gives the coefficients used above. Only the second moments of the individual controls are needed at the outset.

## The measured locality condition selects the spectral law

Put \(\tau=|T-T_0|\) and \(\lambda^2=2/(B-1)\). Every inferred \(V_n\) is unchanged under the possible time reversal because its only derivatives occur through \(\sigma_n''\) and \((\sigma_n')^2\). In \(\tau\), the variance has exactly the scaling form \(\mathbb E[(n^2+\lambda^2 W^2/\tau^2)^{-1/2}]/2\). This last expression is analytic for positive real \(\tau\). Even if the given clock only runs on a finite interval, equal potentials on its open interior are enough for the analytic scaling functions to agree on the entire positive half-line. This continuation only concerns the known integral functions.

In brief, a product of two independent controls with regular positive densities at zero gives \(\sigma_n/\tau\) growing proportionally to \(\log^2(1/\tau)\). A normalized mode for \(v''+(n^2+c/\tau^2)v=0\) has this behavior only at the double indicial root \(c=1/4\). Its nonoscillatory variance limit \(2n\sigma_n\to1\) at large \(\tau\) selects the outgoing Hankel modulus. The generalized Stieltjes transform of the squared mass then uniquely gives the Gaussian-square product law. Independence and identical distributions determine the positive square root of each even product moment. Symmetry and Gaussian moment determinacy identify each control. It follows that \(B=9\), \(\lambda^2=1/4\), and the uniform wave is precisely the one in the forward construction. [Full density, transform and moment arguments](GOWDY_LOCALITY_SELECTS_VACUUM.md) · [Positive Hamiltonian and independent phase check](GOWDY_HARMONIC_EXTENSION_VACUUM.md).

For a check of the second coefficient, take Gaussian controls and a local solution of \(x''=24x^2\) with \(x=1/4\), \(x'=-1\) at a test reading. This solution has \(C=3/4\). Although the leading dispersive correction vanishes there, the next coefficient is \(-159/64\). The verification expands the frequency symbol independently, evaluates the exact expectation using two Gaussian quadratures, and checks both this counterexample and the translated inverse-square solution. [Reproduce the clock-profile test](scripts/tensor_gowdy_clock_profile.py).

## Which clock reading represents a transverse area?

There is an operational calibration inside the model. The squared bulk mass measured in the boundary preparation averages to \(x(T)\), because \(\mathbb E W^2=1\). The inverse twice its root-mean-square mass therefore reads \(\tau=1/(2\sqrt{x(T)})=|T-T_0|\). This gives an internal reading of the externally varied clock profile. Identifying the reading with the physical area of a four-dimensional torus requires an independent geometric observable.

One can see the ambiguity even at the classical wave level. Suppose the unscaled field \(\phi\) is to obey \(\partial_T(A\partial_T\phi)-A\partial_z^2\phi=0\) for an unknown positive weight \(A\), with canonical field \(\xi=\sqrt A\,\phi\). Then \(y=\sqrt A\) must satisfy \(y''+y/(4\tau^2)=0\). On a finite interval the possible weights are exactly \(A=\tau(a+b\log\tau)^2\), with the factor in parentheses of constant nonzero sign. For example \(A=\tau(1+\log\tau)^2\) on \(1<\tau<2\) gives the same measured canonical modes as \(A=\tau\). Requiring strict positivity on the *entire* half-line \(0<\tau<\infty\) forces \(b=0\) because every nonzero logarithmic slope produces a zero there. Even then the overall area scale needs calibration. This distinguishes a genuine spectral determination of a clock profile from the reconstruction of a metric.
