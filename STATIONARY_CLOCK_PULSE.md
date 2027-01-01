# A closed coordinate pulse excites the stationary vacuum in exactly flat spacetime

Matching the stationary Einstein response leaves an immediate dynamical test. On a flat spatial torus take \(N=1,\ q=I,\ \beta=b(t)e_x\). The change \(x'=x+\int^t b(s)ds\) takes this metric to Minkowski space at every time. If the integral vanishes over a pulse and the shift returns to zero, the coordinates and particle detectors agree again at both endpoints. In covariant free matter a homogeneous shift couples to the conserved total momentum. This pulse produces no particles from the vacuum.

In the local scalar frequency proxy used for negative scalar weights in the stationary construction, the same pulse produces a particle–hole pair in **two active bands**. The effect survives removing the spatial mesh and increasing the gap of the unused orbitals. A specified additional transport term cancels the first-order transition for this family of pulses. [Stationary Hamiltonian](STATIONARY_SIGNED_VACUUM.md)

## A three-state calculation

Choose momentum along \(x\). Set \(s=ip\) in the continuum, or \(s=(e^{iap}-1)/a\) on the forward lattice, and \(\omega=\sqrt{m^2+|s|^2}\). The participating part of the scalar factor, in the coordinate and canonical momentum columns, is
\[
 L(b)=\begin{pmatrix}m&0\\bs&1\\\sqrt{1-b^2}s&0\end{pmatrix},\qquad
 W(b)=(-\sqrt{1-b^2}s/m,\ 0,\ 1),\qquad
 h(b)=iL(b)JL(b)^\dagger+\eta W(b)^\dagger W(b).
\]
Other gradient rows decouple for this momentum and polarization. At \(b=0\), put \(u=(m,0,s)^T/\omega,\ v=(0,1,0)^T\). Then \(|-\rangle=(u+iv)/\sqrt2\) is occupied and \(|+\rangle=(u-iv)/\sqrt2\) is empty, with energies \(-\omega,+\omega\). The only first-order change in \(L\) is \(s v\) in its first column and \(W'=0\), so
\[
 \partial_b h|_0=-2\operatorname{Im}(s)\,vv^\dagger,\qquad
 \langle+|\partial_b h|-\rangle=\operatorname{Im}s.
\]
It has no matrix element from the occupied state to the surplus orbital at this order.

Let \(T=\pi/\omega\) and use one period of \(b(t)=\epsilon[\cos(2\omega t)-\cos(4\omega t)]/2\). It and its first derivative vanish at both endpoints and the integrated displacement is zero. First-order time-dependent perturbation theory gives the transition probability
\[
 P_{-\to+}={\pi^2(\operatorname{Im}s)^2\over16\omega^2}\epsilon^2+O(\epsilon^3).
\]
Any smooth switching with a nonzero Fourier component at \(2\omega\) has the same qualitative effect. A frequency-tuned periodic pulse is only a convenient normalization. The mass assignment in the stationary model contains actual scalar proxies, so their excitations are states in its Hilbert space. Probabilities in the other independent sectors cannot cancel them. For \(p=1.2,\ m=\sqrt2\) the predicted \(P/\epsilon^2\) is \(0.25821639\). Direct unitary evolution at \(\epsilon=0.01\) gave \(0.25820917\) at guard gaps \(0.4\) and \(8\). No curvature or graviton was inserted. [Evolution and lattice check](scripts/tensor_stationary_clock_loop.py)

## The transport required by the flat-coordinate test

Keep the displayed stationary \(h(b)\) fixed and allow a first-derivative correction \(+\dot b\,\mathcal A(p)\). At the vacuum transition frequency integration by parts fixes its active off-diagonal entry:
\[
 \langle+|\mathcal A|-\rangle={\operatorname{Im}s\over2i\omega}.
\]
It must also have zero matrix element from the occupied state to the surplus row. With \(e=(0,0,1)^T,\ P=uu^\dagger+vv^\dagger\), the Hermitian choice
\[
 \mathcal A=\tfrac i2 P(ve^\dagger-ev^\dagger)P
\]
satisfies both conditions at \(b=0\). At the parameters above and \(\epsilon=0.01\), the corrected *total* excitation probability divided by \(\epsilon^2\) was below \(4.0\times10^{-6}\); its order-\(\epsilon^2\) coefficient is exactly zero. The momentum denominator \(m^2+|s|^2\) in this active-space transport gives an exponentially decaying spatial kernel for positive \(m\). No such velocity coupling was present in the original clock.

There is a locality obstruction for this restricted repair. In the continuum suppose \(\mathcal A\) acts on the same three rows, is translation invariant, Hermitian and finite differential order (polynomial symbol), and must remove every first-order occupied-to-empty transition for every momentum and pulse. From the vanishing surplus–occupied matrix element we get \((I-P)\mathcal A[(m,0,ip)^T+i\omega v]=0\). Here \(P\) is rational in \(p\), and \(\omega=\sqrt{m^2+p^2}\) is not rational for \(m>0\). The rational part and the coefficient of \(\omega\) must separately vanish, so \(\mathcal A v\) has no surplus component. Its component along \((m,0,ip)^T\) is \(d(p)(m,0,ip)^T\) with polynomial \(d\), as seen from the first row divided by \(m\). The imaginary part of the required active entry is \(\operatorname{Re}\langle u|\mathcal A|v\rangle=\omega\operatorname{Re}d(p)=-p/(2\omega)\). This would require \(\operatorname{Re}d=-p/[2(m^2+p^2)]\). Thus the stated fixed-port, first-time-derivative correction cannot be a finite polynomial differential operator. The argument does not exclude changing the stationary operators, using other auxiliary fields, or restricting to a low-momentum derivative expansion.

Indeed, if only *uniform shifts on flat continuum space* have to be represented, one may replace the stationary scalar port by \(h_0-bp I\). Its active levels have the same stationary frequencies as the continuum uniform-shift construction. The unused level \(\eta(1+p^2/m^2)-bp\) stays positive for all \(|b|<1\) if \(\eta\ge m/2\). This local affine choice produces no excitations in a homogeneous translation at any speed profile in that interval. Extending a common transport to nonuniform clock changes while reproducing correct gravitational stationary data is a separate requirement. The exact stationary shear data of the original mass filter already fail a covariant positivity test at finite mass. [Separated shear sources](STATIONARY_SHEAR_POSITIVITY.md)
