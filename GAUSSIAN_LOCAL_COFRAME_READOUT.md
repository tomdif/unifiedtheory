# A quantum local readout and a finite-time coframe pulse

In the Gaussian spin-wave limit on a unit three-torus, an arbitrary
equal-time Hermitian readout of a fixed set of sites, including their
momenta, has vanishing one-graviton residue if its variance stays
bounded. There is a sharp finite-mesh formula. A spatially local
source operated while the wave propagates for a fixed *physical* time
can produce a finite residue with a bounded final readout. Its source
strength and temporal response must be specified.
[Gaussian limit and field conventions](PACKET_AUTONOMOUS_RADIATIVE_LIMIT.md)
· [Coordinate-only bound](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#a-nonlinear-local-coframe-readout-and-the-one-graviton-pole).

## The equal-time optimum

Use \(\hbar=1\), \(L^3\) sites and a centered Gaussian Fock vacuum
\(\Omega\). Retain the ordinary normal oscillator vacuum when testing
full local operations. Let \(X=(Q_D,P_D)\) be \(n\) distinct canonical
component pairs on a stencil, and \(V_{ij}=\operatorname{Re}
\langle X_i\Omega,X_j\Omega\rangle\). For a normalized nonzero-momentum
radiative quantum \(\psi\) of physical frequency
\(\omega_{\rm phys}=L\omega_{\rm lat}\), set
\(c_j=\langle\psi,X_j\Omega\rangle\). Translating any fixed readout
to each site and forming its volume-averaged Fourier coefficient at
this momentum preserves its matrix element to \(\psi\).
For every self-adjoint local \(A\) with finite vacuum variance,
\[
 Z_A=2\omega_{\rm phys}|\langle\psi,A\Omega\rangle|^2
 \le 2\omega_{\rm phys}\operatorname{Var}_\Omega(A)
 \lambda_{\max}\!\left(V^{-1/2}\operatorname{Re}(cc^\dagger)V^{-1/2}\right).
\]
A real linear combination of the stencil quadratures attains equality.
Bounded spectral truncations approach this ratio if the readout
itself must be bounded.

To prove it, let \(P_1\) denote one-particle projection and let
\(\phi=z^tX\) for real \(z\). The coherent-state expansion gives
\[
 P_1 e^{i\phi}\Omega=i\,e^{-z^tVz/2}\phi\Omega.
\]
The cosine has zero first-order component and the sine has a real
multiple of \(\phi\Omega\). Products of local Weyl operators are
scalar phases times other Weyl operators. The self-adjoint part of
their linear span therefore has its one-particle component in the
finite-dimensional real span of \(X_j\Omega\). Strong approximation
by self-adjoint elements extends this to the entire local von Neumann
algebra, and spectral truncation extends it to self-adjoint affiliated
operators with \(\Omega\) in their domain. Consequently
\(P_1(A-\langle A\rangle)\Omega=z^tX\Omega\) for some real \(z\)
with \(z^tVz\le\operatorname{Var}(A)\). The displayed eigenvalue is
the corresponding real Rayleigh quotient. This proof allows noncommuting
products and discontinuous readouts without using a positive joint
probability density for \(Q,P\).
[Kaplansky’s density theorem](https://msp.org/pjm/1951/1-2/pjm-v1-n2-p06-p.pdf).

For these time-reversal-invariant quadratic waves \(V\) is block
diagonal in \(Q,P\). Up to the Fourier convention,
\[
 c=(v,i\omega_{\rm lat} v)/\sqrt{2L^3\omega_{\rm lat}},\qquad
 \|v\|^2\le n .
\]
The coordinate covariance satisfies \(V_Q\ge c_0I\), as in the
coordinate readout. A uniform lower bound on \(V_P\) for a *local*
stencil requires an additional argument because the momentum variance
of the homogeneous mode tends to zero. For a unit stencil coefficient
vector \(b\), each normalized spatial Fourier coefficient has squared
norm at most \(n/L^3\). For \(L\ge4n^{1/3}\), the cube
\(\max_i|q_i|<\pi/(4n^{1/3})\) includes at most \(L^3/(8n)\)
Fourier points, so at least \(7/8\) of the norm lies outside. There
the radiative momentum variance is at least \(c_1 n^{-1/3}\) by the
uniform wave lower bound, and the normal variance is \(1/2\). It
follows that \(V_P\ge c_2 n^{-1/3}I\) on this stencil. Thus
\[
 Z_A\le {C\,n\over L^2}
       (1+n^{1/3}\omega_{\rm lat}^2)\operatorname{Var}(A).
\]
Every fixed-stencil unitary \(U=A+iB\) also obeys this upper bound
with an extra factor of two and variance \(1-|\langle U\rangle|^2\),
since \(\operatorname{Var}(A)+\operatorname{Var}(B)=1-|\langle U\rangle|^2\).
This includes a finite-depth circuit with bounded spatial support at
the time of interrogation. A norm-bounded local Hermitian readout after
an independent finite ancilla and such a circuit has a local Hermitian
partial expectation, with vacuum variance at most that of the readout.

## An explicitly driven one-site detector

For an independent dynamical check use the original Gaussian
nearest-neighbor spin wave, with \(\ell(q)=4\sum_i\sin^2(q_i/2)\) and
\(r=L^{-4}\). On the full canonical oscillator space take the normal
penalty \(\Gamma(CB)^\dagger(CB)\) with \(\Gamma=L^8\). At a nonzero
constraint eigenvalue \(\lambda(q)\), the normal frequency in slow
lattice time is
\(\sqrt{(1+\Gamma\lambda)(r+\ell+\Gamma\lambda)}\).
The least such \(\lambda\) is bounded below by \(cL^{-4}\). Its
coordinate variance is bounded, and the zero-constraint radiative
frequencies in physical time are \(E(q)=L\sqrt{r+\ell(q)}\).
[Original wave and normal mode spectra](TENSOR_WAVE_VOLUME_LIMIT.md).

At one site choose \(Q_x=(Q_{yy,x}-Q_{zz,x})/\sqrt2\) and in the
interaction picture drive it with \(f(s/L)\) for \(0\le s\le L\),
where \(s\) is slow lattice time and \(f(t)=\sin(2\pi t)\) on \([0,1]\).
The time-ordered local source unitary is, up to a scalar phase,
\(\exp(iX_x)\), where \(X_x=\int_0^L f(s/L)Q_x(s)\,ds\). This follows
exactly because the commutator of two evolved linear fields is scalar.
Its Hermitian sine quadrature is bounded by one and has the same
one-particle strength. Although the applied source always acts on one
site in the Schrödinger picture, its interaction-picture support can
spread over the torus.

Let \(v_\alpha(q)\) be the overlap of the measured component with
a normalized radiative polarization in the true staggered Fourier
coordinates. If \(S_L=\langle X_x^2\rangle\), its nonzero radiative part is
\[
 \sum_{q\ne0,\alpha}
       {|v_\alpha(q)|^2\,|\widehat f(E(q))|^2\over 2 E(q)} .
\]
The pulse has \(\widehat f(0)=0,\ |\widehat f(2\pi)|=1/2\) and
\(|\widehat f(E)|=O((1+|E|)^{-2})\).
The homogeneous modes contribute \(O(L^{-1})\).
The normal contribution is at most \(C L^2(1+cL^5)^{-4}\).
For centered \(q=2\pi m/L\), one has \(E(q)\ge c|m|\); hence the
displayed sum has a summable bound \(C(1+|m|)^{-5}\). The limiting
\(S_\infty\) is finite. For \(m=(1,0,0)\), the plus polarization
coincides with the local component and \(E(q)\to2\pi\). Its exact
residue for the gate, or for the properly phased sine readout, satisfies
\[
 Z_{\rm gate}=e^{-S_L}|\widehat f(E(q))|^2
 \longrightarrow e^{-S_\infty}/4>0 .
\]
A direct calculation gives \(0.23221,0.22968,0.22896,0.22880\)
at \(L=8,16,32,64\). The independent continuum sum through \(|m|=48\)
gives \(0.22877\). A separate two-oscillator check for noncommuting
nonlinear readouts gave residual \(5.0\times10^{-15}\) from the
predicted real span.
[Executable quantum and lattice checks](scripts/tensor_local_phase_space_residue.py).

The local force has bounded coefficient in *slow lattice time* and runs
for \(L\) such units. In physical time this means a source of amplitude
\(L\) for duration one. A source with bounded physical-time coefficient
of this same profile loses a factor \(L^{-2}\) in its one-particle
residue, up to the vacuum exponential. Coupling at bounded slow-time
gain to the physical displacement \(\eta Q_x\) likewise loses a factor
\(\eta^2\). The counterexample concerns a driven detector with a chosen
temporal bandwidth in the Gaussian wave model. An autonomous microscopic
clock delivering this drive, a nonvanishing intrinsic coframe residue,
and nonlinear gravitational dynamics remain to be derived.

## Why a bound on duration alone is insufficient

Even one unit of native time allows an exact frequency-selective
counterexample if the force can depend arbitrarily on the mesh. At
fixed \(L\) the linear field has finitely many distinct positive
oscillator frequencies. Pick a real smooth pulse \(g_L\) supported in
\((0,1)\) whose Fourier transform equals \(L\) at the smallest nonzero
radiative frequency \(\omega_1\), and zero at every other distinct
frequency of the full model. To construct it multiply a linear
combination of the corresponding sines and cosines by a smooth bump
positive on an open subinterval. Their real Gram matrix in the bump
measure is positive definite, since a trigonometric exponential
polynomial vanishing on an interval vanishes identically. Invert that
matrix to prescribe the real and imaginary parts of all moments.

In the native nearest-neighbor spring the shell at \(\omega_1\) is
the six axial momenta. The squared shear overlap with the TT plane
is \(1\) on the two \(x\)-directed momenta and \(1/4\) on the four
others. Thus the resulting Weyl variance is \(3/(2L\omega_1)\) and
the target residue tends to \(\exp[-3/(4\pi)]\).

This exact selection requires a large drive. For each fixed \(j\)
the axial frequency \(\omega_j=\sqrt{L^{-4}+4\sin^2(\pi j/L)}\)
is \(O_j(L^{-1})\). The real part of \(\widehat g_L\) vanishes at
\(\pm\omega_j\), \(j=2,\ldots,b+1\), for all sufficiently large \(L\).
Its derivative of order \(2b\) has absolute value at most
\(\|g_L\|_1\) by the support restriction. Real polynomial
interpolation at those \(2b\) zeros therefore gives
\[
 L\ \le\ \frac{\|g_L\|_1}{(2b)!}
        \prod_{j=2}^{b+1}|\omega_1^2-\omega_j^2| .
\]
The integrated native source magnitude grows at least as
\(c_b L^{2b+1}\) for every fixed \(b\). Conversely for an arbitrary
linear one-site pulse, \(|\widehat g_L(\omega_1)|\le\|g_L\|_1\) and
the Weyl factor has magnitude at most one. Its physical residue is at
most \(\|g_L\|_1^2/L^2\). These estimates distinguish the statistical
bound on the final readout from the dynamical resources used to realize it.
