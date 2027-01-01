# Measuring the outgoing radius with the same two-fiber matter

The [two-fiber Gaussian vacuum](TWO_FIBER_VACUUM_SHEAR.md) permits an independent measurement of the local fiber area, including on spatially nonuniform slices. Its continuum propagation also gives an exact test of what one incoming and one outgoing null cut can resolve. The test treats the geometry as a source and uses no Einstein equation. [Executable tests](scripts/tensor_two_fiber_null_readout.py)

## A finite-spacing physical-time measurement

Fix the transverse momentum \(p\) and a static spatial array \(Q_j\) of positive two-by-two fiber metrics. Both real entries in a conjugate Fourier pair have the same real oscillator transfer. Let \(K_p=-\Delta_{\rm grid}+a^2\operatorname{diag}(m^2+p^TQ_j^{-1}p)\), with the dimensionless nearest-neighbor Laplacian positive in the displayed \(-\Delta_{\rm grid}\) convention. The Gaussian transfer obtained from a time link has kernel proportional to
\[
 \exp[-\|\phi'-\phi\|^2/2-((\phi')^TK_p\phi'+\phi^T K_p\phi)/4].
\]
The normalization of the original onsite Gaussian adds a constant to the Hamiltonian on a fixed slice. Diagonalize \(K_p\) and compare each kernel with the oscillator Mehler kernel. In the physical clock of the transfer,
\[
 \Theta_p=\operatorname{arcosh}(I+K_p/2),\qquad
 aH_p=\frac12\pi^T M_p\pi+\frac12\phi^T V_p\phi+\mathrm{constant},
 \qquad M_p=\Theta_p/\sinh\Theta_p,\quad V_p=\Theta_p\sinh\Theta_p .
\]
Thus \(M_{ij}=[\phi_i,[aH_p,\phi_j]]\) and \(V_{ij}=[\pi_i,[aH_p,\pi_j]]\) are state-independent. Infinitesimal momentum and coordinate displacements followed by a time-derivative readout measure the entries. Because the matrices commute, the measured \(K_p\) is \(2[\cosh(\sqrt{M_pV_p})-I]\).

At a site \(j\), the three diagonal differences \(a^{-2}(K_p-K_0)_{jj}\) with \(p=p_0 e_x,p_0 e_y,p_0(e_x+e_y)\), divided by \(p_0^2\), give the two diagonal entries and their sum plus twice the off-diagonal entry of \(Q_j^{-1}\). The radius of a unit coordinate area is \(R_j=(\det Q_j^{-1})^{-1/4}\). If repeated preparations allow this measurement at two nearby points of a base null ray, their difference gives its outgoing slope in the base coordinate. Identifying that coordinate with an affine optical clock uses the flat base metric in this model. The finite formula is exact for a frozen-slice transfer. Applying it to a continuously driven system assumes an explicit instantaneous Hamiltonian protocol \(H_p[Q(t)]\); time-dependent Euclidean source histories alone do not specify that protocol. At seven spatial sites with rotating nonuniform axes, finite-time displacement differences and a logarithm of the elementary transfer gave maximum inverse-metric error \(2.4\times10^{-10}\).

## What propagating beams can distinguish

Take the continuum base limit for fixed external momenta and smooth prescribed \(Q(u)\), with \(u=t-z,\ v=t+z\). The actual matter equation at transverse \(p\) is \([4\partial_u\partial_v+m^2+p^TQ(u)^{-1}p]\phi=0\). It has no area prefactor on the base gradient in this microscopic prescription. For each conserved positive null momentum \(\kappa\) its evolution from 0 to \(U\) is multiplication by
\[
 \exp\left[-\frac{i}{4\kappa}\left(m^2 U+p^T J(U)p\right)\right],
 \qquad J(U)=\int_0^U Q(u)^{-1}\,du .
\]
The transfer preserves the sign of \(\kappa\); there is no pair production in this prescribed continuum pulse. In this sector the transverse canonical map reads \(P(U)=P(0)\), \(X(U)=X(0)+J(U)P(0)/(2\kappa)\). A compact shear can consequently leave a transverse packet displacement or change its diffraction. Two otherwise identical translated input packets at the same mean momentum remain related by precisely the original coordinate translation. The latter property also holds exactly for any finite regulator that preserves fiber translations, since its evolution commutes with the translation operator. Reading their physical separation requires a separate endpoint metric measurement such as the one above.

The complete one-cut transfer has an exact ambiguity in \(R'(U)\). Take \(U=1\), a smooth nonzero shear \(S(u)\) returning to \(I\) before the final blank interval, and \(Q_0=S\). Let \(\chi\) be smooth, zero before that interval, and one near the final cut. Put
\[
 h(u)=\frac{d}{du}\{\chi(u)(1-u)^2\},\qquad
 Q_\eta^{-1}=Q_0^{-1}+\eta h(u) I .
\]
For sufficiently small \(|\eta|\) the metric stays positive near the observed interval. Its unimodular shear is exactly the same at all times, since the added term is supported where \(S=I\). The incoming data and final fiber metric agree. The endpoint phase agrees for every \(\kappa,p\) since \(\int_0^1 h=0\); consequently the whole scalar endpoint channel agrees on superpositions, up to any unmeasured common vacuum phase. Yet \(h(1)=0,\ h'(1)=2\), giving \(R_0'(1)=0\) and \(R_\eta'(1)=-\eta\). Outgoing radius growth or shrinkage is possible with identical endpoint matter scattering. The example prescribes the additional area history; it does not assert that such histories solve a proposed geometry equation.

At \(\eta=.16\), ten independently integrated complex beam amplitudes agreed within \(4.7\times10^{-12}\) on the common cut. An additional future cut separated one probe by \(0.00068128\) in complex amplitude. The outgoing radius slopes obtained separately were 0 and \(-0.16000000001\). A continuous sequence of cuts also suffices, since its phase Hessian in transverse momentum gives \(J(U)\), and \(dJ/dU=Q(U)^{-1}\). This identifies a measurable area history while leaving open the microscopic law that would select its evolution and correlate its slope with the applied shear. The exchange-spring optical probe of [section 45](TENSOR_PACKET_SELF_GRAVITY.md#45-optical-focusing-from-the-exchange-of-neighboring-vacuum-spins) supplies a separate radius dynamics with an explicit spring strength.
