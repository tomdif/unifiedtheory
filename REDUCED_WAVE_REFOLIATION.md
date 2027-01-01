# A closed clock pulse measured on the propagating tensor wave

Can the microscopic ground state distinguish a change of slicing from a physical longitudinal modulation that changes how a transverse wave travels? A test uses only the final phase of a transverse polarization. Prepare a packet, ripple the time readings of a fixed set of spatial rods, return every reading to its original schedule, and compare to an unrippled run. A second-order change in the outgoing Fourier mode is measurable even if the ground state, the linear dispersion and every first-order ripple response coincide. The test below needs a calibrated clock and rods. It assumes no gravitational constraint algebra.

## What a flat clock ripple requires of a measured band

Write the clock surface as \(T=t+F(t,x)\) in fixed rods. Put \(u=\partial_t F,\ s=\nabla F\). Assume an isolated differentiable wave branch with local eikonal frequency \(\omega(u,s,k)\) in a patch of constant \(u,s\). Its packet velocity is \(v=\nabla_k\omega\). The eikonal assumption concerns the leading response to a clock profile long compared with a wavelength. If the frequency depends on additional independent state variables, those variables must be controlled in this experiment.

Vary this clock by a compact pulse \(f(t,x)\) supported away from preparation and readout. Along an unperturbed ray the first phase variation, up to overall sign convention, is
\[
 \int (\omega_u\partial_t f+\nabla_s\omega\cdot\nabla f)\,dt
 =\int(\nabla_s\omega-\omega_u v)\cdot\nabla f\,dt .
\]
The equality follows by differentiating \(f\) along the constant-velocity ray. A smooth pulse can prescribe each component of its gradient on a short ray segment. Thus invisibility of every closed pulse imposes
\[
                \nabla_s\omega=\omega_u\nabla_k\omega.                      \tag{1}
\]
Measure the ordinary dispersion \(E(k)\), and calibrate a spatially uniform retiming by \(\omega(u,0,k)=(1+u)E(k)\). The unique smooth solution near \(s=0\) is
\[
 \omega=(1+u)e,\qquad e=E(k+se).                                           \tag{2}
\]
Indeed the implicit derivative exists wherever \(1-s\cdot\nabla E\ne0\), and direct substitution gives (1). For uniqueness, restrict to \(s=\lambda n\). The resulting first-order Hamilton–Jacobi equation in \(\lambda\), with known initial data in \((u,k)\), has unique local classical characteristics until their Jacobian becomes singular. Equivalently, a flat-clock wave of frequency \(e\) has wave vector \(k+se\) when measured on the original constant-time surface. This derivation works for a dispersive band and makes no assumption about shared propagation speeds of different species.

For an axial branch \(E(k)=c k\), (2) gives the signed ray velocity \(v=c(1+u)/(1-cs)\). It is also fixed by a direct arrival-time experiment: an infinitesimal ripple on an affine patch changes the final ray position by \((v_s-vv_u)\int f_x\,dt\). Hence \(v_s=vv_u\) with \(v(u,0)=c(1+u)\). The combination \(x-c(t+F)\) is conserved along every ray of the solution, so the final arrival is exactly the flat one for compact \(F\). This tests each physical polarization separately. Treating a bright polarization as a probe imposes no prior condition on the existence of other, dark excitations.

## Finite-range obstruction at nonzero affine tilt

On an infinite axial lattice of spacing \(a\), a translation-invariant finite-range linear wave generator with a fixed finite number of components per cell has a characteristic polynomial in frequency and \(z=e^{iaK}\), after clearing a Laurent monomial. This applies to ordinary finite-orbital Bloch matrices and to canonical quadratic oscillators written as a first-order system. Take any nonconstant analytic branch \(E(z)\) on an open momentum interval.

**At any fixed nonzero tilt \(s\), another such finite-range generator cannot reproduce (2) on an open interval.** Take \(u=0\). The output Bloch variable would be \(w=z\exp[-ias E(z)]\). If the tilted generator existed, its determinant would give a polynomial relation for \(w\) over \(\mathbb C(E)\). A determinant factor describing a flat band cannot supply this relation since the tested \(E\) is nonconstant. Continue from the interval on the normalized compact complex curve of the original irreducible dispersion relation. The nonconstant meromorphic function \(E\) has a pole. The exponential of \(E\) has an essential singularity there, and multiplying by the meromorphic coordinate \(z\) preserves it. An algebraic function of \(E\) has only finite-order algebraic singularities after finite branching. This contradicts the determinant relation. The obstruction concerns a genuine band and a continuous interval of momenta. A finite periodic box samples finitely many momenta. An interacting many-body spectral pole need not obey a finite-dimensional Bloch determinant even if the microscopic Hamiltonian is local.

For the signed analytic continuation of the native axial nearest-neighbor wave, \(E(K)=2\sin(aK/2)/a\), this obstruction has a quantitative repair at a constant tilt. The zero-pin massless branch is used on an arc away from its crossing. Let \(\theta=aK/2,\ q=ak/2\); then \(q=\theta-s\sin\theta\). For \(0<|s|<1\), the exact tilted band is
\[
 e(q)=\frac4{as}\sum_{n\ge1}\frac{J_n(ns)}n\sin(nq).
\]
To see the coefficient, use \(\theta(q)-q=s\sin\theta\), integrate its sine coefficient by parts, and change variable \(q=\theta-s\sin\theta\) in the derivative term. The remaining cosine integral is \(J_n(ns)\). Shifting its integral contour by \(i\operatorname{arcosh}(1/|s|)\) gives \(|J_n(ns)|\le e^{-n b}\), where \(b=\operatorname{arcosh}(1/|s|)-\sqrt{1-s^2}>0\). Cutting off at \(m\) half-steps therefore costs at most
\[
 \sup_q|e-e_m|\le
 \frac4{a|s|}\frac{e^{-(m+1)b}}{(m+1)(1-e^{-b})}.
\]
The signed branch lies on the double cover of the Brillouin circle. The two folded branches can be implemented by replacing \(e^{iq}\) with the two-by-two half-step matrix with off-diagonal entries \(e^{iak},1\) and zero diagonal. Its eigenvalues are \(\pm e^{iq}\). This gives an exponentially local Hermitian linear band construction on an affine clock. Implementing general time-dependent clock profiles and realizing the same bands by the autonomous spin Hamiltonian are additional dynamical problems. [Native axial dispersion](TENSOR_WAVE_VOLUME_LIMIT.md)

## A positive nearest-neighbor comparison on the reduced space

Use either axial TT polarization of the free low-energy theory with speed one. On the canonical chain write \(d_b=(h_{i+1}-h_i)/a,\ \bar p_b=(p_i+p_{i+1})/2\). Define the bond operators
\[
 e_b=\tfrac14(p_i^2+p_{i+1}^2)+\tfrac12d_b^2,\qquad
 j_b=-\tfrac12\{\bar p_b,d_b\}.
\]
Their sum of energies is the measured free, zero-pin axial spring and kinetic energy. The current follows from conserving the site energy \(p_i^2/2+(d_{i-1}^2+d_i^2)/4\). In particular \(e_b\pm j_b=(\bar p_b\mp d_b)^2/2+(p_i-p_{i+1})^2/8\ge0\). This square identity also holds on replacing \(p,h\) by self-adjoint finite-spin quadratures. The exact canonical continuity equation is used for the axial wave limit.

Sample the clock at bond midpoints. Two local positive evolutions, for \(1+u>0,\ |s|<1\), are
\[
 H_{\rm lin}=a\sum_b(1+u_b)(e_b+s_bj_b),\qquad
 H_{\rm graph}=a\sum_b\frac{1+u_b}{1-s_b^2}(e_b+s_bj_b).
\]
At a flat clock **the complete Hamiltonians are identical**, so every preparation, ground-state correlation and flat-clock experiment agrees. Their first response to arbitrary \(F\) also agrees. Positive microscopic spin bond operators allow either choice of coefficients. The nonlinear denominator is a choice of controlled coupling in this comparison. Flat-state selection supplies no assignment between the two. On the continuum axial wave the right and left propagation speeds are \(\pm(1+u)(1\pm s)\) for the linear choice and \(\pm(1+u)/(1\mp s)\) for the graph choice. The latter passes the closed-pulse test; an extra term \(s^2 e_b\) already distinguishes their second-order dynamics. Both nearest-neighbor chains have finite-spacing errors relative to full affine refoliation, as the preceding band theorem requires.

To measure the difference at finite frequency, take a ring of length \(2\pi\) and \(F=\epsilon\sin^4(t)\cos x\) for \(0\le t\le\pi\), zero outside. Prepare a right-moving mode \(p=2\) and read out \(p'=4\) after removing their flat phases. In a continuum plane-wave normalization \(\langle p'|:e(x):|p\rangle=\sqrt{pp'}e^{i(p-p')x}/(2\pi)\) for \(p,p'>0\). Through order \(\epsilon^2\), the two Hamiltonians differ by \(-\epsilon^2\sin^8t\int dx\,\sin^2x\,e(x)\). All iterated first-order terms cancel in taking the difference. Since \(\int_0^\pi\sin^8t\,e^{2it}dt=-7\pi/32\), the resulting interaction-picture mode conversion is
\[
 \mathcal A_{\rm lin}(4,2)-\mathcal A_{\rm graph}(4,2)
       =i\,\frac{7\pi\sqrt2}{64}\epsilon^2+O(\epsilon^4).
\]
Translation by half the spatial period changes the sign of \(\epsilon\) while preserving this matrix element, which explains the fourth-order remainder. The graph continuum solution transports the two chiral canonical currents along the rays with their ordinary Jacobian. At the two flat endpoints their full adjoint action equals flat propagation. A state-independent phase is invisible to this mode readout. An overall phase is an additional issue when comparing coherently controlled branches of quantum clocks. [Torre and Varadarajan on quantization for arbitrary slices in 1+1 dimensions](https://doi.org/10.1103/PhysRevD.58.064007)

The checker directly propagates the canonical lattice data and measures the positive-frequency output component. Smooth continuum data sampled at sites have \(O(a^2)\) residual in both Hamilton equations, by the symmetric endpoint and midpoint differences. The same accuracy holds for a spatial derivative of the first residual. For a linear driven error system the uniformly positive bond energy controls \(\|p\|^2+\|d\|^2\), and its relative time derivative is bounded for the smooth fixed pulse. The energy inequality therefore gives \(O(a^2)\) convergence of the finite-time mode readout. At \(\epsilon=.025\) and 256 sites the linear amplitude divided by \(\epsilon^2\) was \(0.000681+0.484805i\), while the graph value was \(-0.000002-0.000964i\). The finite-amplitude difference was within \(0.000705\) of the continuum second-order coefficient. [Ray, finite lattice and Fourier-coefficient checks](scripts/tensor_reduced_refoliation_echo.py)

This experiment tests the measurable action of a putative slicing freedom on the reduced wave. An uncoupled spectator outside the algebra of all these preparations and observations cannot be distinguished using them alone. Conversely, mode conversion after a flat-to-flat ripple demonstrates a physical coupling if the proposed clock and fixed rods have been independently realized. The derivation supplies a condition and a signal for that realization. It does not identify the two different controlled evolutions with two different autonomous ground states.
