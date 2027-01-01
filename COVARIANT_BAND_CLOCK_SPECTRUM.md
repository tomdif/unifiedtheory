# Which quantum spectrum can reproduce the filled band's spatial response?

At finite probe mass the filled band has a definite tensor stiffness and a measurable response to a spatially varying lapse. Keeping both measurements exactly as originally specified contradicts positive norm if their response is to be that of one Lorentz metric universally coupled to conserved sources. Changing the clock measurement gives an explicit alternative. Its linear quantum exchange has a massless graviton, positive massive tensor weight and an extra scalar pole. A physical clock detector realizes the required second variation. The full nonlinear quantum constraints have not been derived.

Throughout use the continuum, projected weak-mixing band at fixed mass \(m>0\), after the volume subtraction. Work about flat space on the infinite cover. The response coefficient is \(a>0\). Statements about a covariant inverse propagator assume one differentiable, parity-even, linearized diffeomorphism-invariant metric response, analytic continuation from Euclidean spacelike momentum, standard kinetic normalization at zero momentum, and linear coupling of that metric to arbitrary conserved sources. These assumptions are tests of a proposed completion. The original nonrelativistic probe is defined independently. [Spatial probe and scale limits](VOLUME_SCREEN_INDUCED_CURVATURE.md)

## Tensor waves and an obstruction from the unmodified clock

Let \(x=p_E^2\), \(z=x/(4m^2)\), \(L(z)=\arctan(\sqrt z)/\sqrt z=\int_0^1 (1+zu^2)^{-1}du\). The static tensor measurement gives the Euclidean spin-two inverse response
\[
 K_2(x)=x\,g(\sqrt z)=12m^2[1-L(z)] .
\]
Euclidean rotation invariance determines its continuation from static spacelike measurements if that invariance is realized. A positive local time completion of the two transverse amplitudes is particularly simple. For each amplitude \(h\) introduce fields \(\phi(u)\), \(0<u<1\), with flat Euclidean quadratic density
\[
 \frac12\int_0^1\bigl[3u^2(\partial_\mu\phi(u))^2+
                         12m^2(\phi(u)-h)^2\bigr]du.
\]
Eliminating \(\phi\) at momentum \(x\) gives exactly \(K_2(x)h^2/2\). The canonical Lorentzian oscillators have positive kinetic energy. Variation of \(h\) makes it the spring-weighted average of \(\phi\). A common displacement of all \(\phi\)'s is massless with unit wave speed. On its orthogonal complement in the norm \(\int3u^2|\phi|^2du\), the spring energy is at least \(4m^2\) times that norm, in mass-squared normalization. This follows by minimizing over the common displacement and using \(12m^2\ge4m^2(3u^2)\). Pinning or sourcing the algebraic variable \(h\) includes a contact susceptibility \(1/(12m^2)\). The propagating susceptibility excludes that contact. This local realization is a choice of time dynamics; the projected occupied band supplies the static measurement. [Ground-energy measurement on a helical wave](HELICAL_WAVE_BAND_RESPONSE.md)

Let \(P_2,P_0\) be the traceless and pure-trace projectors on the three-dimensional subspace transverse to a nonnull four-momentum; longitudinal gauge directions drop out on conserved sources. Normalize the quadratic metric energy as \(a\,h(K_2P_2+K_0P_0)h/4\). At zero frequency and wavevector along the third axis, a lapse variation has \(h_{00}=2n\), so its response is \(a(2K_2+K_0)n^2/3\). The original band's energy is linear in a positive lapse at fixed metric. Keeping that result on flat spatial geometry forces \(K_0=-2K_2\). This fails a positivity test even when one allows spatially nonlocal dynamics.

For \(s>4m^2\), let \(y=\sqrt{s}/(2m)>1\). On the upper rim of the timelike cut,
\[
 L(-y^2+i0)=\frac{1}{2y}\left[\log\frac{y+1}{y-1}-i\pi\right].
\]
Thus \(\rho_2(s)=-\mathrm{Im}[1/K_2(-s+i0)]/\pi>0\). The unmodified lapse would force the *massive* trace spectral density to be \(-\rho_2(s)/2\). A conserved source in the rest frame of this timelike momentum can have \(T_{0\mu}=0,\ T_{ij}=t\delta_{ij}\); this isolates the negative spectral weight. Positivity forbids it. The trace coefficient of the massless Einstein pole is compatible with two helicities; the contradiction is on an open interval of positive invariant mass. Contact terms do not change the discontinuity. [Conserved-source spectral representation, Niedermann and Padilla](https://arxiv.org/abs/1706.04778)

## Independent scalar measurement and a covariant alternative

The original band supplies more information than the two polarizations. Vary its **spatial** metric by \(q_{ij}=e^{2\sigma}\delta_{ij}\) at unit lapse. The quadratic coefficient of \(a|\sigma_k|^2\), after the flat volume subtraction, is
\[
 F_\sigma=24m^2\left[\frac{2+3z-z^2}{(1+z)^2}-2L(z)\right].
\]
To derive it, write \(b=m^2\). The squared resolvent energy is \(\gamma^2\partial_b^2\log\det(b+D)\), \(\gamma^2=96\pi a m^3\) held outside these derivatives. In the half-density representation the determinant differs from that of \(-\partial_i e^\sigma\partial_i+b e^{3\sigma}\) by a mass-independent term. For the Fourier transfer \(p\to p+k\) its linear vertex is \(p\cdot(p+k)+3b\). The second variation of the logarithm has a local term independent of \(k\), which cancels when subtracting its value at zero wavevector. With \(J(k)=L(z)/(8\pi m)\), the remaining bubble before the two derivatives is
\[
 -\tfrac12\left[\frac{k^2m}{8\pi}+(2b-k^2/2)^2J(k)-4b^2 J(0)\right].
\]
One obtains it by writing the vertex as half the sum of the two denominators plus \(2b-k^2/2\), with the mass derivatives removing ultraviolet constants. A direct convergent momentum integral after differentiation independently checks the result.

For spatial conformal strain the same two transverse projectors give \(F_\sigma=(2K_2+4K_0)/3\). Consequently the unique spin-zero kernel compatible with both *spatial* responses under the assumptions above is
\[
 K_0(x)=6m^2\left[\frac{5+7z-4z^2}{(1+z)^2}-5L(z)\right] .
\]
One nonlinear Euclidean functional that realizes both static spatial responses is
\[
 -\frac{3\pi}{2}\gamma^2\operatorname{Tr}_4(m^2-\Delta_g)^{-5/2}
 \quad\text{with a four-volume subtraction}.
\]
On every ultrastatic product metric, the trace per unit Euclidean time gives precisely the original squared spatial resolvent, because \(\int d\omega\,(m^2+\lambda+\omega^2)^{-5/2}/(2\pi)=2/[3\pi(m^2+\lambda)^2]\). This constructs a covariant Euclidean interpolation using a spacetime metric as an input. The interpolation changes the inhomogeneous lapse experiment. Its nonlinear Lorentzian unitarity is an open question.

The two-point mass spectrum can be proved analytically. Define
\[
 D(z)=-\frac{(1+z)^2}{6m^2 z}K_0(4m^2z)
      =\tfrac43+4z+5z\int_0^1\frac{(1-u^2)^2}{1+zu^2}du .
\]
The imaginary part of \(D\) has the sign of \(\mathrm{Im}\,z\), so it has no nonreal zeros on the physical sheet. It is strictly increasing for real \(z>-1\), with \(D(-1)=-6\) and \(D(0)=4/3\). This gives exactly one additional pole below threshold at \(x=-0.790427538\,m^2\), with positive residue \(0.317830842\). On the open massive cut the imaginary part of \(K_0\) is strictly positive, so \(\rho_0(s)=-\mathrm{Im}[1/K_0(-s+i0)]/\pi>0\). The threshold singularity of the kernel gives a zero of its reciprocal. Similarly \(K_2=12m^2 z\int_0^1 u^2/(1+zu^2)du\) has a strictly signed imaginary part and has only its massless zero off the cut.

Cauchy's formula, after subtracting the large-momentum constants, now gives
\[
 \begin{aligned}
 K_2^{-1}(x)&=\frac1{x}+\frac1{12m^2}
          +\int_{4m^2}^\infty \frac{\rho_2(s)}{x+s}\,ds,\\
 K_0^{-1}(x)&=-\frac1{2x}-\frac1{24m^2}
          +\frac{0.317830842\ldots}{x+0.790427538\ldots\,m^2}
          +\int_{4m^2}^\infty\frac{\rho_0(s)}{x+s}\,ds .
 \end{aligned}
\]
The massless combination is the usual two-helicity graviton on conserved sources. The noncontact massive terms admit a positive generalized-free-field representation with massive spin two and scalar states. This is a linearized physical Hilbert-space construction for the **changed** clock and the assumed covariant continuation. It does not derive the interaction vertices, the physical constraint projector, the extra degrees of freedom from the original dark band, or the empirical presence of the massive scalar. The extra mass and threshold both diverge as \(m\to\infty\). Numerical dispersion integrals reproduced the two inverse kernels with maximum absolute discrepancy below \(2\times10^{-10}\) in the reported checks. [Quadratic Hessians, poles and spectral integrals](scripts/tensor_covariant_band_spectrum.py)

## A local quantum detector for the required lapse response

The required response to a pure lapse perturbation has an exact sign and size at every spatial momentum:
\[
 \frac{2K_2+K_0}{3}
 =-18m^2\left(\frac{z}{1+z}\right)^2
              \int_0^1\frac{(1-u^2)^2}{1+zu^2}\,du
 =-\frac{3k^4}{5m^2}+O(k^6/m^4).
\]
The first identity follows by writing \((1+z)^2L(z)=1+5z/3+z^2\int (1-u^2)^2/(1+zu^2)du\). This is a measurable change from the zero second variation in the previous common occupied band.

For example, on a flat lattice let \(Z=\nabla^\dagger\nabla/(4m^2)\), \(Q=1+Z\). Add local harmonic boson modes for each internal label \(u\). Give their number-conserving one-particle Hamiltonian the positive matrix
\[
 S_u[N]=Q\{N+u^2\nabla^\dagger N\nabla/(4m^2)\}Q .
\]
The linear drive of their displacement is \(J_u[N]=\sqrt{18a}\,m(1-u^2) ZN\), where the final \(N\) denotes the vector of lapse samples. All microscopic coefficients are affine in \(N\). At positive \(N\) the oscillator ground energy shift is exactly \(-\langle J,S_u[N]^{-1}J\rangle\) by unitary displacement; the vacuum has zero number energy at unit lapse. Expanding about \(N=1\), then integrating the internal labels, gives precisely the displayed negative second variation in the convention that the energy coefficient multiplies \(|n_k|^2\). Finite quadrature uses finitely many local modes. Gradient, mass and scalar-product weights can use the measured spatial screen on a background. A uniform lapse produces no drive.

For a conformal spatial perturbation the mixed coefficient multiplying \(a n_k\sigma_{-k}\) in the real quadratic form (full Fourier sum) is \(J_{\rm old}=-24m^2[L(z)-1/(1+z)]\). Covariance requires \(J_{\rm cov}=4(K_0-K_2)/3\). Their difference is \(-48m^2 z^2/(1+z)^2\). This can also be achieved with finite-range microscopic couplings.

For clarity take an internal quadrature with nodes \(u\) and weights \(w_u>0\) of sum one. Write \(L=\nabla/(2m)\), \(Z=L^\dagger L\), \(A_u[N]=N+u^2L^\dagger N L\), \(c_u=\sqrt{18a}\,m(1-u^2)\), and \(d=24am^2/\sum w_uc_u\). Use a local scalar strain measurement \(X(q)\) which is zero on the flat background and whose linear response to \(q=e^{2\sigma}I\) is \(Z\sigma\). In a continuum geometry this is \(R^{(3)}/(16m^2)\). A measurement for general perturbations requires the corresponding linearized spatial scalar curvature row with compatible discrete derivatives. The scalar channel in the numerical test uses the given flat stencil.

Add \(dA_u[N]X\) to the original oscillator drive \(c_u ZN\). At unit lapse its pure-shape energy is \(-d^2\langle X,(1+u^2Z)Q^{-2}X\rangle\). Cancel it with two independent sets of oscillators. For each local row operator \(F\), use the normally ordered squares \(\|dX-F^\dagger b\|_N^2+\|b\|_N^2\), with positive lapse acting by site multiplication on each component. At unit lapse their minimum is \(d^2\langle X,(1+F^\dagger F)^{-1}X\rangle\) by completing the square. Give the stack \(F_2=(\sqrt 2 L,Z)^t\) weight \(1-u^2\) and \(F_1=L\) weight \(u^2\). The sum of their minima cancels the pure-shape energy exactly since \((1-u^2)Q^{-2}+u^2Q^{-1}=(1+u^2Z)Q^{-2}\). This works at unit lapse on a nonuniform geometry whenever both layers use the same measured \(L\). At flat geometry, \(X=0\), both companion vacua have zero energy at every positive lapse. The original *modified detector's* pure-lapse measurement is preserved even at finite perturbation amplitude.

The only term linear in both \(n\) and \(\sigma\) is the interference of the two drives. At unit background lapse it is \(-2d\sum w_uc_u\langle Zn,Q^{-2}Z\sigma\rangle\), exactly the required correction at every mesh momentum. No inverse powers of \(Q\) occur in the microscopic couplings. Finite quadrature preserves its chosen pure-lapse kernel exactly, and converges to the continuum target as the quadrature is refined. These added couplings fix static measurements. The unmodified fermionic Hamiltonian's directly measured time response and a nonlinear ambiguity of the metric extension are evaluated separately. [Executable detector checks](scripts/tensor_covariant_band_spectrum.py) · [Real-time shear and graviton scattering](BAND_VACUUM_DYNAMICAL_TESTS.md)
