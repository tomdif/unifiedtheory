# The complete static-lapse energy and a change of time direction

There is a local modification of the Hodge clock whose full vacuum energy at every positive static lapse has a spatial Einstein limit. It also admits an experiment that detects the microscopic choice of time at the next derivative order. Work on a smooth spatial three-torus with positive lapse \(N(x)\), metric \(q\), and the external clock Hamiltonian and compensating carriers specified in the companion calculation. Its exact finite-regulator ground energy is
\[
 E_{a,M}(q,N)=\sum_{j=1}^4 c_j
   (\operatorname{Tr}_1-3\operatorname{Tr}_0)
   \sqrt{N(\Delta_{a,p}+jM^2)N},\qquad c=(-1,3,-3,1).
\]
In this notation \(p\) is the degree of the trace. The compensating local oscillator and fermion sectors preserve every earlier first clock derivative and cancel the original positive cost for a nonconstant lapse on flat space. They change the microscopic Hamiltonian away from uniform lapse. [Finite construction and checks](HODGE_STATIC_LAPSE_ENERGY.md) · [Spatial Hamiltonian and first insertion](HODGE_LOCAL_CLOCK_CURVATURE.md)

## A four-dimensional spectral representation

For a finite positive matrix the integral of \(\log(\omega^2+\lambda)\) over \(d\omega/(2\pi)\) equals \(\sqrt\lambda\) up to a constant, as follows by differentiation. Factor the matrix as \(N[\Delta_p+\mu+\omega^2N^{-2}]N\). The factors \(N\) and the integration constants cancel in the mass differences. This gives a log determinant per unit auxiliary time on the cover \(\mathbb R\times T^3\) of
\[
 P_p+\mu=\Delta_{p,q}-N^{-2}\partial_\tau^2+\mu.
\]
This Fourier representation concerns the static energy. It makes no assertion about states prepared by time-dependent microscopic clocks.

The lattice limit here includes the full spectrum and spatially variable lapse. In the log representation the third mass difference is the integral of \(2M^6 R^3\) over three unit intervals, where \(R=(D_a^2+\mu+\omega^2 N^{-2})^{-1}\), \(\mu=M^2(1+t_1+t_2+t_3)\), followed by the frequency integral and grade trace. To see the uniform bound put \(u=\mu+\omega^2\), \(J=(D_a+i\sqrt u)^{-1}\). Then
\[
 R=J[I+J^\dagger\omega^2(N^{-2}-1)J]^{-1}J^\dagger .
\]
The middle matrix is bounded below by \(\min(1,\inf N^{-2}) I\). The six outer resolvent factors in \(R^3\) give the trace bound \(C_M(1+\omega^2)^{-3/2}\) by the local cochain estimates. Strong convergence of the middle matrices and their inverses, and Schatten convergence of the outer factors, give trace convergence at each \(\omega\). The same domination survives differentiation through second order in \(N,q\) on smooth compact positive families, since \(\sqrt uJ\) and its derivatives are bounded there. This proves the continuum limit of the mass-filtered trace before any large-mass approximation. [Details of the lattice estimates](HODGE_LOCAL_CLOCK_CURVATURE.md)

In the measure of \(g=N^2d\tau^2+q\), multiplication by \(N^{-1/2}\) unitarily transfers \(P_p\) to the connection Laplacian of \(g\) with the original spatial bundle connection and endomorphism \(U_N+\mathcal R_p\). Here \(\mathcal R_0=0\), \(\mathcal R_1=\mathrm{Ric}_q\), and \(U_N=-\nabla_q^2\log N/2-|d\log N|_q^2/4\) uses the divergence-of-gradient sign for \(\nabla_q^2\). The rank difference vanishes and the first heat coefficient of \(P_1-3P_0\) in trace notation is \(-R_q\) pointwise. The heat weight after the Fourier logarithm is \(w_M(t)\,dt/t\), \(w_M=e^{-M^2t}(1-e^{-M^2t})^3\). The next integrated heat coefficient contains \((U_N-R_g/6)R_q+|\mathrm{Ric}_q|^2/2-|\mathrm{Rm}_q|^2/12\). Total divergences integrate to zero per unit time on this product. The heat expansion thus gives
\[
 E_M=-C_3M^2\int N R_q\,dV_q
 +{\log(32/27)\over16\pi^2}
 \int N\left[(U_N-R_g/6)R_q+\tfrac12|\mathrm{Ric}_q|^2-\tfrac1{12}|\mathrm{Rm}_q|^2\right]dV_q
 +O_{q,N}(M^{-2}),
 \qquad C_3={9\log3-14\log2\over16\pi^2}.
\]
This includes finite lapse changes. The integrated leading term equals the full Einstein action per unit time of the static four-metric up to the specified normalization. On the closed slice \(\int N(R_g-R_q)\,dV_q=-2\int\nabla_q^2N\,dV_q=0\). [Heat coefficient conventions](https://arxiv.org/abs/hep-th/0306138)

## A decisive observer test on one geometry

Use \(ds^2=dt^2+dx^2+e^{2u(x)}(dy^2+dz^2)\), periodic in \(x\), on the homogeneous cover in the other coordinates. Compare the response when \(t\) or \(y\) is the auxiliary time. Both give the same leading Einstein term. For \(u(x)=\epsilon\cos(kx)\) the exact second derivative at \(\epsilon=0\) of the first minus second heat-trace density at heat time \(t_h\), in unit coordinate volume, is
\[
 (4\pi t_h)^{-2}\,s[2-(2+s)F(s)],\quad
 F(s)=\int_0^1e^{-sv(1-v)}dv,\qquad s=t_h k^2.
\]
One direct derivation uses densitized spatial forms. With \(l\) warped spatial directions, the scalar potential from the \(x\)-density is \(lu''/2+l^2u'^2/4\); the corresponding longitudinal one-form has \(-lu''/2+l^2u'^2/4\), and each warped transverse component has \((l/2-1)u''+(l/2-1)^2u'^2\). Only longitudinal–transverse pairs mix, with entries \(2i p_j e^{-u}u'\) and their adjoints. Both slicings have the same transverse scalar principal potential \(p_t^2+e^{-2u}(p_y^2+p_z^2)\). In the difference with \(l=2\) and \(l=1\), the quadratic heat insertion gives \(2s\) in the cosine Hessian and the two linear insertions give \(-s(2+s)F(s)\); integrating the flat momentum yields the displayed prefactor. Direct diagonalization of both warped operators at nonzero amplitudes matched the three predicted Hessians within \(1.35\times10^{-9}\). [Independent spectral computation](scripts/tensor_static_clock_slicing.py)

For \(s>0\), \(F(s)\ge 2(1-e^{-s/2})/s>2/(2+s)\), so the difference is strictly negative at every nonzero spatial momentum. The small-\(s\) term is \(-2s^2/3\) before the heat-density prefactor. It survives the mass integral with coefficient \(\log(32/27)\). A slicing-independent local term added to both experiments cancels from their difference.

Changing the finite mass weights can remove finitely many derivative coefficients. It cannot restore agreement at all wavelengths within this spatial-forms lift. Suppose a finite sum \(w(t)=\sum_j w_j e^{-\mu_j t}\) with distinct positive masses and the required ultraviolet cancellations makes the integrated difference vanish for every small \(k\). In \(2-(2+s)F(s)\) the coefficient of \(s^n\) is \(-[2n/(2n+1)](-1)^{n-1}(n-1)!/(2n-1)!\) for \(n\ge1\). All are nonzero. Termwise differentiation at zero is justified by exponential decay of the filter. For all \(n\ge2\) this forces \(\int t^{n-2}w(t)dt=(n-2)!\sum_j w_j\mu_j^{-(n-1)}=0\). The finite Vandermonde system gives \(w_j=0\) for each mass. The explicit positive weight already fails at order \(k^4\). This test points to a change of microscopic carriers or their geometric couplings.

Using the frequencies of minimally coupled physical Proca and scalar fields changes the geometric carrier content. A local filled-band realization of their signed frequencies gives a four-dimensionally covariant stationary heat expansion with its Einstein term, including the stationary shift. [Stationary construction and assumptions](STATIONARY_SIGNED_VACUUM.md)
