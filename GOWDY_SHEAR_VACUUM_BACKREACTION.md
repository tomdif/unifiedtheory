# Vacuum backreaction on a moving homogeneous gravitational shear

The second polarization gives a test of a proposed microscopic Hamiltonian even on a spatially homogeneous solution. The shape of its vacuum fixes a finite change in the speed of the background shear at fixed conserved momentum. A bosonic number Hamiltonian can reproduce the entire outgoing linear wave and miss that change. The canonical implementation of the same wave supplies two separately identifiable contributions to the shear reading.

## Deriving the physical frequency from the microscopic bonds

Use the existing shape space with Fermi metric \(dy^2+\cosh^2y\,dx^2\) and nearest-neighbor potential proportional to \(\cosh d_{ij}-1\). The hyperboloid gives \(\cosh d_{ij}=\cosh y_i\cosh y_j\cosh(x_i-x_j)-\sinh y_i\sinh y_j\). On a circle of length \(2\pi\) use area time \(T>0\), spacing \(a=2\pi/N\), wave speed one, and inertia \(I(T)=T\). In a convention with normalized spatial integration the classical kinetic density is \((p_y^2+\operatorname{sech}^2y\,p_x^2)/(2T)\) and the potential density is \(T(\cosh d_{ij}-1)/a^2\). The homogeneous family has \(y_i=0\), \(p_{x,i}=p\), \(\bar x=x_*+p\log(T/T_*)\). The conserved momentum is the mean axial momentum density. The coordinate \(x\) is displacement along the chosen oriented target geodesic.

Expanding the native bond and inverse inertia at fixed momentum gives \(T(y_{i+1}-y_i)^2/(2a^2)-p^2y_i^2/(2T)\). The negative term is the transverse geodesic deviation of the hyperbolic target. The canonical variable \(q=\sqrt T\,y\) in each real nonzero Fourier mode then has quadratic Hamiltonian \((\pi^2+\omega^2 q^2)/2\), after a time-dependent canonical transformation independent of \(p\), with
\[
 k_a=\tfrac2a|\sin(na/2)|,\qquad
 \omega^2=k_a^2+(1/4-p^2)/T^2 .
\]
This is the Hessian at an exact native classical solution. Quantization here retains the Gaussian transverse fluctuations. Higher powers of the two fields, their operator orderings and the fluctuation of the homogeneous mode are separate problems. [Native hyperbolic Hamiltonian](QUANTUM_TWO_POLARIZATION_CLOCKS.md) · [Classical unpolarized Gowdy model](https://arxiv.org/abs/gr-qc/9307032).

## The outgoing state on the whole family of shears

The Gaussian with no incoming-frequency admixture at large positive \(T\) has \(u=\sqrt{\pi T}\,H^{(2)}_{|p|}(k_a T)/2\) up to a constant phase and \(\sigma=|u|^2\), in \(\hbar=1\) units. This is a choice of state and it differs from starting with the unsheared Hankel state at a finite time. A positive realization for all real \(p\), derived from local shear matrices without inserting Hankel functions into its coefficients, is given separately. The earlier extension with nonnegative bulk mass obeys \(\sigma\le 1/(2k_a)\) at every momentum. The outgoing state violates that inequality for every \(|p|>1/2\) at sufficiently high momentum because \(2k_a\sigma=1+(4p^2-1)/(8k_a^2 T^2)+O((k_aT)^{-4})\). Thus calibrating only on the stationary background could conceal a failure on moving backgrounds. [Positive shear construction](GOWDY_SHEAR_DEPTH_VACUUM.md) · [Prepared-state retarded response](GOWDY_RETARDED_TRANSVERSE_RESPONSE.md).

## A cyclic coordinate measures the missing vacuum phase

At finite mode cutoff let \(b=\bar x\) be the coordinate conjugate to \(p\), with \([b,p]=i\). In addition to \(p^2/(2T)\) each real oscillator contributes exactly \(q^2\partial_p\omega^2/2\) to \(\dot b\) in the quadratic Hamiltonian. The same result follows by spatially averaging \(\dot x=p_x\operatorname{sech}^2 y/T\) through second order. Longitudinal oscillators have \(p\)-independent frequencies to this order. The required transverse force per real mode is
\[
 \delta\langle\dot b\rangle= -p\sigma/T^2 .
\]
On a narrow smooth packet of homogeneous momenta the formula holds under the packet probability integral. Restoring \(\hbar\) multiplies the Gaussian contribution by \(\hbar\).

The microscopic one-particle variance gives two functions, the boundary excitation energy \(E=1/(2\sigma)\) and the real field-momentum correlation parameter \(d=\partial_T\sigma/(2\sigma)\). In a fixed Schrödinger field coordinate a normalized vacuum with real normalization at \(q=0\) is
\[
 \Omega(q;p,T)=(2\pi\sigma)^{-1/4}
       \exp[-q^2/(4\sigma)+i d q^2/2].
\]
Its physical time evolution has the additional phase \(-\int E\,dT/2\), obtained by substituting the Gaussian into the oscillator Schrödinger equation. A reading of \(b=i\partial_p\) on this evolving state also differentiates its shape. Its contribution at fixed overall phase is \(i\langle\Omega,\partial_p\Omega\rangle=-\sigma\partial_p d/2\). Hence the background velocity from the evolving oscillator vacuum is
\[
 \frac12\partial_p E-\frac12\partial_T(\sigma\partial_p d)
 =\frac{\sigma}{2}\partial_p\omega^2=-\frac{p\sigma}{T^2}.
\]
To check the identity use \(\dot\sigma=2d\sigma\) and the width equation \(\dot d=E^2-\omega^2-d^2\). Differentiation in \(p\) cancels the two terms proportional to \(d\partial_p d\). Both the vacuum phase and the change of the Gaussian with \(p\) enter the answer. Phase conventions change the two terms together.

In particular, the original fixed-register Hamiltonian \(p^2/(2T)+d\Gamma(h_{p,T})\) annihilates its oscillator vacuum apart from its bare background energy for all \(p\). Reading just \(i\partial_p\) on the bare register gives zero transverse force. Even adding \(E/2\) per real mode leaves the term \(-\partial_T(\sigma\partial_p d)/2\) to be measured. The canonical oscillator lift and the accompanying identification of \(b\) supply it. The usual Weyl-ordered quadratic generators fix the half quantum, but adding a scalar function of \(p,T\) is invisible to propagation at fixed \(p\). Selecting the correct physical background force is extra information. The test is exact for the quadratic fluctuation Hamiltonian and is a one-loop calculation for the nonlinear shape dynamics.

In phase-independent form the result is \(\partial_p\langle H_{\rm osc}\rangle+\partial_T A_p-\partial_p A_T\) with \(A_i=i\langle\Omega,\partial_i\Omega\rangle\). The term \(A_p\) is a connection component. Its antisymmetrized derivative gives the curvature. In the stated convention \(\langle H_{\rm osc}\rangle=E/2+A_T\). At \(p=1.1,k=2,T=0.7\), differentiating the microscopic mode phase and the overlap of neighboring normalized vacua gives \(-0.37510695-0.29865167=-0.67375862\); the native Hamiltonian gives \(-0.67375861\). The differential identities and the normalized Gaussian connection are also [checked in Lean](UnifiedTheory/Audit/GowdyMetaplecticVacuumForce.lean).

## A finite change in the background speed

Compare \(T\langle\dot b\rangle/p\) at nonzero \(p\) with its \(p\to0\) response at the same reading. Use the same clock, ordering, calibration of axial inertia, and homogeneous fluctuation prescription, or project onto nonzero transverse Fourier modes in both readings. In the second case the contribution of the transverse vacuum is \(-\hbar\Delta_p(T)\) to this difference to first order in \(\hbar\), with
\[
 \Delta_p(T)=\frac\pi2\sum_{n=1}^\infty
   [M_{|p|}(nT)^2-M_0(nT)^2],\qquad M_\nu^2=J_\nu^2+Y_\nu^2 .
\]
There are two real oscillators per positive momentum. The difference converges absolutely, and is strictly positive for \(p\ne0\) by Nicholson's integral with its positive factor \(\cosh(2pu)-1\). It can also be defined entirely from the individual normal variances mode by mode. Separate divergent contact variances have thereby dropped out. Allowing a different finite background Hamiltonian can change the velocity prediction; it leaves the measured difference of transverse variances intact. [Nicholson integral](https://dlmf.nist.gov/10.9.E30) · [Modulus asymptotics](https://dlmf.nist.gov/10.18).

For moduli on a circle of fixed length the late-clock value is \(p^2\zeta(3)/(2T^3)+O_p(T^{-5})\). The early-clock behavior has three regimes, writing \(v=|p|>0\):
\[
 \Delta_p(T)\sim
 \begin{cases}
 [\psi(1/2)-(\psi(1/2+v)+\psi(1/2-v))/2]/T,&0<v<1/2,\\
 T^{-1}\log(1/T),&v=1/2,\\
 2^{2v-1}\Gamma(v)^2\zeta(2v)/(\pi T^{2v}),&v>1/2 .
 \end{cases}
\]
For \(v<1/2\) the positive modulus difference is integrable at zero and infinity, so a Riemann sum gives its integral divided by \(T\). Nicholson's formula and \(\int_0^\infty K_0(a x)dx=\pi/(2a)\) reduce the coefficient to \(\int_0^\infty [\cosh(2vu)-1]/\sinh u\,du\), which gives the displayed digamma expression by expansion in decaying exponentials. At the threshold the small-argument integrand starts with \(1/x\), giving the harmonic sum. Above it multiply the mode sum by \(T^{2v}\) and use the small-argument Hankel coefficient through \(nT=1\); the remaining tail is \(O(1/T)\). These statements concern the one-loop coefficient. Near the singular epoch it can be too large for perturbation theory.

On the actual mesh replace \(n\) by \(k_a\) and count the even-mesh Nyquist oscillator once. With \(b_3=p^2/(2T^3)\) the continuum summand is \(b_3 n^{-3}+O(n^{-5})\). Since \(k_a=n[1-a^2n^2/24+O(a^4n^4)]\), the mesh gives
\[
 \Delta_{p,a}-\Delta_p=\frac{b_3 a^2}{8}\log(1/a)+O_{p,T}(a^2).
\]
The remainders are uniform on summing to \(\pi/a\): for the leading power the residual per mode is \(O(a^4 n)\) by smoothness of the sine ratio on that compact range, and for the asymptotic remainder its differentiated bound is \(O(n^{-6})\). The omitted tail is \(O(a^2)\). This provides a quantitative regulator test for the vacuum correction. [Mesh, Gaussian phase and bond checks](scripts/tensor_gowdy_shear_backreaction.py).
