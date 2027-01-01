# The calibrated stationary vacuum fails a gravitational-wave inertia test

Consider the [stationary scalar–Proca Hamiltonian](STATIONARY_SIGNED_VACUUM.md) with the [finite Newton coupling mass calibration](STATIONARY_FINITE_NEWTON_LIMIT.md). Its static energy assigns the Einstein stiffness to a spatially varying transverse, traceless metric perturbation. Switching on time dependence in the same microscopic clock gives a different prediction. A subset of physical scalar-pair transitions already makes the inertia of this polarization diverge. The test uses a nonzero spatial wave number and keeps the lapse and shift fixed throughout.

## Static stiffness and the dynamical prediction of GR

Set \(q_{xx}=e^{2\sigma f(z)},\ q_{yy}=e^{-2\sigma f(z)},\ q_{zz}=1,\ N=1,\ \beta=0\) on a periodic cube of volume \(V\), with \(f=\sqrt2\cos kz,\ k\ne0\) an allowed wave number. Its tangent at zero strain is a plus-polarized transverse, traceless wave. Its linearized spatial curvature component \(R_{xzxz}=-\sigma f''\) is nonzero. The volume element is one. Direct calculation gives \(R_q=-2\sigma^2(f')^2\) and \(K_{ij}K^{ij}-K^2=2\dot\sigma^2 f^2\). Consequently the Einstein quadratic action per volume is
\[
 {1\over8\pi G}\int dt\,(\dot\sigma^2-k^2\sigma^2).
\]
In the convention with factors \(1/2\) in front of kinetic and potential terms, the target inertia density is \(I_{\rm GR}=1/(4\pi G)\) and the stiffness density is \(K_{\rm GR}=k^2/(4\pi G)\). The stationary mass calibration gives \(K_X\to K_{\rm GR}\) at fixed \(k\).

## A lower bound from three physical scalars

Write all inertias and stiffnesses below per volume. The instantaneous Hamiltonian has no separate velocity coupling. For a unique gapped physical ground state its induced inertia is
\[
 I_X={2\over V}\sum_{n>0}{|\langle n|\partial_\sigma H|0\rangle|^2\over(E_n-E_0)^3}.
\]
This follows by expanding the even retarded force response below its first threshold. The frequency-independent second derivative of the Hamiltonian contributes to the static stiffness. Contributions to inertia from mutually independent sectors are nonnegative. [Spectral derivation of adiabatic mass](https://arxiv.org/abs/1309.6354)

At the smallest squared mass \(X\) the calibrated model contains three real scalar oscillators of the ordinary positive-energy kind. For each scalar its perturbation is
\[
 \partial_\sigma H=\int f(z)\big[(\partial_y\phi)^2-(\partial_x\phi)^2\big]\,d^3x .
\]
It creates pairs with total momentum \(\pm k\hat z\). Expansion in normalized real-scalar modes gives for one species
\[
 I_{\rm sc}(k)=\int {d^3p\over(2\pi)^3}
 { (p_x^2-p_y^2)^2\over E_+E_-(E_++E_-)^3},\qquad
 E_\pm=\sqrt{X+|\mathbf p\pm k\hat z/2|^2}.
\]
Here the integral is the infinite-volume form, with a momentum sum at finite volume and the centered momentum shifted by a half transfer there. The two signed Fourier components have total squared weight one. Equivalently, for a real stiffness matrix \(A\) the expression is \((4V)^{-1}\sum_{ij}|(\partial_\sigma A)_{ij}|^2/[\omega_i\omega_j(\omega_i+\omega_j)^3]\) in an orthonormal eigenbasis of \(A\). This provides a direct check independent of pair counting.

Keep only pairs for which *both* spatial momenta have norm at most \(\sqrt X\). At fixed \(k\ne0\), rescale \(\mathbf p=\sqrt X\,\mathbf u\). The region converges to the unit ball and the angular mean of \((u_x^2-u_y^2)^2\) is \(4|\mathbf u|^4/15\). Dominated convergence, or Riemann sums on the fixed torus whose rescaled mesh tends to zero, gives
\[
 \liminf_{X\to\infty}{I_X(k)\over X}\ \ge\
 {1\over20\pi^2}\int_0^1{u^6\,du\over(1+u^2)^{5/2}}
 ={19/(6\sqrt2)-(5/2)\operatorname{arsinh}1\over20\pi^2}
 =0.00018104832147\ldots .
\]
Take the spatial regulator fine enough to resolve these momenta for each \(X\), as required by the stationary result. The restricted sum stays finite at each \(X\), so this lower bound requires no subtraction or choice for the high-momentum part of the inertia. With a continuum spherical cutoff taken large at fixed mass, even a single scalar contributes a leading \(\Lambda_{\rm cut}^2/(120\pi^2)\). The two separate limits both expose the problem with passive instantaneous coupling.

In particular, transverse, traceless response at a fixed nonzero wave number fails even with the geometric trace held at zero. Finite normalization of the geometric strain scales its squared stiffness and inertia together. An independent velocity interaction or a microscopic constrained clock could change the response. Ordinary spatially uniform time is fixed here by the carrier dispersion \(\omega_p^2=X+p^2\).

## What a propagating collective coordinate would do

The external metric source itself has no propagator. If the chosen strain is promoted to one independent collective coordinate with no extra velocity interaction, the linear-response inverse propagator at finite regulator, per volume and below its coupled bath gap \(\Delta\), is
\[
 D(s)=K_X-s I(s),\qquad I(s)= I_{\rm bare}
 +{2\over V}\sum_{n>0}{|\langle n|\partial_\sigma H|0\rangle|^2\over
 \Delta_n^3(1-s/\Delta_n^2)},\qquad s=\omega^2,\quad I_{\rm bare}\ge0 .
\]
Fix a nonzero \(k\) and a uniform positive lower bound on the coupled gap. On fine finite regulators the stiffness is positive and tends to \(K_{\rm GR}\). When \(K_X/I(0)<\Delta^2\), monotonicity of \(sI(s)\) yields a unique subgap zero with \(0<s_*\le K_X/I(0)\). The magnitude of its residue in \(s\) is at most \(1/I(0)\). Hence this single-coordinate completion has a pole tending to zero frequency and zero weight even at fixed nonzero \(k\). The direct external-source inertia mismatch precedes this conditional pole argument and requires no assumption about other metric modes. A model adding time-dependent microscopic transport, physical constraints, or further coupled geometric modes needs its own calculation of the physical propagator.

The finite-lattice test at \(5^3\) sites compares a real-space finite difference of the oscillator Hamiltonian with the independently summed momentum-pair formula. It gives \(0.01507800498\) and \(0.01507800496\) per species. A separate integration over the intersection of the two allowed momentum balls at \(k=1,\ X=10^{10}\) gives \(I_{\rm restricted}/X=0.000181046922149\) for three species. [Executable test](scripts/tensor_stationary_tt_wave.py)

There is a specific reason to keep the isolated-mode qualification at finite mesh. For a real scalar using the forward differences \(D_i\) of mesh width \(a\), take the transverse shift profile \(f(e_x-e_y)\) at the same transfer. Set \(L=D_x^\dagger D_x-D_y^\dagger D_y\). The shear force is \(F_\sigma=-\phi^T fL\phi\). The symmetric part of \(D_x-D_y\) is \(-a L/2\). Thus the shift force contains \((a/4)i[H_0,F_\sigma]\), plus a term odd under simultaneous reversal of the two transverse coordinates at zero shift. This commutator has a purely imaginary relative transition matrix element. Its contribution to the symmetric cross inertia is zero, but its contribution to the antisymmetric response has magnitude \((a/2V)\sum_{n>0}|\langle n|F_\sigma|0\rangle|^2/\Delta_n\). This identity is for the indicated scalar sector. A continuum projection or elimination involving the full dynamical shift would require control of all carrier contributions and the regulator limit.

The full forward-copy shear–shift response has since been evaluated, and reflected copies give an independent test with the tensor block exactly isolated. A modified microscopic clock can supply adjustable finite inertia. A different matter vacuum with two transverse translation symmetries gives a finite equal-speed response for both shears and an explicit test of the missing area constraint. [Full shift response](STATIONARY_TT_SHIFT_BERRY.md) · [Reflection test](STATIONARY_TT_CONSTRAINT_SYMMETRY.md) · [Velocity coupling](YUKAWA_STRAIN_TRANSPORT.md) · [Two-polarization vacuum](TWO_FIBER_VACUUM_SHEAR.md)
