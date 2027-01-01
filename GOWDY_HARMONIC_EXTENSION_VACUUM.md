# A local positive Hamiltonian for one polarized gravitational wave

Two auxiliary Gaussian coordinates and a harmonic extension into a half-line give a boundary field with an exactly computable vacuum. Requiring its inferred wave equation to be spatially local selects a nonzero coupling. At that coupling its equation agrees at every nonzero momentum with the polarized Gowdy wave in areal time. The auxiliary coordinates, their aperture, and the externally controlled clock are inputs to this construction.

## The one-particle problem

Use a circle of length \(2\pi\) with coordinate \(z\), depth \(y\ge0\), and internal coordinates \(X,Y\in\mathbb R\). The boundary oscillator annihilators \(\partial_X+X/2,\partial_Y+Y/2\) share the normalized ground amplitude \(g=(2\pi)^{-1/2}e^{-(X^2+Y^2)/4}\). Thus integration against \(|g|^2\) is expectation over two independent standard normals. At external time \(T>0\) impose the local positive penalty
\[
 \|(-\partial_y^2-\partial_z^2+\lambda^2X^2Y^2/T^2)\psi\|^2
 +\sum_{j=X,Y}\|(\partial_j+j/2)\psi(0)\|^2 .
\]
Give this penalty a large positive coefficient and add the boundary energy \(\|\psi(0)\|^2/2\). Quantize the resulting one-particle matrix by bosonic second quantization on fixed annihilation registers. Their empty state is a common ground state at every time. The local squares and the boundary energy use the indicated relative normalization.

For Fourier mode \(n\ne0\) define
\[
 \omega=(n^2+\lambda^2X^2Y^2/T^2)^{1/2},\qquad
 k=g e^{-\omega y},\qquad \sigma_n=\|k\|^2=\mathbb E[1/(2\omega)] .
\]
Here and below the spatial Fourier vector is normalized. The zero-penalty direction is unique, with normalized vector \(k/\sqrt{\sigma_n}\). A transverse gap estimate follows by writing any trial field as the sum of the Dirichlet inverse applied to its bulk residual and the harmonic extension of its boundary value. Those two maps have norms at most \(|n|^{-2}\) and \((2|n|)^{-1/2}\), respectively. The boundary oscillator gap bounds the squared norm of the trace component orthogonal to \(g\) by the boundary penalty. Subtracting the harmonic extension of the trace component parallel to \(g\) and using Cauchy–Schwarz gives a lower bound \((|n|^{-4}+1/(2|n|))^{-1}\) on the transverse penalty, first on smooth trial fields and then by form closure.

On the normalized direction the boundary energy is \(1/(2\sigma_n)\). Its Berry connection vanishes because the normalized vector is real, and translation symmetry forbids mixing of distinct momenta. The linear readout \(\langle g,\int\psi\,dy\rangle/2\) on that direction equals \(\sqrt{\sigma_n}\). Its positive-frequency wave is consequently
\[
 v_n(T)=\sqrt{\sigma_n(T)}\exp\!\left[-i\int^T\frac{dt}{2\sigma_n(t)}\right].
\]
This predicts both the quadrature variance and the phase. A static equal-time variance on its own would leave the phase undetermined.

The construction has an ordered regulator prescription. At finite depth \(D\) impose a Dirichlet wall and use the profile \(g\sinh[\omega(D-y)]/\sinh(\omega D)\). Its squared norm per unit \(|g|^2\) is \(\coth(\omega D)/(2\omega)-D/(2\sinh^2(\omega D))\). Start with a finite matrix regulator, take the penalty to infinity on a compact positive-time interval, then take the spatial, depth and channel limits mode by mode. In finite dimension smoothness and a positive transverse gap give the moving-subspace evolution by integration by parts against the rapid transverse phase, or the gapped adiabatic theorem applied to the penalty plus the scaled boundary energy. The finite-depth integration functional has norm \(\sqrt D/2\) in the depth and channel variables. Its compressed matrix elements have a limit; the uncompressed infinite-depth functional has no bounded extension to the one-particle Hilbert space.

## Selecting the coupling by spatial locality

Write \(A=\lambda^2\) and \(B=9\lambda^4\), the second and fourth moments of \(\lambda XY\). Expansion of the positive square root yields
\[
 \sigma_n=\frac1{2|n|}\left[1-\frac{A}{2(nT)^2}
             +\frac{3B}{8(nT)^4}+O((nT)^{-6})\right].
\]
Taylor remainders and their first two time derivatives are bounded using the finite Gaussian moments on compact positive-time intervals. By direct differentiation the negative ratio \(-v_n''/v_n\) is real and equals
\[
 \frac1{4\sigma_n^2}-\frac{\sigma_n''}{2\sigma_n}
 +\frac{(\sigma_n')^2}{4\sigma_n^2}
 =n^2+\frac{A}{T^2}+\frac{3(A^2-B+2A)}{4n^2T^4}
 +O(n^{-4}T^{-6}).
\]
A translation-invariant scalar equation of the form \(\partial_T^2 v-\partial_z^2v+V(T)v=0\) requires the inverse-square momentum coefficient to vanish. Within this family the solutions are \(\lambda=0\) and \(|\lambda|=1/2\). This tests locality in a specified boundary field and canonical time normalization.

At the nonzero root, \(\mu=|XY|/(2T)\) has density \(4T K_0(2T\mu)/\pi\), obtained by integrating the Gaussian joint density on the product level sets. Consequently
\[
 \sigma_n=\frac{2T}{\pi}\int_0^\infty
   \frac{K_0(2T\mu)}{\sqrt{n^2+\mu^2}}\,d\mu
 =\frac{\pi T}{4}\big[J_0(|n|T)^2+Y_0(|n|T)^2\big].
\]
For the last step put \(\mu=|n|\sinh t\) and apply Nicholson's integral at order zero. The Bessel Wronskian fixes the phase, giving \(v_n=\sqrt{\pi T}\,H_0^{(2)}(|n|T)/2\) up to a constant unit phase. The resulting field satisfies
\[
 \xi_{TT}-\xi_{zz}+\frac{\xi}{4T^2}=0,
 \qquad \phi=\frac{\xi}{\sqrt T},\qquad
 \phi_{TT}+T^{-1}\phi_T-\phi_{zz}=0 .
\]
The second equation is the polarized Gowdy equation. The chosen vacuum has finite excitation energy relative to the instantaneous massless canonical variables at each positive time. Indeed the large-argument Hankel expansion gives negative-frequency coefficient \(O(|n|^{-2})\) for \((\xi,\partial_T\xi)\), and \(\sum_{n>0}n\,n^{-4}<\infty\). [Nicholson's integral](https://dlmf.nist.gov/10.9.E30) · [Large-argument expansions](https://dlmf.nist.gov/10.17) · [Canonical Gowdy dynamics](https://arxiv.org/abs/gr-qc/0603006).

## Realizing the two auxiliary coordinates with finite spins

Each continuous boundary oscillator can be replaced by a spin \(j=R/2\). On the two independent registers use the on-site boundary penalty \(\sum_{i=1}^2(j-J_{z,i})\) and use the two transverse observables \(X_R=2J_{x,1}/\sqrt R\), \(Y_R=2J_{x,2}/\sqrt R\) in the bulk. The boundary penalty has a unique product ground and a unit gap. In the transverse eigenbasis it is tridiagonal per register, and the squared mass is diagonal. The spectral law of each transverse observable in that ground is the law of the sum of \(R\) independent fair signs divided by \(\sqrt R\). This follows by realizing a highest-weight spin as the symmetric product of \(R\) spin-up qubits. Thus no continuous Gaussian profile need be programmed. The choice of two spin registers, their transverse product coupling, the half-space and the clock are still microscopic inputs.

There is a quantitative continuum limit. Write \(s=(|n|T)^{-1}\), \(F_R=2|n|\sigma_{n,R}=\mathbb E[(1+(\lambda sX_RY_R)^2)^{-1/2}]\). Replacing the fair signs by unit normals one at a time costs \(O(1/R)\) times the supremum of the fourth derivative in the normalized sum, by Taylor expansion to order three. Conditional on the opposite coordinate, that derivative is bounded by a constant times \((\lambda s)^4\) times its fourth power. The fourth moments are at most three at every replacement. The same argument applies to the first two logarithmic derivatives in \(s\), since the fourth derivatives of \((x\partial_x)^j(1+x^2)^{-1/2}\) are bounded for \(j=0,1,2\). Consequently the errors in \(F_R\) and in both of these derivatives are \(O((\lambda s)^4/R)\). With \(|\lambda|=1/2\), on every compact positive-time interval the instantaneous phase rate differs from the Hankel rate by \(O(1/(R|n|^3))\), and the inferred squared wave frequency differs by \(O(1/(Rn^2))\). These estimates concern the transverse-spin limit after compression onto the harmonic extension.

Finite spin cannot give *exact* locality at nonzero gain. Its second, fourth and sixth squared-mass moments are determined by
\[
 A=\lambda^2,\quad B=\lambda^4(3-2/R)^2,\quad
 D=\lambda^6(15-30/R+16/R^2)^2 .
\]
Here \(A,B,D\) are the first three moments of the squared label \(\lambda^2X_R^2Y_R^2\). For \(R>1\) cancelling the \(1/(n^2T^4)\) dispersion selects \(A=2/[(3-2/R)^2-1]\). But the next coefficient, that of \(1/(n^4T^6)\), is
\[
 \frac{4A^3+8A^2-9AB-30B+5D}{8}
 =-\frac{5R^2(69R^2-116R+52)}{16(R-1)^2(2R-1)^3}<0 .
\]
It follows by retaining one more term in the variance expansion. For \(R=1\) the leading coefficient already excludes nonzero gain. At fixed gain \(1/2\), \(n=1,T=0.8\), the absolute variance error falls from 0.0021051 for four spins per register to 0.00008406 for 128. The test diagonalizes the actual spin boundary matrix and checks the second obstruction using exact rational arithmetic. [Finite-spin reproduction](scripts/tensor_gowdy_spin_aperture.py).

There is an inverse characterization in the continuum. For an unknown finite number of independent multiplicative controls with regular densities at zero, short-time commutation of separated gradient readings selects two factors and fixes the unknown clock dependence. If the controls have identical symmetric laws, each is Gaussian. The proof works on any open interval and allows an arbitrary positive twice differentiable starting profile. The multiplication rule matters. For example, a single uniform random coordinate passed through the quantile function of the product law would give the same variance and phase at all momenta. [Causal measurement and proof](GOWDY_CAUSAL_CLOCK_SELECTION.md) · [Determining the clock profile](GOWDY_CLOCK_PROFILE_FROM_LOCALITY.md) · [Determining the probability law](GOWDY_LOCALITY_SELECTS_VACUUM.md).

## Checks and scope

An explicit 45-dimensional matrix with nearest-neighbor boundary locks gives a unique zero-penalty direction and transverse gap 1.42841 at the tested mesh. In a separate moving-clock matrix test, increasing the penalty from 30 to 100 to 300 decreases the full evolved-state error from 0.004516 to 0.000857 to 0.000221 relative to the predicted compressed phase. The continuum identity is an analytic calculation for every nonzero mode. The matrix evolutions probe a fixed finite mesh. [Reproduce the finite matrix and continuum checks](scripts/tensor_gowdy_harmonic_extension.py).

The clock is external even when its profile is fixed by causality. For instance, adding an ordinary quantum clock kinetic term \(p_T^2/(2I)\) would add a geometric scalar energy \(\hbar^2\|\partial_T(k/\sqrt\sigma)\|^2/(2I)\). The original spatial spin Hamiltonian has yet to supply the two transverse products and the depth constraint. The wave has one polarization, with the independent homogeneous mode outside the normalizable radiation band. Quantum proper-time measurements on this vacuum and the interaction with a second polarization have separate domain tests. [Inverse-metric domain](GOWDY_PROPER_METRIC_DOMAIN.md) · [Nonuniform clocks](GOWDY_SPACELIKE_GRAPH_COLLAR.md) · [Two-polarization interaction](GOWDY_TWO_POLARIZATION_VERTEX.md).
