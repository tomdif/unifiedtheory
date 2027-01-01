# Independent clock advances for a spatially resolved quantum gravitational wave

Two clocks at different spatial positions can advance in either order without erasing a polarized wave. The essential change from duplicating one helical oscillator is to retain the entire one-dimensional field of radiative data. The following calculation establishes unitary propagation on prescribed nonuniform area slices, including the backreaction on longitudinal lengths at the classical level. It starts in the polarized two-Killing-vector vacuum sector and uses its reduced field equation. The construction of the full microscopic proper-time generators is still open.

## Nonuniform area readings and their Fock representation

Take the marked periodic coordinate \(z\) of period \(2\pi\). In the expanding polarized Gowdy sector the canonical radiative field \(\xi=\sqrt T\,\phi\) satisfies
\[
 (\partial_T^2-\partial_Z^2+1/(4T^2))\xi=0 .
\]
Keep all Fourier modes for changes of slice, including the finite-dimensional homogeneous pair, which can mix with the other harmonics when the graph varies. Its initial oscillator complex structure can use any fixed positive frequency. Require a compact range of strictly positive areal time \(T\). The original coordinate is an area readout, distinct from the proper lapse. [Continuum reduction and periodicity](GRAVITY_FROM_CLOCK_CONSTRAINTS.md) · [Corichi, Cortez and Mena Marugán, polarized Gowdy quantization](https://arxiv.org/abs/gr-qc/0603006)

Consider smooth graphs \(T=f_s(z), Z=z\), with \(|b|=|\partial_z f_s|<1\) uniformly and \(v=\partial_s f_s\). On each graph the canonical data are \(\xi(f_s(z),z)\) and \(\Pi=\partial_T\xi+b\partial_Z\xi\). Solving for the derivatives at fixed \(z\) gives the graph Hamiltonian
\[
 H_s=\tfrac12\int\! dz\left\{\frac v{1-b^2}
       [\Pi^2+\xi'^2-2b\Pi\xi']+\frac{v\xi^2}{4 f_s^2}\right\}.
\]
The same formula follows from the Klein–Gordon symplectic flux through the graph. Existence and uniqueness of the classical Cauchy problem on the cylinder make the map between two graph readings independent of the interpolating smooth foliation. Changing the reading on two overlapping regions is permitted. This uses different Cauchy data at each spatial position.

These symplectic maps are implementable on one positive Fock space. Here is a derivation for the time-dependent mass. The massless evolution on arbitrary smooth spacelike cylinder graphs is unitarily implementable. In energy variables \((\omega^{1/2}\xi,\omega^{-1/2}\Pi)\) take \(\omega_n=|n|\) except for a positive reference frequency at zero. The massless graph propagators and inverses are bounded on \(H^{1/2}\oplus H^{-1/2}\), uniformly along a fixed smooth uniformly spacelike compact path. One can also see boundedness from the massless left- and right-moving profiles: graph restriction composes their periodic data with smooth circle diffeomorphisms, bounded on \(H^{1/2}\), with the transformed derivative bounded on \(H^{-1/2}\). The finite zero mode causes only finite-rank terms. [Torre and Varadarajan, *Quantum fields at any time*](https://arxiv.org/abs/hep-th/9707221)

In these variables the perturbation of the first-order generator has just one block \(-\omega^{-1/2}W_s\omega^{-1/2}\), with \(W_s=v/(4 f_s^2)\) acting by multiplication. Its Hilbert–Schmidt norm is bounded because
\[
 \sum_{n,j}\frac{|\widehat W_s(n-j)|^2}{\omega_n\omega_j}
 \le \Big(\sum_n\omega_n^{-2}\Big)\sum_l|\widehat W_s(l)|^2<\infty .
\]
Conjugating by the massless graph evolution preserves that bound up to the path's operator norms. In the resulting interaction picture, the integral equation with this bounded integrable generator gives an evolution differing from the identity by a Hilbert–Schmidt operator (integrate its product with the bounded perturbed propagator). Thus the antilinear part of the full symplectic map is Hilbert–Schmidt. The bosonic implementability criterion yields a unitary between any two such graphs. This proves finite particle number for the graph change. An energy-weighted trace would require a stronger bound. The one-dimensional summability used here fails in three spatial dimensions.

For a numerical test, two advances \(0.12(1+\cos z)\) and \(0.105(1+\sin2z)\) from \(T=1\) were applied in both orders. A superposition of independent standing gravitational waves gave the same final field and momentum to \(2.7\times10^{-12}\). Both agreed independently with the exact Bessel solutions pulled back to the final graph. Direct Bogoliubov particle-number partial sums over incoming and outgoing indices up to 12, 24, 48 and 72 were 0.0217312, 0.0217332, 0.0217335 and 0.0217336. The Hilbert–Schmidt estimate supplies the convergence argument. [Graph evolution and Bogoliubov calculation](scripts/tensor_gowdy_local_slices.py)

## A common quantum history and the phase that must be measured

Take any finite connected graph of such area readings. Fix the same initial Fock vacuum throughout. At each vertex \(e\), implement the symplectic map from the initial graph by \(U_e\), choosing its vacuum overlap real and positive. A Hilbert–Schmidt squeezed vacuum has nonzero overlap magnitude \(\det(1+\beta^\dagger\beta)^{-1/4}\), so this fixes the phase. For an edge from \(e\) to \(f\) use transport \(U_fU_e^\dagger\). All edge products telescope. The positive sum of squared edge differences has as its exact ground space \(\Psi(e)=U_e\psi/\sqrt{\#\text{vertices}}\) for arbitrary initial \(\psi\). With unit weights it is unitarily equivalent to the graph Laplacian tensored with the identity. If rigid translations are gauged, select the zero-total-momentum subspace on the initial slice and transport that projector with \(U_e\). A pair of opposite-momentum quanta survives. Keeping the initial translation operator fixed on every tilted slice would impose another restriction.

Independently declaring each edge vacuum amplitude real can spoil the kernel. Compared with the anchored transport, this replaces the holonomy of a loop by a scalar phase. Its magnitude as an angle is the phase of the cyclic product of overlaps of the anchored states \(U_e^\dagger|0\rangle\). In a real Fourier basis their squeezed matrices are \(Z_e=-\alpha_e^{-1}\beta_e\) with the Heisenberg convention \(U_e^\dagger aU_e=\alpha_e a+\beta_e a^\dagger\). The overlap phase for normalized squeezed vectors, apart from vertex phases, is \(-\mathrm{Im}\operatorname{Tr}\log(1-Z_f^\dagger Z_e)/2\). A finite Fourier-Galerkin experiment on nine real modes gave a nonzero angle of 0.00106686 radians around the four chosen readings. This example is a finite truncation; no continuum value for that angle is inferred. The anchored choice cancels this obstruction for the finite graph. Its links are supplied from propagated states and a common phase reference. The argument does not give a microscopic finite-range operator in space for each edge. [Explicit phase test](scripts/tensor_gowdy_local_slices.py) · [Torre on anomaly potentials and geometric phase](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.76.125012)

## Checking proper normal advances against the wave-dependent geometry

The longitudinal part of the four-dimensional metric is \(e^{2c}(-dT^2+dZ^2)\). For the chosen normalization of \(\phi\), classical vacuum reconstruction gives
\[
 \partial_Zc=T\phi_T\phi_Z,\qquad
 \partial_Tc=-1/(4T)+T(\phi_T^2+\phi_Z^2)/2 .
\]
A standing-wave superposition with zero total spatial momentum makes the reconstructed \(c\) periodic. On a parametrized slice \((T(z),Z(z))\) define \(D=Z'^2-T'^2>0\). The change of the two embedding coordinates at fixed marked site under proper lapse \(N(z)\) is \(Ne^{-c}(Z',T')/\sqrt D\). Vary this vector field first with \(N\) then with \(M\), and subtract in the opposite order. Derivatives of the conformal factor multiplying \(NM\) cancel; derivatives of the lapse give the tangential displacement
\[
 \frac{e^{-2c}}{D}(MN'-NM')(T',Z')
\]
with this order convention. Thus \(q^{zz}=e^{-2c}/D\) contains the actual wave stress. Computing the two variations separately for the inhomogeneous Bessel wave gave maximum error \(1.75\times10^{-9}\) against this formula on a tilted slice. Omitting the wave from \(c\) gave error 0.277 with the same lapses. [Direct proper-normal calculation](scripts/tensor_gowdy_local_slices.py)

This last check uses classical reconstructed lengths. Unitary quantum propagation on prescribed area graphs leaves open the existence of a quantum operator for the locally fluctuating proper length, the smearing and ordering of its product with the normal generators, and the microscopic selection of the corresponding clock links. The existing vacuum calculation already gives ultraviolet-divergent pointwise fluctuations of \(c\). Extending the classical bracket to a quantum proper-lapse identity requires resolving that problem. [Longitudinal metric fluctuation on the initial Fock vacuum](GRAVITY_FROM_CLOCK_CONSTRAINTS.md#17-the-closed-spatial-slice-in-the-quantized-polarized-sector)
