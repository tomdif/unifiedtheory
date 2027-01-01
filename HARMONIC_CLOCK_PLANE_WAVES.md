# An optical memory derived from a positive microscopic wave clock

A local oscillator array has two massless transverse quadrupole modes on a finite aperture. They change the hopping of an independent massive probe. A pencil of these probes acquires a measurable outgoing area velocity, even for a smooth pulse for which both the clock and the measured shear return to their initial values. The coefficient relating the velocity to the measured shear follows from matter propagation. It is independent of the strength of the clock-to-probe coupling. The continuum metric read by a single traveling family is an exact vacuum plane wave. Two oppositely moving families give a direct failure of the same microscopic theory.

## Source and probe Hamiltonians

Use a finite open square array in the transverse \(x,y\) directions and a chain in \(z\). At each site put a real canonical oscillator \(Q,\Pi\). The positive free Hamiltonian is a sum of \(\Pi^2/(2w)\), \(w|D_zQ|^2/2\), and positive constant multiples of \(|\Delta_\perp Q|^2\) and \(\sum_{|\nu|=3}|D^\nu_\perp Q|^2\). Include a transverse row only where its whole stencil fits. Here \(w(x,y)>0\) is the same local weight for the kinetic and longitudinal terms. All fields, differences, and domains in this statement are microscopic definitions. Use fixed longitudinal ends, sufficiently far from the experiment, to obtain a normalizable Gaussian vacuum and to avoid reflected pulses during readout.

On each screen the exact common kernel of the third differences consists of polynomials in \(x,y\) of total degree at most two. To see this, expand the table of site values in the product Newton finite-difference basis. A forward difference lowers the degree in the corresponding coordinate by one in that basis. The pure and mixed third differences kill every coefficient of total degree three or higher. The remaining Laplacian kills the isotropic quadratic, leaving
\[
                    1,\quad x,\quad y,\quad x^2-y^2,\quad 2xy .
\]
At least four sites in each direction suffice. Thus a trace component has a positive microscopic restoring force. A spatially constant shift of \(Q\) by any one of these five profiles is a symmetry of the bulk springs. This selection of transverse springs and free edge rows is an input. These polynomials would not be the kernel on a transverse periodic lattice. In a fixed finite aperture the other screen modes have a strictly positive gap. An aperture-independent gap has not been proved.

For equal radiative normalization there is an explicit positive choice of \(w\). In one coordinate use the distribution of the sum of \(M\) independent steps with weights \((1,4,1)/6\) on \((-a_\perp,0,a_\perp)\). Put \(w=w_xw_y\) on the \((2M+1)^2\) sites. The step has zero fourth cumulant, as does its sum. Thus \(\langle x^4\rangle=3\langle x^2\rangle^2\), and the quadrupoles have equal squared norm \(J=4\langle x^2\rangle^2\) and zero overlap. A uniform square aperture generally gives different norms. For a classical mode \(Q=b_+(t,z)(x^2-y^2)+2b_\times(t,z)xy\), both amplitudes have longitudinal quadratic action \(J\int[(\partial_t b)^2-(\partial_z b)^2]\,dt\,dz/2\) per oscillator copy in the longitudinal continuum normalization. Both are ordinary excitations of the Gaussian vacuum.

Use \(N\) independent copies for a controllable coherent source, with mean \(\bar Q\). The free time derivative \(\dot{\bar Q}\) in the following port is the local mean of \(\Pi/w\). The two oriented readings are
\[
 H_R={g\over 2}(\partial_z^2\bar Q-\partial_z\dot{\bar Q}),\qquad
 H_L={g\over 2}(\partial_z^2\bar Q+\partial_z\dot{\bar Q}).
\]
Use local spatial differences at finite regulator. The gain \(g\) is specified. The second spatial derivative makes a finite wavelength-independent conversion between the free oscillator amplitude and the linear metric strain measured below. A height port with no derivative would give strain proportional to \(b/k^2\), and therefore a different quantum normalization in the infrared.

The massive readout uses number-conserving four-component orbitals. Let \(\alpha_i,\beta_D\) obey the usual Hermitian Dirac Clifford relations and \(P_\pm=(1\pm\alpha_z)/2\). Set \(a_R,a_L\) to bounded smooth real readouts of \(H_R/2,H_L/2\) equal to the identity on the signal range, with magnitudes at most \(1-\delta\) for some \(\delta>0\). Put
\[
 W=I+a_R P_-+a_L P_+,\qquad
 h=\mu I+W^{-1/2}\left[\alpha\cdot p+\beta_D m+
        \tfrac12\{a_R,p_z\}P_--\tfrac12\{a_L,p_z\}P_+\right]W^{-1/2}.
\]
The \(p_i\) are Hermitian lattice difference momenta. Constant values of the field do not change the known rest-mass parameter in the generalized eigenvalue measurement. All operations in \(h\) are finite range: \(W^{-1/2}\) is block diagonal in the two chiralities, with a function of one local readout in each block. The source momentum and coordinate need not commute. The bounds give a uniform finite one-particle norm for the part after \(\mu I\) at fixed spatial regulator. Choose \(\mu\) larger than this bound. One may take canonical number-conserving fermions, or distinguishable probes in the one-particle readout. The empty-probe sector has precisely the Gaussian source Hamiltonian, and the full operator can be taken bounded below (for fermions with operator-valued coefficients, use the positive one-particle matrix factor in the quadratic form). The uniform reference energy has no effect on frequencies measured within the one-particle sector. This is a prepared probe medium with a physical lab time, not a relativistic Dirac sea. The reported cone uses the low-momentum sector of the difference operator.

For a finite regulator and finite observation time, prepare the source copies in identical displaced Gaussian states. Take \(N\) large first. Variances of each free mean coordinate, momentum and finite difference are \(O(1/N)\). Bounded Lipschitz scalar readouts differ from their classical values in norm on those states by \(O(N^{-1/2})\). Telescoping finite products of such factors from right to left and applying Duhamel to the product of the freely evolving coherent source and the classical one-particle evolution bounds its difference from the actual joint evolution by \(C_{a,T}N^{-1/2}\). This argument concerns propagation of finitely many test probes, not the gravitational response to finite matter density. The empty-probe vacuum is exact at every regulator. For the wave and ray conclusions take a smooth packet before end reflections, resolve it in the continuum limit in \(z\) and on the screen, and use probe wavelengths much shorter than its variation scale and longer than the probe lattice spacing. The width of the unclipped readout and the aperture must include the probed neighborhood. A nonconstant quadratic cannot be bounded on an infinite screen.

## A measured metric and an outgoing velocity

Measure energy relative to \(\mu\). For local commuting background values, the off-diagonal Dirac blocks square in product to \((p_x^2+p_y^2+m^2)I\). The massive dispersion, including both orientations, is therefore
\[
 [(E-p_z)+a_L(E+p_z)]\,[(E+p_z)+a_R(E-p_z)]=p_x^2+p_y^2+m^2 .
\]
It determines the conformal scale as well as the cone because the test mass and lab units are fixed. A single right-moving source mode has \(a_L=0,\ H=2a_R=g\,\partial_z^2 Q\) in the unclipped continuum. In coordinates \(u=(t-z)/\sqrt2,\ v=(t+z)/\sqrt2\), the Hamilton–Jacobi equation is that of
\[
 ds^2=-2\,du\,dv+dx^2+dy^2+H(u,x,y)\,du^2 .
\]
This metric was inferred from the hopping; the source was evolved by its positive spring Hamiltonian. The cyclic \(v\) coordinate gives conserved \(p_v\) and \(u\) is affine after a constant calibration. The transverse ray equation is \(X''=\nabla_\perp H/2\). The congruence and the area measurement are unchanged by an affine or constant part in \(H\) apart from a common translation of the rays. The opposite orientation is obtained by interchanging \(u\) and \(v\).

For the quadrupoles write \(H=X^T K(u)X\). The vacuum spring kernel gives \(\operatorname{tr}K=0\). A matrix \(E(u)\) of two independent transverse separations, initially \(E=I,\ E'=0\), obeys \(E''=KE\). Before a caustic, the area radius is \(R=\sqrt{\det E}\), and the unit-determinant shape of the measured separations is \(S=E^TE/R^2\). Conservation of \(E^TE'-(E')^TE\) makes \(B=E'E^{-1}\) symmetric. With \(B_0=B-\operatorname{tr}(B)I/2\), the measured identities
\[
 B'=K-B^2,\qquad {R'\over R}={\operatorname{tr}B\over2},
 \qquad \operatorname{tr}[(S^{-1}S')^2]=4\operatorname{tr}(B_0^2)
\]
give the exact outgoing rate
\[
 R''=-{R\over8}\operatorname{tr}[(S^{-1}S')^2],\qquad
 R'(T)=-{1\over8}\int_0^T R(u)\operatorname{tr}[(S^{-1}S')^2]\,du .
\]
There is no separate radius spring or tunable focusing multiplier. Both radius and shear are read from the same two physical neighboring ray displacements. For comparison, direct curvature of the measured metric gives \(R_{uiuj}=-H_{,ij}/2\), \(R_{uu}=-\Delta_\perp H/2\); all other Ricci entries vanish. Thus every such one-way packet gives an exact vacuum plane wave locally in the stated continuum approximation. The coefficient \(1/8\) is the optical identity in two transverse dimensions once the independently derived tidal trace vanishes. The plane-wave geometry and velocity memory used for comparison are classical results. [Zhang et al., plane-wave memory](https://arxiv.org/abs/1704.05997)

For \(Q=b(u)(x^2-y^2)\), linear strain in \(S=\mathrm{diag}(e^{2\sigma},e^{-2\sigma})\) is \(\sigma=gb/2\) for zero incoming position and velocity perturbations. The cross mode has the same calibration. The microscopic inertia for this strain is \(4NJ/g^2\) in the chosen screen and longitudinal units. Its value depends on the aperture, copy count and gain. This is a match of the two polarization residues at a fixed aperture; it does not determine a common four-dimensional Newton coupling in an infinite-volume quantum theory.

## A compact source that returns both shear readings to zero

Choose \(K=\epsilon b_\theta''(u)\,\mathrm{diag}(1,-1)\) on \([0,1]\) with \(b_\theta=\cos\theta\,b_1+\sin\theta\,b_2\), for two independent smooth compact clock profiles odd about \(1/2\). Both signed impulses and first temporal moments vanish, so they are attainable by a clock of compact support at \(g=2\). Let \(M_+=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\) be the position–velocity transfer on the positive axis. Time reversal of the odd tidal pulse gives \(M_-=\left(\begin{smallmatrix}d&b\\c&a\end{smallmatrix}\right)\) on the other axis. Replacing \(\theta\) by \(\theta+\pi\) interchanges the two transfers. Consequently \(a-d\) changes sign and has a zero. Choose the amplitude sufficiently small that no caustic occurs. At that zero \(E(1)=aI,\ E'(1)=cI\), so \(S(1)=I,\ S'(1)=0\). The nonzero pulse has strictly negative \(c\) by the measured optical identity. In the free outgoing region both eigenvalues evolve as \(a+c(u-1)\) until they reach a caustic. The exit velocity is a measurable memory even after the whole microscopic clock profile has returned to zero.

With the explicit smooth profiles in the executable, \(\epsilon=0.27,\ \theta=2.27375385\), the ray integration gives final radius \(0.983163702\) and outgoing slope \(-0.033627083\). The axis velocities agree within \(2.2\times10^{-14}\). The same code independently accumulates the squared-shear integral along the propagated rays and checks the weak-pulse estimate \(-\epsilon^2\int(b_\theta')^2\). The source springs and massive probe symbol are checked independently of this continuum ray integration. [Executable checks](scripts/tensor_harmonic_clock_memory.py)

## A failed collision and the scope of the construction

In a stationary part of an overlap take \(a_R=a_L=a(x,y)\) with \(\Delta_\perp a=0\). Such local plateaus of the second derivatives of two traveling source pulses are possible. The Lorentzian metric read by the same massive probe is now
\[
 ds^2=-{dt^2\over(1+a)^2}+{dz^2\over(1-a)^2}+dx^2+dy^2,\qquad
 R=-{2(3+5a^2)\over(1-a^2)^2}\,|\nabla_\perp a|^2 .
\]
This follows either from the connection or from the two one-dimensional warp factors. At \(a=x^2-y^2,\ (x,y)=(0.63,0.42)\), independent differentiation of the metric gives \(R=-16.4332942\). Each wave alone has zero Ricci curvature. The counterexample uses the same parity-symmetric hopping that achieved the one-way result.

In fact changing only pointwise gains cannot generally handle the overlap. Suppose the stationary equal-profile metric has the translation-invariant, transverse-isotropic form \(-e^{2U(a)}dt^2+e^{2V(a)}dz^2+e^{2w(a)}(dx^2+dy^2)\), with no additional fields. At a critical point of a harmonic profile the traceless transverse Ricci includes \(-(U'+V')(\partial_i\partial_j a)^{\rm TF}\). Arbitrary harmonic Hessians and freely shifted values of \(a\) force \(U+V\) constant. At regular points its traceless transverse Ricci then reduces to \(-2(U')^2(\partial_i a\,\partial_j a)^{\rm TF}\), since the Ricci tensor of the two-dimensional transverse metric is pure trace. It can vanish for every harmonic \(a\) only if \(U'=V'=0\). Thus a nontrivial completion in this comparison needs additional geometric response or dependence beyond such pointwise functions. The clock has two freely propagating amplitudes and gives the nonlinear single-wave memory. It still has a preferred axis, an engineered probe interaction, and free propagation of the microscopic sources through one another. It supplies no independent derivation of general gravitational scattering or the quantum constraints.

A mechanical plate supplies the missing static area response to second order. A separate Gaussian comparison clock passes a full time-dependent two-polarization collision. [Static stress readout](COLLISION_STRESS_PLATE.md) · [Four-corner collision clock](NULL_RECTANGLE_SWAP_CLOCK.md)
