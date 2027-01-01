# Testing one Einstein coefficient against three vacuum measurements

A free, filled, four-component Dirac lattice with externally controlled geometry gives an independently calculable area, static curvature response and temporal shear response. A particular **difference** of vacuum responses has the Einstein relative normalization in the tested sectors about orthogonal frames. A skew frame gives an exact counterexample to interpreting the original eight-cone model as a theory of one dynamical metric. A change of short-distance hopping removes that counterexample in the tests below.

## Three independently measured coefficients

For an entropy or energy response \(F\) at physical mass \(m>0\), use
\[
 {\cal C}_m[F]=\frac{F(4m)-5F(2m)+4F(m)}{12m^2\log 2}.
\]
All vacua have the same lattice spacing, time convention, hopping and prescribed frame. A term independent of mass or proportional to \(m^2\) cancels. A term \(b\,m^2\log(am)\) contributes \(b\). For gradient measurements the homogeneous energy Hessian is removed first. For the entropy measurement take the half-space thermodynamic limit and divide by the coordinate area. For the response take the low-momentum or low-frequency Taylor coefficient at fixed massive gap before sending \(a\) to zero.

| What changes | Microscopic readout in the eight-cone model | Independent continuum result |
|---|---|---|
| A planar cut, on any constant nonsingular frame | Entanglement spectra of the restricted filled-band projectors | \({\cal C}_m[S]=2\mathcal A/(3\pi)\) for the proper face area in the chosen coordinate patch |
| Static lapse \(e^n\) and spatial conformal factor \(e^u\) around flat space | Negative eigenvalue sum and two-source Hessian | Its gradient terms equal those of \(-\int N\sqrt q R^{(3)}/(6\pi^2)\) to quadratic order |
| Volume-preserving shear \(q=\operatorname{diag}(e^{2h},e^{-2h},1)\) | Static filled-band energy for \(h(z)\) and Euclidean time evolution for \(h(t)\) | Both coefficients of \((\partial h)^2\) are \(+1/(3\pi^2)\) in the energy or Euclidean action |

The curvature coefficient is \(-1/(4\pi)\) times the independently reconstructed area coefficient. This comparison uses no gravitational field equation in computing the microscopic responses. The matter Hamiltonian, its coupling to the tested frames, the occupancy and the mass comparison are inputs. The universal continuum area logarithm is known for a free Dirac field. The lattice calculation also determines how the eight cones enter and gives a finite combination involving only positive masses. [Area proof and skew-cut reduction](PACKET_DIRAC_CUT_AREA.md) · [Static lapse and scale](WEYL_SEA_COFRAME_RESPONSE.md) · [Spatial shear](DIRAC_SEA_STATIC_SHEAR.md) · [Temporal shear](DIRAC_SEA_TEMPORAL_SHEAR.md) · [Continuum planar area term](https://arxiv.org/abs/1407.2891)

## What the frequency dependence predicts

On the conformal path \(n=u\), the canonical Dirac hopping stays constant and the mass becomes \(m e^u\). At one continuum cone, let \(E=\sqrt{p^2+m^2}\) and \(T=\operatorname{tr}(P_-\beta P_+\beta)=2p^2/E^2\). Dividing the difference of the Euclidean Hessians at spatially uniform frequencies \(\nu\) and zero by \(\nu^2\) gives
\[
 F_m(\nu)=m^2\int\frac{d^3p}{(2\pi)^3}\frac{T}{E(4E^2+\nu^2)} .
\]
The frequency-independent second mass vertex drops out. The large-\(p\) tail gives \(F_m(0)=m^2\log(\Lambda/m)/(4\pi^2)+O(m^2)\) per cone for a fixed regularization. In the three-mass comparison the high-energy constant multiplying \(m^2\) drops out as well. Subtracting \(F_m(0)\) at each mass leaves an absolutely integrable continuum expression. For \(|\nu|<2m\) its first two terms are \(-\nu^2/(80\pi^2)+\nu^4/(1120\pi^2m^2)\). The first term cancels in \({\cal C}_m\). Therefore in the isotropic eight-cone continuum limit the frequency response in this conformal channel is
\[
 {\cal C}_m[F](\nu)=-\frac{2}{\pi^2}
 +\frac{3}{1792\pi^2\log2}\left(\frac{\nu}{m}\right)^4
 +O\big((\nu/m)^6\big).
\]
Here \(F\) denotes the Hessian divided by \(\nu^2\) after its static subtraction. At \(\nu/m=0.2\) the directly integrated correction is \(0.9942\) times the leading correction. A local Einstein term alone has constant \(F\). [Convergent frequency integral](scripts/tensor_skew_conformal_vacuum.py)

## A skew frame distinguishes the cones

On the same conformal path put \(D_0(p)=a^{-1}\alpha\cdot E\sin p\) on a constant skew frame and \(H=D_0+\beta m e^{u(x)}\). The low mode at the origin measures the inverse spatial metric \(G=E^tE\). In a constant metric the conformal action Hessian for a perturbation of spatial direction \(n\) must contain \(n^t G n/|\det E|\). If \(G_{xy}\ne0\), this separates \(n_\pm=(e_x\pm e_y)/\sqrt2\).

For any even periodic lattice, reflection \(x_j\mapsto -x_j\) followed by multiplication by \((-1)^{x_j}\) preserves each centered difference exactly. It only reflects the mass profile. The original lattice therefore has identical *entire spectra* on the two reflected conformal histories, even with \(E\) held fixed. In the low-energy loop the valley with signs \(S=\operatorname{diag}(\pm1,\pm1,\pm1)\) has quadratic form \(S G S\). The eight contributions cancel every off-diagonal gradient. An asymmetric real-space mass profile in the executable test gives spectrum differences below \(7\times10^{-15}\). This is a failure of the full-metric prediction on the original regulator.

To test the mechanism, add a Wilson term \(\beta r\sum_j(1-\cos p_j)/a\) to the **fixed** kinetic stencil, keeping \(m e^u\) as the only modulated mass. For fixed positive \(r\) seven valleys now have gaps of order \(1/a\). In dimensionless momentum the only singular part of the Hessian per \(m^2\) is the logarithm of the central relativistic cone. Changing variables there to \(p'=Ep\) gives, after the mass contrast,
\[
       -\frac{n^t G n}{4\pi^2|\det E|}.
\]
The coefficient follows either from the preceding Euclidean scalar-mass bubble after this linear change of variables, or from expanding its static band projector at external spatial momentum. To control the regulator, split off a small, fixed ball about the origin. Outside the ball the differentiated bubble is smooth in \(am\) with a nonzero gap. Inside, the sine has error \(O(|p|^3)\) and the Wilson mass is \(O(|p|^2)\). For the \(q^2\) coefficient, factoring out the explicit \(m^2\) from the two vertices, substitution of these errors changes the integrand by at most \(C/(|p|+am)^2\) for a fixed invertible frame and \(r>0\). This follows from \(|d|\gtrsim |p|+am\) for the dimensionless four-vector \(d=(E\sin p,am+r\sum(1-\cos p))\), and differentiating the projector up to order two. It gives an integrable majorant in three dimensions. Hence the difference from the continuum central-cone integral has a finite common limit at each of the three masses. Multiplying by the squared mass and applying \({\cal C}_m\) cancels this term.

For \(E=\left(\begin{smallmatrix}1&.54&0\\0&.92&0\\0&0&1.12\end{smallmatrix}\right)\) the two targets are \(-0.03955400\) and \(-0.01300439\). Integrating the full Wilson Brillouin zone at \(am=3.90625\times10^{-5}\) gave \(-0.03961327\) and \(-0.01301003\). The position-space check and the finite-transfer check differentiate the actual Hamiltonian, independently of the asymptotic formula. The Wilson change fixes this particular observable. A Wilson mass in the ordinary mass matrix also produces odd analytic mass terms in other observables. A separate orthogonal Wilson mass can preserve mass-sign symmetry. [Directional checks](scripts/tensor_skew_conformal_vacuum.py) · [Wilson variants and an unconstrained coframe coupling](DIRAC_REGULATOR_REFLECTION.md)

## Can one vacuum generate the action?

One can compare two positive-norm flavor assignments with the same uniform bulk energy and stress in the continuum and different curvature responses. There is also a local Hamiltonian whose actual static ground energy implements such a difference. Fill two copies of a trace-zero gapped Dirac matrix \(D\), which contribute \(-\operatorname{Tr}|D|\). Real harmonic oscillators with stiffness the realification of another local Dirac matrix squared have vacuum energy \(+\operatorname{Tr}|D'|\). If the underlying hopping has range one, its square has range two. Suitable positive masses yield the static curvature contrast without adding energies with negative excitation norms. [Matched positive flavor assignments](DIRAC_POSITIVE_FLAVOR_CONTRAST.md) · [Single Hamiltonian and finite-volume spectra](DIRAC_SQUARED_OSCILLATOR_VACUUM.md)

The same Hamiltonian fails a necessary dynamical test. Each independent sector adds positive Euclidean inertia under a time-dependent perturbation of its instantaneous Hamiltonian. For volume-preserving shear their uncancelled leading inertia is \(0.6071254\,n_f/a^2\) in the stated lattice normalization, while the static spatial stiffness is finite. A common finite wave speed therefore does not follow. Even on prescribed geometry, the tested conformal and axial deformations leave other coframe couplings undetermined. An independent microscopic derivation of GR must fix those couplings, make the metric and the normal clock dynamical, and recover the same absolute Newton coupling and constraint action on matter and geometry. [Exact dynamical test](DIRAC_SQUARED_OSCILLATOR_VACUUM.md) · [What the spin clock can measure](PACKET_LAPSE_IMPROVEMENT.md)

## An obstruction beyond independent oscillator species

Interactions in a positive-norm microscopic system do not by themselves resolve the volume sign. Assume a normalized nondegenerate ground state and a smooth Hamiltonian \(H(x)\) depending on real, instantaneous control coordinates. Write \(V_i=\partial_iH\), \(\omega_n=E_n-E_0>0\). The symmetric, time-even second derivative of the Euclidean vacuum functional, with static contacts included on both sides, obeys
\[
 \Gamma_{(ij)}(i\nu)-\Gamma_{(ij)}(0)=
 2\nu^2\sum_{n>0}
 \frac{\operatorname{Re}[\langle0|V_i|n\rangle\langle n|V_j|0\rangle]}
      {\omega_n(\omega_n^2+\nu^2)} .
\]
This follows by inserting the *interacting* Hamiltonian eigenstates into the connected two-point function on positive and negative Euclidean times. The response at \(\nu=0\) cancels the instantaneous second derivative of \(H\). Every real test vector contracts the right side to a sum of nonnegative squared moduli. The result survives cutoff removal on every test vector for which the response has a finite limit without frequency-dependent subtractions.

Adding stable microscopic coordinates and letting them relax also preserves the sign in a real, time-even quadratic response. If the subblock on the relaxed coordinates is positive definite at zero frequency, it stays so. The Schur complement at fixed external coordinates is the minimum of the full quadratic form over the relaxed coordinates. Ordering the full forms at \(i\nu\) and zero orders their respective minima. A prescribed real coordinate change similarly preserves positivity by congruence.

For positive Newton coupling the Euclidean Einstein kinetic form on six independent symmetric spatial strains at fixed positive lapse and zero shift has signature \((5,1)\). At flat space it is proportional to \(\operatorname{tr}(\dot h^2)-(\operatorname{tr}\dot h)^2\), negative along a pure volume variation and positive along traceless variations. Consequently **no single passive vacuum with six such freely variable, instantaneous controls can supply this full off-shell kinetic form** through its symmetric response alone. This also explains how the flavor contrast can pass a test that the single statically matched vacuum fails. A constrained clock, a reduction to physical polarizations, extra terms involving control velocities, or a separate bare metric kinetic term changes the hypotheses. The sign of an off-shell conformal variation is not a negative norm of a physical graviton. [Dynamical curvature and clock constraints tested in this model](GRAVITY_FROM_CLOCK_CONSTRAINTS.md)

## Moving a physical shear

A range-\(R\) velocity coupling to the same filled Dirac cone leaves an absolute inertia density of at least \(c/[a^2(R+2)^2]\) for homogeneous shear. An explicit finite hopping construction realizes this scaling. A fixed nonzero transverse traceless Fourier mode on a longitudinal torus also retains a divergent response as the proper range shrinks. Both bounds allow arbitrarily large hopping coefficients. [Range proof and nonzero-wave calculation](DIRAC_SHEAR_CONNECTION_RANGE.md)

Onsite orbital couplings lead to a different result. A connected four-flavor model has a true charge-symmetric light shear and finite homogeneous fermion inertia at each fixed heavy scale. Its common shear weakens as the other bands move up, and retaining the shear incurs a growing absolute inertia. A general spectral estimate explains the inverse-gap suppression for bounded onsite sources. [Isolated light matter and the energy cost](ISOLATED_MATTER_SHEAR.md)

More generally, in a fixed finite-orbital filled vacuum with a Dirac light cone, moving the auxiliary rest energies to scale \(M\) while retaining common traceless shear costs at least order \(M^2\) in absolute inertia under the stated bounded-speed, bounded-clock and rest-spectrum assumptions. [General spectral proof](VACUUM_MATTER_SHEAR_INERTIA.md)

At fixed heavy mass the connected light pair passes the charge test, but its filled sea lowers the static energy of a transverse shear gradient. A separate positive mass-rotation sector can compensate this gradient coefficient; finite wave number reveals an additional positive temporal logarithm. [General sign proof and compensation test](VACUUM_SPATIAL_SHEAR_SIGN.md)

The light band also has an independent finite-frequency test. Its particle–hole creation amplitude is strictly smaller than that of a minimally coupled Dirac particle calibrated to the same spatial dispersion at every finite heavy mass in the connected example. A singlet on each spatial bond supplies enough stiffness to stabilize static profiles, with freely chosen couplings and an unresolved high-frequency speed in the regulator limit. [Pair matrix element](ISOLATED_MATTER_SHEAR.md#a-pair-production-matrix-element-tests-minimal-metric-coupling) · [Bond stability and speed](DIRAC_SINGLET_BOND_STABILITY.md)

The rest-frame pair coefficient can also be produced by a covariant curvature interaction. At fixed invariant mass the finite-band onsite source loses its leading response at a finite boost. An independent real soft probe tests the residue on an external matter leg. [Boosted pair test](DIRAC_BOOSTED_PAIR_TEST.md) · [External-leg residue](DIRAC_SOFT_EXTERNAL_LEG.md)
