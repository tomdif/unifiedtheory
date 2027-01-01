# A boosted pair tests the local shear source

A discrepancy in the rest-frame pair creation amplitude tests minimal Dirac coupling. A generally covariant curvature coupling can reproduce that amplitude at the same constant-strain dispersion. Comparing two center-of-mass velocities at fixed invariant mass gives a stricter test. For the connected four-flavor Hamiltonian its local density drive fails that comparison at finite heavy mass. [Microscopic Hamiltonian and rest-frame amplitudes](ISOLATED_MATTER_SHEAR.md) · [Direct 16-band and covariant spinor checks](scripts/tensor_dirac_boosted_pair.py)

## What curvature can change

Use signature \((-+++)\) and the light cone to choose space and time units. For a torsion-free spinor define \(J^{\mu\nu}=(i/4)\bar\psi(\gamma^\mu\overleftrightarrow D^\nu+\gamma^\nu\overleftrightarrow D^\mu)\psi\). Terms proportional to the metric do not affect a transverse traceless source. With the normalization \(S_{\min}^{(1)}=\tfrac12\int h_{\mu\nu}J^{\mu\nu}\), add
\[
 \Delta S=\lambda\int d^4x\sqrt{-g}\,R_{\mu\nu}J^{\mu\nu}.
\]
On a TT Fourier component, \(R^{(1)}_{\mu\nu}=-s h_{\mu\nu}/2\), \(s=\omega^2-|\mathbf q|^2\). Thus the full TT matrix element is multiplied by \(1-\lambda s\). Covariance ensures the Ward identity, and every constant flat strain has vanishing curvature. The dimension-five \(R\bar\psi\psi\) term has zero linear TT response. A derivative-free contraction of one Weyl tensor with two Dirac sigma matrices also vanishes by tracelessness and the algebraic Bianchi identity. The displayed dimension-six interaction therefore supplies an early parity-even TT correction. An independent curvature coupling of this form already appears in gravitational spinor effective field theory. Alharazin et al. explicitly obtain correlated independent slopes for the spin and energy form factors in their Eqs. (13)–(14). [Primary paper](https://arxiv.org/abs/2006.05890)

For on-shell fermions and an off-shell external metric, the flat crossed stress vertex is proportional to \(\bar u(k_1)\gamma^{(\mu}(k_1-k_2)^{\nu)}v(k_2)\). It is conserved by the two Dirac equations and \(k_1^2=k_2^2\). In the pair rest frame its TT spin structure at threshold is \(\epsilon_{ij}p_i\sigma_j\) times a scalar. For example, relative momentum along \(x\) and cross polarization select \(p_x\sigma_y\). The Ricci term rescales this component as well as the parallel spin component for plus polarization. Taking \(\lambda=(1-\mathcal R)/(4m^2)\) realizes the measured positive threshold ratio \(\mathcal R\) at tree level. This fits one coefficient within a curvature expansion, with \(2m\) inside its domain of validity. Lorentz symmetry does not determine its size.

A real free graviton has \(s=0\); a single such graviton in Minkowski space cannot supply the invariant mass of a massive pair. In a theory with a dynamical Einstein metric, \(R_{\mu\nu}J^{\mu\nu}=G_{\mu\nu}(J^{\mu\nu}-g^{\mu\nu}J^\alpha{}_\alpha/2)\) in four dimensions. At first order in \(\lambda\), a local metric redefinition can move this coupling into matter contact interactions, including a contact with the physical source of a virtual graviton. The prescribed timelike drive is measurable once the source is specified. A real graviton Compton or two-graviton production experiment tests the full on-shell amplitude with all contacts and exchanges; it does not isolate \(\lambda\) by replacing the drive with a real external leg.

## A comparison at the same timelike invariant

Extend the microscopic strain to \(h(t,z)tX_2\) at each site, retaining its original onsite operator and giving it no separately adjustable momentum-transfer factor. The particle's Bloch momentum is \((p,0,K)\) and the initial negative-energy Bloch momentum is \((p,0,-K)\), so the physical hole momentum is \((-p,0,K)\). At \(p=0\) the exact light energy is \(E=\sqrt{m^2+z^2}\) with \(z=c_zK\), since the \(z\)-axis velocity is scalar in flavor space. At threshold the drive has \(s=(2E)^2-(2z)^2=4m^2\) at every \(K\).

A longitudinal Lorentz boost leaves the \(xx-yy\) polarization unchanged. The transverse relative momentum \(p\) is also unchanged. In a single-metric Lorentz-covariant theory, boosting both external particles at fixed invariant mass can rotate their spin bases, which leaves the spin-summed norm unchanged. Going from site-normalized one-particle states to covariant normalization multiplies the two-leg amplitude by \(2E\) at threshold, compared to \(2m\) in the rest frame. If \(b_x(K)\) denotes the signed coefficient of \(p\sigma_x\) between the two light spin subspaces in canonical spin bases, this fixes
\[
 \frac{E|b_x(K)|}{m|b_x(0)|}=1 .
\]
Any finite threshold form factors depending only on Lorentz invariants obey this comparison, including the Ricci-coupled example. It applies to a regular leading linear threshold amplitude for stable one-particle states. The experiment uses two controlled timelike sources.

For the microscopic Hamiltonian write \(d_x=d,\ d_y=-d\), \(y\) for the heavy mixing, and \(D_\mp=(M\mp m)^2-y^2\). For small \(K\) the light states remain isolated and explicit perturbation in \(p\) gives, for \(i=x,y\),
\[
 \frac{E b_i(K)}{m b_i(0)}
 =\frac{1-2(M-m)z^2/(mD_-)}
        {1-4y^2z^2/(D_-D_+)},
 \qquad b_i(0)=\frac{2td_i y}{D_+}.
\]
To see this directly, the \(d_i p\alpha_iX_1\) perturbation puts the light state into heavy flavor \(a\) and \(T=tX_2\) connects light flavor to heavy \(b\). Diagonalize \(Y\) in the \(a,b\) plane, with eigenvalues \(\ell=\pm1\). The two heavy denominators after rationalization are \(d_0-2\ell E y\), \(d_0=m^2+y^2-M^2\), with product \(D(E)=d_0^2-4E^2y^2\). Adding the corrections to both external spinors gives the matrix \(t d_i(A-B\beta)\alpha_i\) between unit light spinors, with \(A=2y(2E^2-d_0)/D(E)\), \(B=4MEy/D(E)\). For transverse \(i\), their \(\alpha_i\) and \(\beta\alpha_i\) matrix elements are \((m/E)\sigma_i\) and \(\sigma_i\), respectively. These identities give the displayed ratio. Since \(0<y<M-m\), \(D_+>4mM\) and \((M-m)/m>2y^2/D_+\). The derivative of the signed ratio in \(z^2\) at zero is strictly negative.

The failure reaches an exact zero at \(z_0^2=mD_-/[2(M-m)]\). The lowest heavy excitation on this axis has energy \(\sqrt{M^2+z^2}-y\), and it reaches the light energy \(E\) only at \(z_{\rm cross}^2=D_-D_+/(4y^2)>z_0^2\). Thus the leading spin-summed pair response can vanish for an isolated light pair at one center-of-mass velocity while remaining nonzero at rest at the same invariant mass. Any regular scalar filter of the same onsite observable only multiplies this zero by its transfer function. Restoring a nonzero response there requires an additional operator or a singular response of the measuring apparatus.

At \(m=1,M=8,y=2.4,c=0.8,d=0.3,t=1,p=10^{-4}\), direct diagonalization gives normalized amplitude ratios \(0.99999999,0.98019795,0.92068647,0.68104881\) at \(z=0,0.25,0.5,1\) on both transverse momentum axes. A control calculation for the Ricci-dressed Dirac field keeps the normalized amplitude the same across the tested boosts for both plus and cross polarizations. The microscopic failure concerns this finite-\(M\), spatially local strain source identified as a metric tensor component. Different microscopic couplings to spatially varying strains, a preferred physical frame, or extra source fields change the experiment. The calculation leaves the underlying gravitational dynamics open. [Reproduce the comparison](scripts/tensor_dirac_boosted_pair.py)
