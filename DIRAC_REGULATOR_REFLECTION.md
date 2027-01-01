# The skew-frame reflection obstruction and the scope of a Wilson test

The naive sine Dirac operator on a constant skew frame has an exact reflection symmetry of its scalar mass response, even for large, spatially varying mass profiles. A Wilson term breaks the symmetry. Removing the extra cones still leaves the coupling of the surviving spinor to general coframe derivatives to be established. [Finite reflection, Wilson bulk and curvature-response checks](scripts/tensor_dirac_reflection_regulator.py)

## A unitary reflection for the entire mass partition

Take even periodic lattice extents and centered differences \(D_i=(T_i-T_i^\dagger)/(2ia)\). On the mass-only branch the one-particle Dirac energy is
\[
 H[u]=\sum_i (\alpha\cdot E_0^i)D_i+\beta m e^{u(x)}
\]
in a fixed homogeneous frame with invertible columns \(E_0^i\). For each axis let \(R_j\) reflect its lattice coordinate and set \((U_j\psi)(x)=(-1)^{x_j}\psi(R_jx)\). The factor is single-valued on an even torus. Conjugation sends \(T_j\) to \(-T_j^\dagger\), fixes transverse translations and fixes all three \(D_i\). It sends each site multiplication \(f\) to \(f\circ R_j\). Hence
\[
 U_j H[u]U_j^\dagger=H[u\circ R_j]
\]
at all amplitudes with \(E_0\) held fixed. The same statement holds on the infinite lattice. It can fail for boundary conditions that do not admit this transformation.

Unitary equivalence identifies the entire spectrum, the filled energy, and the grand-canonical Fock partition \(\det(1+e^{-\beta_{\rm th}H})\) at any temperature. It extends to independent flavor assignments, to the real oscillator realization by realifying the unitary, and to a common reflection of a time-dependent mass history because \(U_j\) is time independent. An expansion of a scalar spectral quantity at a constant profile is invariant under flipping each momentum component of *all* its external legs together. In particular the two-point kernel has no \(k_i k_j\) term for \(i\ne j\). This excludes the mixed-gradient part of a nonzero universal \((E_0^TE_0)^{ij}\partial_i u\,\partial_j u\) response whenever that inverse metric has a nonzero off-diagonal entry in the lattice coordinates.

The low-energy reason is also explicit. At a cone of sign matrix \(S=\operatorname{diag}(\pm1,\pm1,\pm1)\), a long probe with coordinate momentum \(k\) sees \(S E_0^TE_0 S\). All eight tensors coincide only if \(E_0^TE_0\) is diagonal. Separate coordinate reflections of the mass profile are not generally isometries of the original skew metric.

## Wilson lifting and an odd-mass bulk term

In lattice units let \(W(p)=r\sum_i(1-\cos p_i)\), \(r>0\), multiply \(\beta\). Under \(U_j\), its \(j\)-term changes from \(r(1-\cos p_j)\) to \(r(1+\cos p_j)\). The unwanted symmetry is broken. In the small-mass limit the origin is the only light cone and its inverse metric is \(E_0^TE_0\). On a \(4^3\) periodic skew-frame test at nonuniform mass, the reflected naive one-particle matrices are exact conjugates. Adding the Wilson term produces a maximum ordered-level difference of \(0.08790\) in lattice units for the same two mass profiles.

A single-sign Wilson register also changes the earlier [matched homogeneous flavor energies](DIRAC_POSITIVE_FLAVOR_CONTRAST.md). The derivative of its dimensionless homogeneous filled energy at \(\mu=ma=0\) is
\[
 B'(0)=-2\int_{\rm BZ}\frac{W(p)}{\sqrt{|E_0\sin p|^2+W(p)^2}}\frac{d^3p}{(2\pi)^3}<0 .
\]
At \(E_0=I,r=1\) the numerical value is \(-1.7670293\). The earlier dyadic flavor polynomial \(P(y)=(y-1)(y-2)(y-4)^2\) obeys \(P(\sqrt2)\ne0\); therefore the homogeneous *physical* energy contrast now has a nonzero term of order \(m/a^3\). Unmatched cubic mass terms can also survive. The scalar mass-response experiment, whose two linear vertices each carry a factor of \(m\), does not diagnose this homogeneous offset.

Averaging otherwise identical regulators at mass parameters \(\pm m\) enforces evenness. In the minimal kinetic model this can equivalently be implemented using opposite Wilson signs and positive physical mass, since a constant spinor unitary can commute with all three \(\alpha_i\) while reversing \(\beta\). A tensor sum with both copies doubles the even average. An alternative is to match the additional odd flavor moments or prescribe the required common counterterms. The amount of cancellation must be checked for the chosen observable and microscopic couplings.

## One-cone Wilson lifting with exact mass evenness

The existing four-component spinor admits a Wilson term in a mass direction orthogonal to the physical mass. Set \(\Gamma_*=\alpha_x\alpha_y\alpha_z\beta\), which is Hermitian, squares to one, and anticommutes with \(\alpha_i,\beta\). Use the Hamiltonian \(H(m)=L+\beta m f\) with \(L=D_{\rm kin}+\Gamma_* W/a\) and \(f\) a real frame/lapse-dependent multiplication. If \(\{\beta,L\}=0\), then
\[
 H(-m)=-\beta H(m)\beta .
\]
This does not require \([f,L]=0\). In particular the filled negative energy of a traceless \(H\) is exactly even in the physical mass on every static finite lattice. The condition holds for the minimal spatial hopping, and also for spin parallel transports built from the spatial rotation generators which commute with \(\beta\), provided the resulting \(L\) is Hermitian and anticommutes with \(\beta\). The finite skew inhomogeneous test gives a maximum paired-level discrepancy of \(3.2\times 10^{-14}\).

At a constant frame and unit lapse the dimensionless squared energy is \(|E_0\sin p|^2+W(p)^2+\mu^2\). The seven unwanted corners are gapped. In a neighborhood of the origin the squared Wilson term starts at fourth order in momentum, so the single cone has the usual \(\mu^4\ln\mu\) homogeneous energy coefficient. The remaining nodes give analytic functions of \(\mu^2\). For example, a smooth local change of radial variable from \(|E_0\sin p|\) to \(\sqrt{|E_0\sin p|^2+W^2}\) has a Jacobian correction of relative order \(|p|^2\), so the argument used for the matched flavor moments applies here too. The original positive flavor counts now cancel the homogeneous continuum energy without adding mass-sign copies. At unit physical mass the dyadic contrast on the unit frame is \(0.00137450,0.00015707,0.00001441\) for \(am=0.04,0.01,0.0025\).

The same diagonal axial shear vertex also survives this replacement. Keep the Wilson stencil fixed and use \(v(p_z)=(\sin p_z,W)\), \(b=\sin^2p_x+\sin^2p_y\), \(c=\sin^2p_y-\sin^2p_x\), and \(e^2=b+|v|^2+\mu^2\). For external transfer along \(z\), replace \(Z_-Z_+\) by \(v_-\cdot v_+\) in the exact [filled-band bubble](DIRAC_SEA_STATIC_SHEAR.md). With \(r=1\), \(|v'|^2=1\), \(A=v\cdot v''\), and \(B=(v\cdot v')^2\), its frequency-integrated gradient coefficient is
\[
 J=\frac{b(A+3)}{8e^3}
 -\frac{3[bB+c^2(A+1)]}{8e^5}
 +\frac{5c^2B}{8e^7}.
\]
At the single light point the leading nodal integrand has the same logarithm as a single minimal four-spinor cone. Corrections from \(W=O(|p|^2)\) have at least two extra powers in the squared energy and in the gradient kernel. Heavy-corner terms are analytic in \(\mu^2\). The exact full-zone integral gives normalized three-mass shear stiffness \(0.00422071\) at \(am=0.0025\), approaching \(1/(24\pi^2)=0.00422172\). At generic momenta the derivative formula is independently tested against the finite-transfer bubble. This coefficient applies to the chosen axial shear and Wilson prescription.

This is a local free-spinor version of the idea of a relative chiral rotation between a Wilson term and a physical mass. The interacting lattice-QCD construction has its own flavor and symmetry requirements. The orthogonal regulator fixes the static mass-reflection problem; finite-spacing reflection or rotation symmetries and couplings away from the mass-only sector need independent checks. [Frezzotti, Grassi, Sint and Weisz, twisted-mass Wilson fermions](https://arxiv.org/abs/hep-lat/0101001)

## An independent ambiguity beyond the conformal and diagonal shear experiments

There is a finite-range modification that passes every conformal mass-only test on any constant skew background, every homogeneous test, and the entire [diagonal axial shear family](DIRAC_SEA_STATIC_SHEAR.md). Let \(\widehat q=(\det q)^{-1/3}q\), let \(T(q)=\nabla_z^{\rm lat}\widehat q_{xy}\) be a real centered difference with physical derivative units, and add the on-site energy \(\lambda\Gamma_*T(q)\). The Hermitian matrix \(\Gamma_*=\alpha_x\alpha_y\alpha_z\beta\) squares to one and anticommutes with each Dirac matrix in the minimal homogeneous operator. The function \(T\) vanishes identically on all those tested profiles. It need not vanish for a spatially varying crossed polarization. This modification explicitly uses lattice tensor components. A model assuming a full geometric symmetry must derive or impose a condition disallowing such couplings.

The quadratic coefficient in \(\lambda\) distinguishes the alternatives. Around a constant frame each \(T\) already has one spatial derivative, so at two derivatives the susceptibility is its zero-transfer value. For a constant test \(t\), the four-component filled energy per momentum becomes exactly \(-2\sqrt{e^2+\lambda^2 t^2}\). The coefficient of \(\lambda^2 t^2\) per physical coordinate volume is therefore the integral of \(-1/e\) with the physical momentum measure. For one light cone with \(\xi=E_0p\), the radial factor has the large-momentum expansion
\[
 -\frac{|\xi|^2}{2\pi^2|\det E_0|\sqrt{|\xi|^2+m^2}}
 =\frac1{2\pi^2|\det E_0|}\left(-|\xi|+\frac{m^2}{2|\xi|}+\cdots\right).
\]
After even mass pairing and the stated signed moment cancellations, the extra coefficient for a finite flavor contrast is
\[
 -\frac{\lambda^2m^2}{8\pi^2|\det E_0|}\left(\sum_i c_i x_i\ln x_i\right) T(q)^2 .
\]
It is the coefficient in the response expansion about the chosen constant frame. The sign is for the fermionic sea with both negative levels filled. Taking otherwise identical flavors at \(\pm\lambda\) cancels possible terms linear in \(\lambda\). Taking all cubic images as flavor copies also yields a cubic-symmetric sum of the squared component derivatives while retaining the vanishing tests. An even Wilson mass does not affect the coefficient of the infrared logarithm: the near-origin Wilson correction is of higher order in nodal momenta, and away from the single light point the integrand is analytic in \(ma\). Here “even” refers to averaging the two signs of the mass parameter.

For the normalized three-mass difference \([F(4m)-5F(2m)+4F(m)]/(12m^2\log 2)\) at the unit frame, the native Wilson integral for the extra \(\lambda^2 T^2\) coefficient gives \(-0.0250412\) at \(am=0.01\) and \(-0.0253029\) at \(am=0.0025\), approaching \(-1/(4\pi^2)=-0.0253303\).

Extrapolation from the selected channels therefore requires the full surviving Dirac operator, including its connection and lapse couplings at first derivative order, and its second-variation contact terms. It also requires control of all heavy valleys and regulator-dependent analytic mass terms. If a generally covariant, torsion-free, minimally coupled response is established for arbitrary smooth backgrounds, the usual invariant classification can then constrain the two-derivative coefficient. The mass-only and diagonal-shear tests leave that hypothesis open.
