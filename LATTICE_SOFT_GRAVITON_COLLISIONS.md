# An elastic collision tests a soft graviton on a lattice

A low-momentum scattering experiment can distinguish an exactly conserved gravitational source from a lattice stress that only approaches one in the continuum. The four hard particles in the example below have exactly equal energies and exchange no reciprocal lattice momentum. At any finite spacing the failure survives every regular first-order correction to the proposed charge operator. A sequence of local matter models suppresses the same defect to arbitrarily high order while keeping the free group speed bounded.

## What the spin-two Ward identity would require

Use units in which the proposed soft graviton speed is one. Suppose a nondegenerate massive scalar branch has dispersion \(E(p)\), subluminal group velocity near rest, a nonzero hard interaction, and a massless spin-two probe with a symmetric smooth vertex. Assume external-leg factorization, decoupling of pure-gauge polarizations, and a regular soft remainder in these generic kinematics. These are dynamical requirements of the proposed graviton. For a leg of velocity \(v=\nabla E\), its leading external propagator supplies \(1/(q_0-v\cdot\mathbf q)\). A factor of the one-particle residue is absorbed in the tensor vertex \(V^{\mu\nu}(p)\). [Hertzberg and Sandora, *Special Relativity from Soft Gravitons*](https://arxiv.org/abs/1704.05071)

For clarity the leading Ward test can be reconstructed from the angular dependence of this pole. Put \(u=(1,v)\) and use Lorentz signature \((-+++)\) for the proposed cone. For each generic hard process the sum of \(q_\mu V^{\mu\nu}/(q\cdot u)\) over signed external legs must be proportional to \(q^\nu\); pure gauges allow contraction with any vector transverse to \(q\). Multiply by the denominators and take the exterior product with \(q\). The resulting polynomial identity on real null directions extends to complex null directions (equivalently, clear denominators in rational coordinates on the sphere). On \(q\cdot u=0\), generic distinct velocities isolate this leg's pole, so \(Vq\) is parallel to \(q\) for all such null vectors. In a Lorentz basis adapted to the timelike vector \(u\), they are \((0,z)\) with \(z\cdot z=0\). The null vectors \(e_i\pm i e_j\) force the temporal-spatial part of \(V\) to vanish and its spatial block to be scalar: each of these null lines must be an eigenline of the same symmetric spatial matrix. This is just a basis change on the probe tensor; it assumes no Lorentz invariance of the hard dispersion. Thus \(V=F(p)uu+s(p)\eta\). The trace term drops out of the transverse gauge test. The remaining sum is independent of the soft direction, so it can be parallel to every null \(q\) only if it vanishes. In particular the four functions
\[
 F(p),\qquad F(p)\partial_i E(p)
\]
are additive collision invariants. A smooth limiting argument covers coincident velocities when nonzero hard scattering is available nearby. A nonzero exactly coupled branch has nonzero \(F\) near the test momenta. Extra soft poles in the hard process or an externally held source must be analyzed separately.

There is also a local converse constraint on the dispersion. Work on a small connected patch with nonsingular Hessian of \(E\) near a massive minimum and nonzero elastic amplitudes on the local collision surfaces. For any smooth scalar collision invariant \(J\), vary an incoming pair \((p,r)\) to an outgoing pair \((p+\delta,r-\delta)\). The energy tangent space is orthogonal to \(v(p)-v(r)\). The implicit function theorem realizes all these tangents for distinct velocities, so \(\nabla J(p)-\nabla J(r)\) is parallel to \(v(p)-v(r)\). In velocity coordinates this says that a map sends every difference to a parallel difference. On an open ball, noncollinear triangles force the ratio to be a common scalar, including collinear points by use of a third point. Integration gives \(J=b+c E+d\cdot p\). This is a local smooth argument; a related global theorem for pair collisions on a torus is due to [Spohn](https://arxiv.org/abs/math-ph/0605069).

Apply it once to \(F\) and three times to \(Fv\). Inversion and cubic covariance remove the odd part of the scalar and restrict the linear vector coefficient to a multiple of the identity. On this patch,
\[
 F=\alpha E+\beta,\qquad F\nabla E=\kappa p,\qquad
 \alpha E^2+2\beta E=\kappa|p|^2+C.
\]
A calibrated energy charge \(F=E\) yields precisely the massive relativistic squared dispersion with a limiting speed fixed by \(\kappa\). Elastic scattering by itself allows a constant number charge in \(F\); a process with changing particle number or an independent time-translation measurement can test it. For interacting species the same tangent argument for mixed pairs equates the coefficients multiplying \(E\) and \(p\), since their velocities vary independently on open sets. If the soft graviton participates in the same charge law with dispersion \(E_g=|p|\), its relation \((\alpha E_g+\beta_g)\nabla E_g=\kappa p\) fixes \(\beta_g=0\) and \(\kappa=\alpha\). This last inference requires the graviton's participation; the massive-matter test alone supplies no such particle.

A finite-dimensional Hermitian Bloch matrix \(H(p)\) that is bounded, periodic and real analytic on the real momentum torus cannot have even a locally exact eigenbranch of the displayed form for \(\kappa\ne0\). On a coordinate line the analytic function
\[
 \det\big(\alpha H(x)^2+2\beta H(x)-(\kappa x^2+C)I\big)
\]
would vanish on an interval, hence on the full real line. At large real \(|x|\) the matrix is invertible by boundedness of \(H\). This also handles crossings with other bands outside the low-energy patch. The same determinant argument applies directly to a bounded analytic squared-frequency matrix in the calibrated \(F=E\) case. It concerns exact finite-cutoff bands, including perturbation theory about such bands; interacting quasiparticle poles need not globally be eigenvalues of a finite analytic Bloch matrix.

## A four-state witness requiring only ordinary momentum conservation

Take the nearest-neighbor scalar on a cubic spatial lattice, continuous time, spacing \(a\), with
\[
 E^2=m^2+4a^{-2}\sum_i\sin^2(ap_i/2),\qquad
 E\,v_i=a^{-1}\sin(ap_i).
\]
Perturb with the onsite normal-ordered interaction \(\lambda a^3\sum_x:\!\phi_x^4\!:/4!\). In a periodic box choose any allowed \(k>0\) with \(2ak<\pi/2\). The incoming and outgoing pairs, in units of \(k\), are
\[
 (2,1,0),(0,1,2)\quad\longrightarrow\quad(1,2,0),(1,0,2).
\]
Every energy is the same by cubic symmetry. Ordinary total momentum is exactly \(k(2,2,2)\). The hard tree matrix element on normalized box states, with the factor \(\lambda\) removed, is \(1/(4V E^2)\), nonzero at arbitrarily low momentum. Since all four legs lie on *one cubic orbit*, any scalar soft charge \(F\) is also the same on all four. The incoming minus outgoing spatial Ward charge equals
\[
 \frac{F}{E}\,\frac{2\sin(ak)-\sin(2ak)}{a}\,(-1,1,0).
\]
The numerator is \(2\sin(ak)[1-\cos(ak)]>0\). No energy-dependent scalar vertex normalization can repair this quartet. More generally, for separable \(E=f(\sum_i S(p_i))\), replace the three distinct Cartesian components in the construction by \(s+h,s,s-h\). Equal total Cartesian momentum persists. Vanishing defect forces \(S'(s+h)+S'(s-h)=2 S'(s)\) locally wherever \(F f'\ne0\). Smoothness and all sufficiently small \(s,h\) force \(S'\) to be affine there.

One can also ask whether a nonlinear correction to the matter momentum charge repairs the problem. Write \(H=H_0+\lambda H_1\), \(P=P_0+\lambda P_1\), where \(P_0\) assigns the additive charge \(E v_x\) on free multiparticle states. Between this exactly degenerate incoming and outgoing pair, \([H_0,P_1]_{fi}=0\) for any regular matrix element. But \([H_1,P_0]_{fi}=(P_i-P_f)(H_1)_{fi}\ne0\). Thus a conserved generator with that free limit fails already at first order on the finite torus. Additional degrees of freedom carrying charge, or a singular change of the free generator at the degeneracy, changes the hypothesis. The collision test does not use Umklapp or assume scattering near the zone edge.

## A controlled route to the matter Ward identity in the continuum

For range \(R\) define the odd trigonometric polynomial
\[
 f_R(x)=\sum_{j=1}^R\frac{2(-1)^{j+1}}{j}
 \frac{\binom{2R}{R-j}}{\binom{2R}{R}}\sin(jx),\qquad
 f'_R(x)=1-\frac{4^R}{\binom{2R}{R}}\sin^{2R}(x/2).
\]
The derivative identity follows by expanding the power of sine. Put \(s_R(x)=2\int_0^x f_R(y)dy\) and choose the actual local free Hamiltonian with squared frequency \(E_R^2=m^2+a^{-2}\sum_i s_R(ap_i)\). The function \(f_R\) is nonnegative on \([0,\pi]\), since it vanishes at both ends and its derivative decreases there. Also \((s_R-f_R^2)'=2f_R(1-f_R')\ge0\) on that interval. Evenness now gives \(s_R\ge f_R^2\) throughout the Brillouin zone. The oscillator is positive and its free group speed obeys \(|\nabla E_R|\le1\) uniformly in the range and spacing.

The associated spatial charge is \(d_i=f_R(ap_i)/a\). These soft vertices can be realized at zero transfer by local quadratic operators. Use the energy density, the symmetrized product \(-\pi\mathscr D_i\phi\), and products \((\mathscr D_i\phi)(\mathscr D_j\phi)\), where the real skew difference \(\mathscr D_i\) has Fourier symbol \(i d_i\). On normalized one-particle states their forward matrix elements are \(E_R,d_i,d_i d_j/E_R\), respectively. The symmetric tensor therefore has the required rank-one form on each leg. An onsite quartic hard vertex still exposes the residual failure of additivity.

For any ordinary-momentum-conserving quartet with component magnitudes bounded by fixed \(K<\pi/a\), the error in each component of the energy-normalized Ward charge obeys
\[
 |\Delta d_i|\le \frac{4a^{2R}K^{2R+1}}{(2R+1)\binom{2R}{R}} .
\]
Indeed \(x-f_R(x)=(4^R/\binom{2R}{R})\int_0^x\sin^{2R}(y/2)dy\), and \(|\sin(y/2)|\le |y|/2\). For the resonant quartet the positive defect is \([2f_R(ak)-f_R(2ak)]/a\); its leading coefficient in \(a^{2R}k^{2R+1}\) is \((2^{2R+1}-2)/[(2R+1)\binom{2R}{R}]\). Thus every finite range fails exactly, and one may take \(R\to\infty\) with \(aR\to0\) to suppress the matter defect faster than any fixed power of \(a\) at bounded physical momenta. The stated speed bound is for the free branch. Neither it nor this tree-level matter Ward estimate constructs the gravitational pole or its self-interaction.

The direct finite-torus test forms the quartic matrix from local field annihilation amplitudes and checks its commutator on the two degenerate states. At \(ak=\pi/10,a=0.55\), the spatial charge defect in the \(x\) component was 0.0549977 at range one and 0.000000303280 at range six. [Exact stencil identities and finite-volume matrix elements](scripts/tensor_soft_collision_ward.py)
