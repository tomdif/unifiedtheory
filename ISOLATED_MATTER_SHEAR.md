# How isolated can a universally sheared matter sector be?

A strain acting only on orbitals at the same lattice site can give a particle and its antiparticle the same measurable spatial metric. There is a quantitative limit on hiding every compensating band at high energy. The limit holds for any finite-dimensional, affine-momentum Hamiltonian with bounded velocity and bounded onsite strain vertex. It allows coherent mixing, arbitrarily many heavy orbitals, and degeneracies inside the light sector.

## A spectral bound independent of the number of heavy bands

Fix a momentum direction. Use physical momentum \(p\) and dimensionless real strain \(h\). Write \(H=B+pA+hT\) for Hermitian matrices; only the coefficient of the first power of \(h\) is needed. At \((p,h)=(0,0)\), let the isolated light cluster consist of \(n\) eigenvalues with \(|E|\le b\), with every other eigenvalue at \(|E|\ge M>b\). Define \(S(p,h)\) as the sum of squared energies in this cluster, counting multiplicities. Then
\[
 \boxed{\displaystyle
 \frac{|[h p^2]S|}{n}\le
 \frac{27}{2}\frac{(M+b)^2}{(M-b)^3}\,\|T\|\,\|A\|^2 .}
\]
Here brackets extract a Taylor coefficient in physical units. In particular, if all light particles and holes share the squared-energy term \(g(h)p^2\), the left side is \(|g'(0)|\). With fixed light rest energies, bounded microscopic speed and bounded strain energy per unit strain, all other bands cannot be taken infinitely heavy while preserving a nonzero common shear. Opposite responses within the chosen light cluster can cancel in the measured trace.

**Proof.** Let \(r=(M+b)/2\) and \(s=(M-b)/2\). For \(|z|=r\), the resolvent of \(B\) has norm at most \(1/s\). Continue \(h,p\) independently to complex arguments with \(|p|\|A\|<2s/3\) and \(|h|\|T\|<s/3\). The Neumann series keeps the entire circle in the resolvent of \(H\). Its Riesz projection has constant rank \(n\), and
\[
 S=\frac{1}{2\pi i}\oint_{|z|=r}z^2\operatorname{tr}[(z-H)^{-1}]\,dz
\]
is holomorphic. It is the sum of squares of the enclosed eigenvalues including algebraic multiplicity, even for defective complex matrices, so \(|S|\le nr^2\) throughout the polydisc. Cauchy's coefficient estimate on slightly smaller radii and then passage to the limit give \(nr^2(27/4)\|T\|\|A\|^2/s^3\), as claimed. If a norm vanishes the coefficient vanishes directly.

For a smooth finite-range lattice Hamiltonian one may Taylor-expand at a specified cone. An additional strain-independent \(p^2K\) adds at most \(4[(M+b)/(M-b)]^2\|T\|\|K\|\) to the right side, by doing the same two-variable estimate for \([h u]S(B+hT+uK)\) with \(u=p^2\) and an equal split of \(s\). Higher powers of \(p\) do not enter. This covers a conventional quadratic Wilson term of norm \(O(a)\) in physical momentum units. An independently strain-dependent velocity or quadratic hopping changes the hypothesis.

**Sharpness in the heavy energy scale.** Take \(H=p\sigma_x\otimes C+\sigma_z\otimes M(h)\), with \(C=cI+d\sigma_x\) in flavor space and \(M(h)\) a rotation of \(\operatorname{diag}(m,M)\) with off-diagonal derivative \(t\) at zero. The rest masses stay fixed. For the light flavor eigenvector \(l\), its heavy partner \(u\), and both signs of energy, second-order perturbation gives
\[
 g(h)=\langle l|C|l\rangle^2+
       \frac{2m}{M+m}|\langle u|C|l\rangle|^2.
\]
At zero strain \(l'=-t u/(M-m)\). Since the two diagonal entries of \(C\) are equal, the derivative of its off-diagonal entry vanishes there. Thus \(g'(0)=-4cdt/(M-m)\). Choosing opposite \(d\) on two axes produces opposite axial strains. The example attains the inverse-heavy-mass power of the bound; its normalization and its vacuum dynamics are separate questions. If the low cluster contains the *entire* affine model, the stronger identity \(\partial_h\operatorname{tr} H^2=2\operatorname{tr}(HT)\) immediately gives zero \(hp^2\) coefficient.

## A light particle and antiparticle which agree

Here is an explicit way to pass the charge test with a filled sea whose homogeneous temporal response is ultraviolet finite. In three spatial dimensions use the Clifford hopping \(\sum_i\alpha_i p_i C_i\), \(C_i=cI+d|i\rangle\langle i|\) in three-flavor space, and the mass \(\beta\mathsf M\) with \(\mathsf M=MI-(M-m)|w\rangle\langle w|\), \(w=(1,1,1)/\sqrt3\), \(M>m>0\), \(c,d>0\). Call this flat operator \(D\). Set \(\Delta=M-m\), \(0<\epsilon<m\), and take two copies
\[
 H_\tau=D+\tau[\epsilon I+F(h)],\quad \tau=\pm1,\qquad
 F_{jj}(h)=\Delta(1-1/r_j),\qquad
 r=(1+h/\Delta,1-h/\Delta,1).
\]
Identity factors on spin are understood. Work near \(h=0\). The vector \(r\) satisfies \((\mathsf M-F)r=m r\). The lowest particle in the minus copy therefore has exactly fixed rest \(m_\ell=m-\epsilon\). Clifford conjugation and copy exchange pair this excitation with the hole in the plus copy. For example in the representation \(\alpha_i=\tau_x^{\rm spin}\otimes\sigma_i,\ \beta=\tau_z^{\rm spin}\otimes1\), conjugating by \(\tau_x^{\rm spin}\) relates \(H_-(p,h)\) to \(-H_+(-p,h)\). Inversion gives the same energies at opposite momentum. At zero strain the pair from the other copies in the same flavor orbital has rest \(m+\epsilon\). All band labels are continued from zero strain.

The light pair has identical nonzero shear. In the normalization \(E=E_0+\cdots+C h(p_x^2-p_y^2)+\cdots\),
\[
 C=\frac{d[12c(M+m)+d(5M+7m)]}{9(M-m)(M+m)^2}.
\]
For example, the coefficient follows by expanding each positive rest eigenvalue to second order in the off-diagonal Clifford hopping. For the single plus-sign density vertex before flipping the copy sign let \(P=ww^t\), \(T=\mathrm{diag}(1,-1,0)\), \(J=P/(2m)+(I-P)/(m+M)\), and \(x_i=JC_iw\). Its energy-coefficient derivative is \(-2(Tw)^t C_i x_i/(M-m)+x_i^t T x_i\). The minus copy reverses its sign.

In momentum space the onsite source \(F'(0)\) commutes with all the principal hopping matrices. Its commutator with \(D\) is bounded at large momentum. Across the two energy bands this makes its transition matrix element \(O(|p|^{-1})\); dividing its square by the cubed energy gap makes the three-dimensional homogeneous time-response integral ultraviolet convergent. The real spatial-gradient response and the positive oscillator construction obey different tests. [Single-copy calculation](DIRAC_HYBRID_CAUSAL_CLOCK.md) · [Independent spatial response](DIRAC_DENSITY_GRADIENT.md) · [Related continuum Dirac polarization calculation](https://arxiv.org/abs/1410.1547)

**A partner with a bounded rest energy.** The unsheared squared speed is
\[
 c_\ell^2=(m-\epsilon)\left[\frac{(c+d/3)^2}{m}
               +\frac{4d^2}{9(m+M)}\right]
          \le \frac{m_\ell}{m} v_{\max}^2,\qquad v_{\max}=c+d.
\]
Indeed the coefficient of \(p_i^2\) in the positive energy is \(w^t C_i J C_i w\) and \(J\le I/(2m)\). It follows that the other charge-paired rest energy satisfies
\[
 m+\epsilon\ \le\ m_\ell(2v_{\max}^2/c_\ell^2-1).
\]
This particular upper pair responds to the same linear onsite strain with the opposite sign in its energy. The bound provides a finite spectroscopic scale, in this model, once the maximal matter velocity and the light-pair velocity have been measured.

For \(m=1,M=3,\epsilon=0.24,c=0.8,d=0.6\), the two light rest energies remain 0.76, \(c_\ell^2=0.7904\), and \(C=+0.1075\) for both light excitations. The other pair has rest 1.24 and energy coefficient \(-0.1075\). Its bound is 3.00923. The commuting density choice, the rest-locking function and the choice of light orbitals are explicit microscopic inputs. These measurements use prescribed shear. An equation selecting that shear from the vacuum remains to be derived. [Reproduce the paired spectra and bounds](scripts/tensor_charge_paired_shear.py)

## A single connected model saturates the bound and predicts an inertia cost

The common shear can also be realized with one connected flavor Hamiltonian. This example achieves the inverse-gap scaling with a density vertex that commutes with all three velocities. It allows an additional test in which the density coupling grows as the heavy bands recede.

Use orbital basis \(l=00, a=10, b'=01, c'=11\), bit flips \(X_1,X_2\), and \(Y=|a\rangle\langle b'|+|b'\rangle\langle a|\). Give \(l\) rest mass \(m\) and the other three orbitals mass \(M\), collected in \(M_f\). Pick \(y=\gamma M\) with \(0<\gamma<1\), and \(m<M-y\). Set
\[
 H=\beta M_f+yY+\sum_i\alpha_i p_i V_i + htX_2,\qquad
 V_x=cI+dX_1,\quad V_y=cI-dX_1,\quad V_z=c_zI,qquad 0<d<c.
\]
Put \(c_z^2=c^2+2md^2(m+M)/[(m+M)^2-y^2]\) to make the unstrained light squared speed isotropic. The onsite density \(T=tX_2\) commutes with every hopping. With \(\Gamma_*\) a unitary anticommuting with \(\beta,\alpha_x,\alpha_y,\alpha_z\), the unitary \(\Gamma_* Z_2\) anticommutes with \(H\), where \(Z_2\) is the sign of the second bit. Thus the light particle and hole have exactly equal excitation energies at the same momentum and strain. Their rest derivative vanishes at zero strain. The homogeneous temporal susceptibility is ultraviolet finite for fixed parameters by the bounded-commutator argument above.

For either member of this light pair the derivative in the squared energy is
\[
 g_x'=-g_y'=\frac{4t c d y(3m^2+M^2-y^2)}
 {[(m-M)^2-y^2][(m+M)^2-y^2]},\qquad g_z'=0.
\]
To verify, write \(D_\pm=(m\mp M)^2-y^2\), \(k_\pm=(m\mp M)/D_\pm\), \(l_\pm=y/D_\pm\), where the upper sign uses \(m-M\). The derivative of the positive light rest eigenvector is \(u'=t(l_+|a\rangle+k_+|b'\rangle)\). With \(J=(m+M_f-yY)^{-1}\) and \(d_i=\pm d\), the vector \(x=JV_i|l\rangle=c|l\rangle/(2m)+d_i(k_-|a\rangle+l_-|b'\rangle)\). Differentiate the second-order energy shift through the negative rest block, using \(\lambda'(0)=0\). The result for the squared-energy coefficient is \(2m[2\operatorname{Re}\langle u'|V_i x\rangle+t\langle x|X_2|x\rangle]\), which simplifies to the displayed expression. At fixed \(\gamma\) the common shear tends to \(4tcd\gamma/[M(1-\gamma^2)]\). The model with \(m=t=1,c=0.8,d=0.3,\gamma=0.3\) gives 0.04336938 at \(M=8\) and 0.00061815 at \(M=512\).

**The cost of keeping the common shear finite.** Let \(F_t\) denote the positive absolute vacuum inertia of the filled sea. For fixed \(\gamma,c,d,m\), there is a positive constant independent of \(t,M\) such that \(F_t\ge c_0 t^2\) for sufficiently large \(M\). This concerns the continuum model or a refining sine lattice with \(aM\to0\), and uses the undeformed vacuum. Write
\[
 C=[H,T]=t\beta[M_f,X_2]+yt[Y,X_2].
\]
On the positive \(z\) axis the principal sign projectors are \(\Pi_\pm=(1\pm\alpha_z)/2\). Only the first commutator contributes between opposite signs there, and \(\|\Pi_+C\Pi_-\|_F=2|t|(M-m)\). Also \(\|C\|_F\le\sqrt{24}\,M|t|\). For momenta with \(KM\le |p|\le2KM\) in a sufficiently narrow cone around this axis, \(H\) differs from \(c_z|p|\alpha_z\) by a relative norm bounded by a constant times the cone opening angle plus \(O(1/K)\). Taking the cone narrow and fixed \(K\) large brings both true sign projectors arbitrarily close in norm to \(\Pi_\pm\). This gives \(\|P_+CP_-\|_F\ge M|t|/2\) throughout that open shell for large \(M\). The inertia density there is bounded below by \(2\|P_+CP_-\|_F^2/(2\|H\|)^5\), because commutation supplies one interband energy gap per matrix element of \(T\). Integrating over a volume proportional to \(M^3\) proves the claim. Scaling \(t\) to retain a fixed nonzero \(g_x'\) therefore costs \(F_t\ge c_1 M^2|g_x'|^2\) in this model. The spatial stiffness, the graviton and the clock action have yet to be derived. [Contour, conjugate-pole and heavy-shell checks](scripts/tensor_charge_paired_shear.py)

A two-scale spectral argument extends the quadratic lower cost for fixed common shear to a class of filled vacua, including a bounded onsite moving clock when the light cone has a Dirac principal symbol. [General inertia theorem and assumptions](VACUUM_MATTER_SHEAR_INERTIA.md)

## A pair-production matrix element tests minimal metric coupling

Keep the same microscopic density drive \(h tX_2\), with no velocity drive. A spatially uniform time-varying strain can create a light particle and a light hole at opposite physical momenta. Let the momentum in the two Bloch eigenstates be \(p_i\hat e_i\), tending to zero; the required drive frequency tends to \(2m\). Divide the Frobenius norm of the strain matrix element between their two spin subspaces by \(\sqrt2 |p_i|\). The result for \(i=x,y\) is the absolute value of
\[
 b_i=\frac{2t d_i y}{(m+M)^2-y^2},\qquad d_x=d,\quad d_y=-d.
\]
To obtain this formula, perturb each rest eigenvector to first order in its off-diagonal spin hopping \(\alpha_i p_i V_i\). The positive state's heavy negative-rest component comes from \((m+M_f-yY)^{-1}V_i l\), whose entry on \(b'=X_2l\) is \(d_i y/[(m+M)^2-y^2]\). The negative state's heavy positive-rest component comes from \(-(m+M_f+yY)^{-1}V_i l\), giving the same entry. The source couples each entry to \(l\); the two amplitudes add with the same spin matrix \(\sigma_i\). This computation uses both eigenstates of the microscopic Hamiltonian.

A minimally coupled Dirac Hamiltonian with measured light speed \(c_\ell=c_z\), rest mass \(m\), and the same squared-speed derivative \(g'_i\), has strain vertex \((g'_i/(2c_\ell))\alpha_i p_i\) in a symmetric, nonrotating frame. The ratio of the two near-threshold matrix-element magnitudes is therefore
\[
 \mathcal R=\frac{c_\ell}{c}\frac{D}{D+2m(M+m)},\qquad D=(M-m)^2-y^2>0.
\]
It is strictly below one for every allowed \(0<d<c,\ 0<y<M-m\). Indeed \(c_\ell^2/c^2=1+2m(d/c)^2(M+m)/[(M+m)^2-y^2]<1+2m(M+m)/D\), which gives \(\mathcal R<\sqrt{D/[D+2m(M+m)]}<1\). The measured ratios were 0.7178532, 0.9337163, 0.9838737 and 0.9959989 as \(M\) increased from 8 to 32, 128 and 512 at fixed \(m=1\). Agreement of particle and hole dispersion alone consequently leaves an independently measurable matter coupling undetermined. This is a finite-frequency minimal Dirac test. An effective matter theory with additional curvature or strain-velocity couplings can have a different pair-creation amplitude. [Spin-summed spectral check](scripts/tensor_charge_paired_shear.py)

Comparing the same invariant mass in different frames isolates the finite-band onsite source even when the covariant comparator includes curvature-dependent form factors. [Boosted pair test](DIRAC_BOOSTED_PAIR_TEST.md)
