# What a mixed matter–geometry clock must do at a Fermi edge

A compensating geometric clock may act on the measured matter itself. There is still a lower bound on a spatially varying clock acting on the vacuum if the *same* clock at uniform lapse generates a dispersing, locally dressed fermion. Its forward energy slope fixes the variation across the particle–hole crossings of a long-wavelength vacuum measurement. A spatial divergence can change the offset of these matrix elements while leaving their variation fixed. This extends the commuting-witness test to a class of genuinely mixed local operators. [Earlier vacuum and current tests](VACUUM_SHAPE_STIFFNESS_AND_CURRENT.md)

## A bound allowing general local mixed operators

Work at unit lattice spacing on a periodic ring, \(L=4m+2\), with a half-filled sea and Fermi points \(\pm\pi/2\). The joint vacuum \(\Omega\) has a local canonical fermion \(d_x\) whose momentum modes have exactly filled or empty occupation there. For example \(d_x=Uc_xU^\dagger\), \(\Omega=U(\mathrm{FS}\otimes g)\) for a translation-covariant finite-depth even local unitary \(U\) and any geometric reference state \(g\). All locality here refers to the physical fermion grading, or its exact spin realization. The modes \(d_p=L^{-1/2}\sum_x e^{-ipx}d_x\) furnish orthonormal particle–hole excitations \(d_{p+q}^\dagger d_p\Omega\) when \(p\) is filled and \(p+q\) empty.

Let \(C_x\) be bounded translates of any even Hermitian finite-range density, including matter-dependent geometric terms, and \(C(q)=\sum_x e^{iqx}C_x\). Its relative forward expectation on a normalized added fermion is \(E_{\rm add}(p)=\langle d_p C(0)d_p^\dagger\rangle-\langle C(0)\rangle\). For a removed fermion use \(E_{\rm hole}(p)=\langle d_p^\dagger C(0)d_p\rangle-\langle C(0)\rangle\). Denote the limiting slopes of \(+E_{\rm add}\) or \(-E_{\rm hole}\) on each edge by \(v_R,v_L\). They can be measured by neighboring momentum differences. They are actual energy slopes if the uniform clock advances the measured excitations. Mere identification of \(C_x\) as a constraint does not imply this.

The Hermitian cosine lapse at harmonic \(n\ge2\), \(q=2\pi n/L\), satisfies
\[
 \liminf_{L\to\infty}\left\|\frac{L}{4\pi}[C(q)+C(-q)]\Omega\right\|^2
   \ \ge\ (v_R^2+v_L^2)\frac{n(n^2-1)}{48}.                         \tag{1}
\]
The clock unit on the left is explicit. Fixed midpoint rather than site smearing does not change the limit. For \(|v_R|=|v_L|=v\), the \(n=2\) bound in norm is \(|v|/2\).

To prove (1), form the local matrix of graded commutators
\[
 M_{xy}=\langle\{d_y^\dagger,[d_x,C_0]\}\rangle,\qquad
 V_L(q,p)=\sum_{x,y}e^{-i(p+q)x+ipy}M_{xy}.
\]
Terms vanish outside the bounded neighborhood where the outer fermion can meet the inner operator. Thus \(V_L\) is a trigonometric polynomial with uniformly bounded first and second derivatives. Translation covariance identifies it with \(\langle\{d_p^\dagger,[d_{p+q},C(q)]\}\rangle\). For an occupied-to-empty crossing, three of the four terms vanish by exact filling. The remaining term is the matrix element of \(C(q)\) between \(\Omega\) and \(d_{p+q}^\dagger d_p\Omega\). At \(q=0\) the same expression is \(E_{\rm add}(p)\) on an empty mode and \(-E_{\rm hole}(p)\) on a filled mode. These are exact matrix-element identities for interacting \(C_x\). They require no Gaussian factorization of its mixed geometry operators.

Write \(b=2\pi/L\). At the right edge, \(p_r=\pi/2-(r+1/2)b\), \(0\le r<n\), give \(n\) orthogonal crossings for \(C(q)\). Expanding \(V_L(nb,p_r)/b\), all \(p_r\)-independent terms can be projected away, even if they diverge. The remaining vector is
\[
 -\partial_p V_L(0,\pi/2)\,
       (r-(n-1)/2)_{r=0}^{n-1}+O_n(b).
\]
Uniform second derivatives ensure that the derivative equals the sampled forward slope up to \(O_n(b)\). Its squared norm tends to \(v_R^2 n(n^2-1)/12\). The left crossings from \(C(-q)\) obey the same estimate and have different total momentum. Projection onto the two sets and the factor \(1/2\) in the cosine give (1). A quasi-local implementation with uniform absolute second spatial moments of \(M_{xy}\) obeys the same proof. In one dimension, if all local norms are bounded and the radii grow to \(r_L\), a conservative estimate of these moments is \(O(r_L^4)\), so \(r_L^4/L\to0\) suffices.

The bound leaves open fermions without a sharp locally dressed sea, nonlocal relational operators and a positive physical time distinct from \(C(0)\). A visible *bare* occupation jump smaller than one does not establish the existence of exact locally dressed particle creation operators.

## An entangled link–fermion vacuum and its two readouts

Anchor a spin on each outgoing link and define
\[
 U=\prod_j e^{i\theta n_j Z_j},\qquad d_j=U c_jU^\dagger=e^{-i\theta Z_j}c_j,
 \qquad \widetilde X_j=U X_j U^\dagger .
\]
With \(t,\Delta>0\), the autonomous Hamiltonian is the sum of the local
\[
 C_j=-t(d_j^\dagger d_{j+1}+d_{j+1}^\dagger d_j)
       +\tfrac{\Delta}{2}(1-\widetilde X_j).
\]
The hopping depends on link phases. The spin flip depends on the matter occupation and need not commute with the undressed hopping. Conjugating the entire Hamiltonian back gives the free hopping plus independent gapped spins, so \(U(\mathrm{FS}\otimes |{+x}\rangle^{\otimes L})\) is its exact ground state. This is an exactly solvable finite-depth dressing; its quasiparticles do not scatter from each other.

The bare occupation is \(z n_p^{\rm FS}+(1-z)/2,\ z=\cos^2\theta\). In position space every off-site one-body element acquires \(z\), while the onsite density is unchanged. The bare added electron has coherent squared overlap \(z\) on the unoccupied band. The rest of its creation vector has one spin flip in the undressed description. At \(\theta=\pi/2\) bare occupation has no jump, yet the finite-support physical composite \(d_j\) carries a full sharp edge and the band moves at \(|v|=2t\). Fermion–spin composite readouts also feature in models of metals with a vanishing electronic quasiparticle residue. [Nandkishore, Metlitski and Senthil](https://doi.org/10.1103/PhysRevB.86.045128)

The cosine energy row saturates (1) in the thermodynamic limit. For the right-moving crossings its complex Fourier matrix elements with midpoint smearing are exactly \(-2t\cos(p_r+q/2)\). The dressed projector on each spin annihilates the ground. In the normalization \(1/b\) the absolute variation of the \(n\) crossing elements is therefore fixed by the band speed. Adding the spatial difference of the mixed operator \(n_j\widetilde X_j\) changes the uniform clock by zero and, on the crossings, contributes a constant independent of \(p_r\).

There is also a test with a *bare* matter witness. For \(n=2\) form \(Y=Y_0-Y_1\), where \(Y_r=i(c_{p_r+q}^\dagger c_{p_r}-{\rm h.c.})\). Compress \(U^\dagger YU\) onto the reference spin vacuum. The onsite-density corrections to the two transitions are identical because their transfer wave number is the same; they cancel in the difference. The compressed operator is exactly \(zY\). It follows that the full-clock vacuum commutator with this observable is \(z\) times its free value. The raw undressed XX bond clock has the same commutator expectation in the entangled ground, since a one-body commutator reads the bare occupations. Hence the mixed correction to the raw energy has zero net signed response on this crossing difference even though the operators can fail to commute. The dressed witness \(UYU^\dagger\) sees the full signal at every \(\theta\). A null reading for the bare probe alone can hide a mobile composite.

## Individual local constraints and the matter code

An independent argument applies if an individual local row \(B\) is required to annihilate the joint vacuum. On any fixed set of bare fermion sites the reduced Fermi-sea state \(\rho_{\rm FS}\) has full rank on sufficiently large rings. For an interval of \(s\) sites, a vector annihilated by the restriction of either the occupied or the empty Fourier projector would give a polynomial of degree at most \(s-1\) vanishing on all corresponding momenta. Each set contains at least \(s\) distinct momenta. Thus every eigenvalue of the restricted one-body occupied projector lies strictly between zero and one; the Gaussian reduced many-body operator is faithful. A disconnected set can be put inside a fixed interval. At fixed support its least eigenvalue has a positive thermodynamic limit by the same argument on the two open momentum arcs.

Pull \(B\) back through the finite-depth \(U\) and include its whole support in that interval and the associated geometry sites. With \(\epsilon=\|B\Omega\|\), every normalized matter state \(\chi\) in the encoded sector obeys
\[
 \|B\,U(\chi\otimes g)\|\le
 \epsilon/\sqrt{\lambda_{\min}(\rho_{\rm FS})}.
\]
Indeed the local density operator from \(\chi\) is bounded by the identity, hence by \(\rho_{\rm FS}/\lambda_{\min}\). Tensor this order inequality with the same local geometric density and test it on \((U^\dagger B U)^\dagger(U^\dagger B U)\). Exact local annihilation kills every state of the encoded matter sector. The \((1-\widetilde X_j)/2\) projectors give an example where such constraints coexist with a separate dispersing physical Hamiltonian. This local argument does not treat long-wavelength sums individually; that is the purpose of (1).

[Reproducible finite-ring tests](scripts/tensor_dressed_fermi_clock.py) retain all fermion signs and every link state at six sites in the fixed half-filled sector. At \(\theta=.72,\ t=1\), the matter marginal purity is \(0.2531972\), and the bare and dressed commutator readings, with the commutator divided by \(2i\), are \(0.53973756\) and \(0.95492966\). At \(\theta=\pi/2\) the bare reading vanishes while the dressed reading is unchanged. At \(L=510\) the first three tested cosine-clock norms are \(0.999994,1.999949,3.162114\) at harmonics \(2,3,4\), tending to \(1,2,\sqrt{10}\) from (1).
