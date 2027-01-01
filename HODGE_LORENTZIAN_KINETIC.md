# A physical-time test of the three-dimensional Hodge vacuum

The spatial Hodge construction has a positive induced inertia for a uniform scale change, even when its exact flat static energy is zero at every scale. Its two positive contributions can be added at each momentum. A lapse imposed on this positive sector excludes an expanding flat Kasner solution of vacuum general relativity. An explicit finite regulator also shows how the common lapse constraint can lose its entire quantum kernel. [Static four-dimensional construction](HODGE_VACUUM_CURVATURE.md) · [Executable checks](scripts/tensor_hodge_lorentzian_inertia.py)

## Exact homogeneous response

Use three spatial dimensions, external physical time and units \(c=\hbar=1\). Set \(q_{ij}=e^{2\sigma}\delta_{ij}\) on a periodic flat torus. The three-dimensional signed static energy is \(\operatorname{Tr} f_M(\Delta_1)-3\operatorname{Tr} f_M(\Delta_0)\). Its four vector multiplicities are \(\alpha_j=(-1,3,-3,1)\) at \(m_j^2=jM^2\); the scalar multiplicities are \(-3\alpha_j\). A positive sign denotes a pair of real oscillators and a negative sign denotes the filled fermion block. Identify the Hilbert fibers by their densitized cochain components and keep the canonical oscillator momenta and coordinates fixed in time. This specifies a temporal coupling that a static spectrum alone cannot select.

At each nonzero spatial Fourier mode, set \(k=e^{-\sigma}|s_a(p)|\) for lattice derivative symbol \(s_a\), and \(\omega^2=m^2+k^2\). Exterior derivative and weighted adjoint in densitized components both scale as \(e^{-\sigma}\). Thus all nonzero singular values of the stacked incidence map have magnitude \(k\) with \(\sigma\)-independent singular vectors. For each mass, the matching spatial polarizations consist of \(3|\alpha_j|\) copies of the following pair of systems:
\[
 H_b=\tfrac12\sum_{i=1}^2(P_i^2+\omega^2 Q_i^2),\qquad
 h_f=\begin{pmatrix}-m&k\\k&m\end{pmatrix}.
\]
The fermion negative line is filled. Surplus positive companion bands have no matrix elements of the scaling force into the occupied space. The zero-momentum oscillators and bands have zero force. These statements hold on the local periodic cochain lattice, which has just one joint zero of the forward derivatives. The homogeneous static ground energy cancels exactly for each combined block, at every value of \(\sigma\).

For a smooth gapped true vacuum of a Hamiltonian depending on position only, the coefficient of \(\dot\sigma^2/2\) in the low-frequency real-time effective Lagrangian is
\[
 I=2\sum_{n>0}
       \frac{|\langle n|\partial_\sigma H|0\rangle|^2}
            {(E_n-E_0)^3}.
\]
It follows by expanding the retarded force susceptibility below its first excitation, or by substituting the first adiabatic excited-state correction into the ground-state action. The static contact and the vacuum-energy derivative have no frequency dependence. Here the two contributions have the same gap \(2\omega\). Each oscillator connects only to level two and has squared matrix element \(k^4/(2\omega^2)\). The occupied fermion connects to its positive partner with squared matrix element \(m^2 k^2/\omega^2\). Therefore
\[
 I_b=\frac{k^4}{4\omega^5},\qquad
 I_f=\frac{m^2 k^2}{4\omega^5},\qquad
 I_b+I_f=\frac{k^2}{4\omega^3}.
\]
All three formulas are exact adiabatic coefficients at finite spatial cutoff. More generally, the subtracted Euclidean frequency kernel per pair is exactly \(I\nu^2/(1+\nu^2/(4\omega^2))\), since the two species have the same transition energy. There is no need for a zero-frequency extrapolation in deriving the sign. [D’Alessio and Polkovnikov, adiabatic mass tensor](https://arxiv.org/abs/1309.6354)

At \(\sigma=0\), take infinite spatial volume and a spherical continuum momentum cutoff \(\Lambda\). The coefficient per coordinate volume is
\[
 \frac IV=\frac{3}{8\pi^2}\sum_j |\alpha_j|
 \left[\frac{\Lambda\sqrt{\Lambda^2+m_j^2}}2
  +\frac{m_j^2\Lambda}{\sqrt{\Lambda^2+m_j^2}}
  -\frac32m_j^2\operatorname{asinh}(\Lambda/m_j)\right].
\]
At fixed \(M\) this is \(3\Lambda^2/(2\pi^2)-45M^2\log(\Lambda/M)/(4\pi^2)+O(M^2)\). The negative subleading term comes from expanding an everywhere positive integral. On the actual forward lattice the leading result is \(6 a^{-2}\int_{[-\pi,\pi]^3} [4\sum_i\sin^2(\theta_i/2)]^{-1/2}d^3\theta/(2\pi)^3\), with a different positive cutoff coefficient. This follows by scaling momentum and dominated convergence at fixed masses. The result uses uniform external strain, low frequency at fixed cutoff and gap, then ultraviolet refinement. A different time coupling changes the magnitudes. For instance introducing a coordinate inertia \(Z(\sigma)>0\) in each oscillator as \(P^2/(2Z)+Z\omega^2 Q^2/2\) leaves the static eigenvalues unchanged and replaces the pair response by \((\partial_\sigma\log(Z\omega))^2/(4\omega)\). Positivity persists for every such choice.

## A constraint test on physical flat metrics

On a smooth closed three-manifold the static heat coefficient gives \(-E_M=C_3 M^2\int\sqrt q R+o(M^2)\), with \(C_3=(9\log3-14\log2)/(16\pi^2)>0\). Indeed the rank cancels, the one-form Ricci endomorphism contributes the curvature, and \(\int_0^\infty y^{-2}e^{-y}(1-e^{-y})^3dy=9\log3-14\log2\). The continuum static asymptotic is taken before the large-mass limit. With that sign, the Lorentzian ADM action would have \(C_3 M^2\int N\sqrt q(K_{ij}K^{ij}-K^2+R)\). The homogeneous scale has \(I_{\rm ADM}/V=-12C_3 M^2\) at \(N=1,\sigma=0\). A static match cannot turn a sum of positive spectral weights into this trace coefficient.

Multiplying the literal microscopic Hamiltonian by a spatially constant lapse \(N>0\) leaves the vacuum invariant, rescales every energy gap by \(N\), and scales each uniform strain matrix element by \(N\). Consequently the inertia becomes \(I/N\). A lapse derivative proportional to \(H\) has zero vacuum transition matrix elements. A homogeneous shift couples to translation, which commutes with a homogeneous vacuum Hamiltonian. In quadratic response around a translation-invariant state, nonzero-momentum lapse and shift modes do not mix with the zero-momentum strain. Eliminating ordinary passive velocity channels from a positive kinetic quadratic form also preserves nonnegativity, since the reduced form is the infimum over the eliminated velocities.

The sign has a consequence on the classical constraint surface. A compact flat Bianchi I slice with \(K^i{}_j=\mathrm{diag}(H,0,0)\), \(H\ne0\), solves \(R+K^2-K_{ij}K^{ij}=0\) and the momentum constraints. It evolves locally as the flat Kasner metric \(-dt^2+t^2 dx^2+dy^2+dz^2\) with periodic spatial coordinates. Its changing circumference is measurable and a periodic spatial diffeomorphism cannot remove it. Constant anisotropic flat coframes still have exactly cancelling static vacuum energies by the rank identity. For a single-axis change, positive oscillator blocks with \(s_{a,1}(p)\ne0\) have a varying \(\omega\) and strictly positive inertia. Every filled-block contribution is nonnegative. The uniform lapse equation of the corresponding passive quadratic kinetic action, with zero static potential on this homogeneous family, excludes this velocity. Subtracting a constant energy can tune one speed but cannot give the whole vacuum Kasner family or its null quadratic form. These conclusions assume the normal charge is obtained from the stated positive physical-time Hamiltonian. A canonical clock momentum of either sign, a separate bare gravitational action or direct time-derivative metric couplings change the normal charge.

## Exact finite-regulator failure of a zero-energy projection

Use two allowed metric readings with different \(k_1,k_2>0\). The geometry hopping is \(\tau(1-P)\), \(\tau>0\), where \(P\) projects onto the spatially constant combination of the two readings tensored with the entire carrier space. At reading \(i\) use its literal Hamiltonian \(H_i\), with ground energy exactly zero by the static cancellation. Suppose each has unique vacuum \(\Omega_i\) and gap at least \(\Delta>0\). For one pair above their overlap is
\[
 s=|\langle\Omega_1|\Omega_2\rangle|
 =\frac{2\sqrt{\omega_1\omega_2}}{\omega_1+\omega_2}
  \sqrt{\frac{1+(m^2+k_1k_2)/(\omega_1\omega_2)}{2}}<1.
\]
The two factors follow from the two real oscillator Gaussians and the overlap of the two occupied spinors. Independent spectator blocks multiply this overlap by factors of magnitude at most one.

The uniform putative constraint is \(C=\tau(1-P)+\sum_i |i\rangle\langle i|\otimes H_i\). Let \(Q\) be the projection onto the two conditional vacuum lines. Then \(C\ge\tau(1-P)+\Delta(1-Q)\) and \(\|PQ\|^2=(1+s)/2\) by diagonalizing the two-by-two overlap Gram. Diagonalizing the weighted sum of two projections on each principal-angle plane, or bounding the block Gram of their ranges, gives
\[
 C\ \ge\ \tfrac12\big[\tau+\Delta-
 \sqrt{(\tau-\Delta)^2+2\tau\Delta(1+s)}\big]I\ >0 .
\]
Thus the zero-energy physical projector is exactly zero. Additional local constraints whose uniform sum is \(C\) have no simultaneous zero state. For \(m=0.8,k_1=0.5,k_2=2.1,\tau=0.7\), the rigorous lower bound is \(0.02755074\); direct diagonalization with twenty Fock levels per real oscillator gives \(0.03845520\). The lower bound applies in the untruncated oscillator Hilbert space. The finite matrix test uses variational compressions of that Hamiltonian.

The same proof works with a compact connected interval of scale readings having Neumann boundary conditions and positive kinetic gap above the constant geometry state. In that case \(\|PQ\|^2=\|\int |\Omega(\sigma)\rangle\langle\Omega(\sigma)|d\mu(\sigma)\|\) for normalized uniform measure. The positive average has trace one and norm strictly below one if the vacuum lines vary on a set of positive measure. A redesigned metric-hop unitary taking \(\Omega_1\) exactly to \(\Omega_2\) instead gives a one-dimensional kernel on the two-site graph, the parallel transported vacuum. Both results use the particular positive metric hopping, the global zero of energy fixed by the paired field content, and vacuum-line uniqueness. They do not exclude a microscopic gravitational theory with an independently derived signed constraint or different clock sector.
