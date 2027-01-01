# Local filled bands for the static Proca and scalar ground energies

On a finite cochain lattice, with a prescribed static positive lapse and spatial metric, a local Hamiltonian can realize either sign of the **physical** massive Proca or scalar oscillator energy in its unrestricted ground state. Positive coefficients use ordinary real bosons. Negative coefficients use local filled fermion bands with the required frequencies. Every surplus orbital is gapped and empty. The result holds for the whole nonlinear static family on one Hilbert space.

## Physical canonical blocks

Use real site-based components of \(p\)-cochains \(X_p\). The derivative matrices \(d_0:X_0\to X_1,\ d_1:X_1\to X_2\) obey \(d_1d_0=0\), and the dagger uses the unweighted site inner product. Let \(G_p=\sqrt{\det q}\,\bigwedge^p q^{-1}\) be the positive component density on \(p\)-forms. The scalar lapse \(N\) multiplies every component at the site. All \(G_p\), their positive square roots and inverses, and \(N\) act within sites. The same construction works on any finite local complex with such block-local weights and \(N\) commuting with them. Coordinates and momenta are conjugate in the unweighted basis. Periodic boundaries eliminate surface terms.

Write \(H=(\Pi^\dagger K\Pi+Q^\dagger VQ)/2\). For a minimally coupled real scalar of mass \(m>0\),

\[
 K_s=NG_0^{-1},\qquad V_s=m^2NG_0+d_0^\dagger NG_1d_0.
\]

For a real Proca field use the three spatial components \(A\) and the nondynamical temporal component \(A_t\). Before eliminating \(A_t\) the Lagrangian is

\[
 \tfrac12\|\dot A-d_0A_t\|_{G_1/N}^2-\tfrac12\|d_1 A\|_{NG_2}^2
 -\tfrac{m^2}{2}\|A\|_{NG_1}^2+\tfrac{m^2}{2}\|A_t\|_{G_0/N}^2 .
\]

Thus \(\Pi=(G_1/N)(\dot A-d_0A_t)\). The \(A_t\)-dependent Hamiltonian terms are \(A_t^\dagger d_0^\dagger\Pi-m^2\|A_t\|_{G_0/N}^2/2\). Their Euler equation fixes \(A_t=m^{-2}NG_0^{-1}d_0^\dagger\Pi\), giving

\[
 K_P=NG_1^{-1}+m^{-2}d_0 NG_0^{-1}d_0^\dagger,\qquad
 V_P=m^2NG_1+d_1^\dagger NG_2d_1.
\]

The longitudinal oscillator remains physical. At constant lapse the canonical densitization by \(G_1^{1/2}\) gives squared frequencies \(N^2(m^2+\Delta_1)\) because the exact and coexact stiffnesses have zero product. At a variable lapse the physical frequencies are the positive square roots of the spectrum of \(K_P^{1/2}V_P K_P^{1/2}\). The order of operators in \(K_P,V_P\) retains the lapse dependence of Gauss elimination. [Massive Proca theory on curved spacetime](https://www.sciencedirect.com/science/article/pii/S0034487718300867)

## Local factors and a uniform positive gap

Take \(K=A^\dagger A,\ V=B^\dagger B\) with \(A=(A_0,A_1)^T,\ B=(B_0,B_1)^T\) denoting a stack of row blocks.

| Carrier | \(A_0\) | \(A_1\) | \(B_0\) | \(B_1\) |
|---|---|---|---|---|
| Scalar | \((NG_0^{-1})^{1/2}\) | no rows | \(m(NG_0)^{1/2}\) | \((NG_1)^{1/2}d_0\) |
| Proca | \((NG_1^{-1})^{1/2}\) | \(m^{-1}(NG_0^{-1})^{1/2}d_0^\dagger\) | \(m(NG_1)^{1/2}\) | \((NG_2)^{1/2}d_1\) |

Both leading blocks are square, positive, and invertible within each site. The nonzero singular values of \(F=AB^\dagger\) are exactly \(\omega_\ell=\sqrt{\lambda_\ell(K^{1/2}VK^{1/2})}\). In fact \(A K^{-1/2}\) and \(B V^{-1/2}\) are isometries and remove the surplus spaces in computing singular values. For Proca, the ostensibly second-derivative block \(A_1 B_1^\dagger\) vanishes identically since it contains \((d_1 d_0)^\dagger\). The leading block \(A_0 B_0^\dagger=mN\) is onsite. Thus \(F\) needs only onsite and first-difference hoppings at every \(N,q\). The scalar \(F\) has the same range.

For either species, with \(G=G_0\) or \(G_1\), \(K\ge N_{\min}G^{-1}\), \(V\ge m^2 N_{\min}G\). Inverting the first inequality gives \(V\ge m^2N_{\min}^2 K^{-1}\), hence
\[
 \omega_{\min}\ge mN_{\min}.
\]
This lower bound is uniform in volume, spacing and spatial anisotropy at fixed lapse lower bound. For bounded metrics and inverse metrics and bounded \(N\), the first-difference formula for \(F\) also gives \(\omega_{\max}\le C(m+a^{-1})\) on a cubical lattice of spacing \(a\).

The chiral matrix with \(F,F^\dagger\) off its diagonal has unwanted zero orbitals from the rectangular factors. Remove them by adding only positive diagonal-block operators. Define \(W_A=(-A_1A_0^{-1},I)\), omitting it if \(A_1\) has no rows, and define \(W_B\) analogously. At fixed \(\eta>0\) the fermion one-particle Hamiltonian is

\[
 h_{\rm f}=
 \begin{pmatrix}\eta W_A^\dagger W_A&F\\ F^\dagger&\eta W_B^\dagger W_B\end{pmatrix}.
\]

\(\ker W_A=\operatorname{ran} A\) and \(F\) annihilates \((\operatorname{ran}B)^\perp\). On the active spaces all \(\pm\omega_\ell\) are unchanged. On the orthogonal complements the extra levels are the eigenvalues of \(\eta W_A W_A^\dagger,\eta W_B W_B^\dagger\), counting multiplicities. They are all at least \(\eta\), since \(W_A W_A^\dagger=I+(A_1A_0^{-1})(A_1A_0^{-1})^\dagger\). These penalties have range at most two difference links. Their upper edges may grow quadratically in inverse spacing. They always remain empty in the physical vacuum. Filling every negative level yields exactly \(-\sum_\ell\omega_\ell\) and a unique fermion ground state. The particle or hole gap is at least \(\min(\eta,mN_{\min})\). With real positive-frequency bosons added the same lower bound holds for the unrestricted product ground.

## Integer species and normalization

In the ordinary physical normalization, each real canonical boson contributes \(+\frac12\sum_\ell\omega_\ell\). To realize **any** signed integer \(w\) in these units, take
\[
 f=\max(0,\lceil-w/2\rceil)\quad\hbox{complex fermion copies},\qquad
 b=w+2f\quad\hbox{real canonical boson copies}.
\]
Both counts are nonnegative and \(b/2-f=w/2\). In particular one proxy and one real physical boson realize a single negative real-boson vacuum energy without dividing the joint Hamiltonian by two.

Use \(m_j^2=jM^2,\ \alpha=(-1,3,-3,1)\), and take \(w=\alpha_j\) for Proca, \(w=-3\alpha_j\) for scalar at each mass. The resulting local many-body Hamiltonian has the static ground energy

\[
 E_{\rm joint}(q,N)=\tfrac12\sum_{j=1}^4\alpha_j
    \left(\sum_\ell\omega_{P,j,\ell}(q,N)-3\sum_\ell\omega_{s,j,\ell}(q,N)\right).
\]

This uses the ordinary Schrödinger oscillator and empty-orbital fermion vacuum conventions without a geometry-dependent energy subtraction. The counts are held fixed as \(q,N\) vary. If energies are expressed as \(\operatorname{Tr}\omega\) per species, doubling the whole list realizes that normalization. The fermion orbitals reproduce static vacuum spectra of bosons. Their finite-frequency stress response, spin, statistics, thermal state and actions on time-dependent backgrounds require independent checks. The underlying geometric cochain weights and particle counts are supplied inputs.

## Direct covariance and finite-cell tests

An independent check retains \(A_t\) in the massive Euclidean vector quadratic form at real temporal frequency \(\xi\). Write \(S=G_1/N\), \(T=m^2 G_0/N\), and \(L=d_0^\dagger S d_0+T\). Its lower-right block is \(L\), its spatial block is \(V_P+\xi^2 S\), and the off-diagonal blocks are \(i\xi S d_0\) and its adjoint. By the Woodbury formula the spatial Schur complement is \(V_P+\xi^2 K_P^{-1}\). Therefore the determinant divided by its value at \(\xi=0\) equals \(\prod_\ell(1+\xi^2/\omega_\ell^2)\). This check does not assume that a fermion proxy has Proca time evolution.

On a \(3^3\) torus the executable builds a nondiagonal, position-dependent spatial metric and a nonuniform positive lapse. It tests Gauss elimination from the unreduced Proca Hamiltonian, the three temporal determinant ratios, every active and surplus eigenvalue of the actual fermion hopping matrix, and all four signed masses. At \(M=0.8,\eta=0.37\) the first Proca and scalar frequencies are \(0.7533060\) and \(0.7558146\). The many-species ground energy and the independent physical signed-frequency sum both give \(0.000327017\). Constant flat geometry at uniform lapse has three vector frequencies for each scalar one. A nonuniform lapse on a flat spatial slice gives a nonzero finite-cutoff contrast, as can occur when the four-dimensional static metric is curved. [Executable finite-cell verification](scripts/tensor_static_proca_clock_ports.py)
