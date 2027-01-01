# What two-boundary exchange constraints select

A doubled four-spin cell can select a reference state by a positive Hamiltonian, give a negative trace response to a complementary clock, and retain five physical spin-two transitions. Resolving two overlapping bond energies more finely places a quantitative limit on that negative response. Both facts follow at finite Hilbert dimension. The original energy-constrained clock construction is due to [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885).

## A native reference with signed transitions

Use the five unit Heisenberg bonds of [the single-cell model](FIVE_BOND_RELATIONAL_GROUND.md), omitting bond 34, and set the ground energy of their sum \(h\) to zero. The product of singlets on 12 and 34 is \(\eta\), of energy 1. The pair of triplets coupled to spin zero is \(\Omega\), of energy 0. Each of the five spin-two states has energy 3. On a second identical cell use the dual representation. Set

\[
 G=h\otimes1-1\otimes h^T,\qquad K=(h\otimes1+1\otimes h^T)/2,\qquad
 D=P_{12,1}+P_{34,1},\qquad
 H_{\rm prep}=\Gamma G^2+\delta(D\otimes1+1\otimes D^T).
\]

Here \(P_{ij,1}\) projects a dimer onto its spin-one triplet. Both dimer Casimirs commute with \(h\), by expressing it in terms of the total Casimir and the 34 Casimir. For \(\Gamma,\delta>0\), the unique zero-energy preparation is \(\eta\otimes\bar\eta\), with gap at least \(\delta\). The two dimer pins supply a specific microscopic choice of reference. The single condition \(G=0\) alone has several possible references.

For a normalized joint target \(v\) define the Hermitian transition \(A_v=|v\rangle\langle\eta\bar\eta|+\mathrm{hc}\). Both \(K\) and each of the following transitions commute with \(G\). The trace target is \(\Omega\otimes\bar\Omega\). The two quintets under simultaneous rotations carry \(2\otimes 2^*=0\oplus1\oplus2\oplus3\oplus4\). Take any orthonormal basis of the five-dimensional spin-two summand as the shear targets. In the selected reference,

\[
 \tfrac12\langle[A_v,[K,A_v]]\rangle =
 \begin{cases}-1&v=\Omega\bar\Omega,\\+2&v\ \text{in the joint spin-two summand}.\end{cases}
\]

This follows by subtracting the reference eigenvalue of \(K\) from the target eigenvalue. Every trajectory these transitions generate stays in the exact zero-constraint sector. With \(H_{\rm prep}\) as the time generator, the same six matrix elements all equal \(4\delta>0\). Negative response requires physically implementing the complementary native generator \(K\). A single passive ground and a single generator obey the positive spectral sum rule. The joint quintet establishes a spin representation at one cell. A propagating transverse wave further requires spatial dynamics.

The six transition matrix elements can also be reached with finite spin operations. Choose any real orthonormal basis \(E^A\) of symmetric traceless \(3\times3\) matrices and form

\[
 B=\frac{2}{\sqrt3}(h_{13}-h_{14}),\qquad
 F_A=4\sum_{ij}E^A_{ij}S_{1i}S_{3j}.
\]

The single-spin density at either end of either dimer is \(I/2\), hence \(\langle\eta|F_A F_B|\eta\rangle=\delta_{AB}\). Rotation covariance puts all \(F_A\eta\) in the quintet. The trace product \(B\otimes B^T\) reaches \(\Omega\bar\Omega\). For shear use

\[
 O_A=\sqrt{12/7}\sum_{BC}{\rm tr}(E^A E^B E^C)F_B\otimes F_C^T .
\]

These five operators transform as spin two and create orthonormal neutral targets. The squared norm follows from \(\sum_{BC}{\rm tr}(E^A E^B E^C){\rm tr}(E^D E^B E^C)=7\delta_{AD}/12\), evaluated in a diagonal and symmetric off-diagonal STF basis. To make the full operators preserve the constraint, replace each raw rod \(O\) by \(\sum_{k=0}^{6}e^{2\pi ikG/7}Oe^{-2\pi ikG/7}/7\). The eigenvalues of \(G\) are integers from \(-3\) through \(3\), so the finite average retains exactly the equal-\(G\) matrix elements. It leaves the action on the prepared reference unchanged. This is an explicit additional port using coherent exchange evolution and an average; independent microscopic bond clocks can impose stricter tests.

## Simultaneous independent local advances

Let \(G_b=h_b\otimes 1-1\otimes k_b^T\) compare any finite family of Hermitian operators across two boundaries, possibly with different dimensions. Vectorizing a map \(X\) from right to left identifies the common zero space with the solutions of \(h_bX=Xk_b\) for every \(b\). Thus \(XX^\dagger\) commutes with the entire left algebra. This remains true in mixtures and with entangled spectators. Writing the two representations as inequivalent irreducibles with multiplicities \(m^L_\lambda,m^R_\lambda\), each intertwiner block is \(I_\lambda\otimes X_\lambda\). The physical dimension is \(\sum_\lambda m^L_\lambda m^R_\lambda\). For any such reference, a left perturbation belonging to its matched algebra has zero linear expectation response at the instant of application, even against an observable evolved for finite time by a one-sided Hamiltonian. This follows directly from cyclicity of the trace.

For the native cell even approximate simultaneous matching of *only* 13 and 14 is restrictive. Put \(s=p_\eta+p_\Omega\), and measure the unconditioned one-cell populations. Write \(Y=i(|\Omega\rangle\langle\eta|-|\eta\rangle\langle\Omega|)\) with the sign of \(\Omega\) fixed by \(\Omega=h_{13}\eta/\|h_{13}\eta\|\). The scalar \(B=h_{13}-h_{14}\) preserves the two-dimensional singlet space and restricts there to \(\sqrt3\,\sigma_x/2\). Its commutator satisfies \(-i[B,Y]=\sqrt3(P_\eta-P_\Omega)\) on the entire cell. Cauchy–Schwarz on a purification then gives

\[
 3|p_\eta-p_\Omega|^2\ \le\
 4\|(G_{13}-G_{14})\Psi\|^2\,\|Y\Psi\|^2
 \ \le\ 8s\,\langle G_{13}^2+G_{14}^2\rangle .
\]

The bound allows arbitrary Hermitian comparators on the mirror and \(s=0\). For \(T=|\Omega\rangle\langle\eta|+\mathrm{hc}\), the one-sided signed response is exactly \(\langle[T,[h,T]]\rangle/2=p_\Omega-p_\eta\). Averaging over sites and applying Cauchy–Schwarz again gives \(|\overline{p_\eta-p_\Omega}|^2\le 8\bar s\,\overline{\langle G_{13}^2+G_{14}^2\rangle}/3\). An order-one mean sign thus costs an order-one matching energy per cell.

For identical mirrors, \(h_{ij}=P_{ij}/2-I/4\), where \(P_{ij}\) swaps sites. Each comparison square is \((1-P^L_{ij}P^R_{ij})/2\). Positive comparison penalties on a connected graph generate invariance under every simultaneous permutation. On \(n\) pairs of qubits the common zero sector is \({\rm Sym}^n(\mathbb C^4)\), dimension \(\binom{n+3}{3}\). The translation of a periodic graph acts trivially there. A bare site-covariant probe of any nonzero crystal momentum has zero compression, including a spin-two probe. On the hypercubic graph a defect of any of the other three local colors has one-magnon eigenenergy \(\Gamma\sum_i(1-\cos k_i a)\), counting one bond per positive direction. At nonzero momentum that energy measures an exact constraint violation even when it approaches zero at long wavelengths.

## A signed joint port survives all five comparisons

Treat the four sites above as the constituents of **one** cell. As a permutation representation, the four-qubit Hilbert space is the direct sum of the three inequivalent permutation irreps paired with the spin carriers \(V_S\), \(S=0,1,2\). The simultaneous-matching space is therefore \(\bigoplus_{S=0}^2 {\rm End}(V_S)\) with dimensions \(1,9,25\). The permutation average of \(h\) weights all six bonds equally by \(5/6\) and retains the original shift \(7/4\). From \(2\sum_{i<j}S_i\cdot S_j=J^2-3I\), its physical energy in sector \(S\) is

\[
 E_S=\frac12+\frac5{12}S(S+1).
\]

This is also the compression of the original complementary generator \(K\) into the exact common kernel, because every simultaneous permutation acts trivially there. An exactly invariant microscopic generator is the equal-weight exchange average on the two boundaries. The original unsymmetrized \(K\) requires a strong constraint limit to generate this compressed dynamics.

Select the spin-one sector's unique diagonal rotation singlet by adding the positive commuting pin \((J_L^2-2)^2+(J_R^2-2)^2+J_{\rm diag}^2\) to the positive five comparison squares. Here \(J_{\rm diag}\) generates simultaneous rotations of a ket and a dual ket. The unique zero ground vector equals \({\rm vec}(P_1)/3\), with \(P_1\) the rank-nine one-layer spin-one projector. In this reference the downward step to \(S=0\) has energy \(-5/6\), and the upward step to \(S=2\) has energy \(5/3\). The upper sector contains five diagonal spin-two states. The Casimir pin supplies the additional physical choice of reference. Its effect during evolution is measurable. On the exact physical sector, adding this pin with coefficient \(\delta\) to \(K_{\rm av}\) changes the signed downward step to \(-5/6+8\delta\). The unique middle-sector reference becomes the ground of this combined generator precisely when \(\delta>5/48\). At equality it is degenerate with the lower-spin singlet. Preparation and propagation can therefore be distinguished by following this single line.

In particular there is a direct two-body source for these steps. For a real symmetric polarization \(E\), let

\[
 X(E)=\sum_{r=1}^4\sum_{ij}E_{ij}\,S_{ri}\otimes S_{rj}^{T}.
\]

Every \(X(E)\) commutes with each simultaneous site swap and preserves all five comparison squares. Acting on the reference gives the vectorization of \(Y_E=\sum_{rij}E_{ij}S_{ri}P_1 S_{rj}/3\). Its squared transition weight into spin sector \(S\) is exactly \(\|P_S Y_E P_S\|_{\rm F}^2\). The table follows by inserting the rational Casimir projectors
\(P_0=(J^2-2)(J^2-6)/12,\ P_1=J^2(6-J^2)/8,\ P_2=J^2(J^2-2)/24\).
For the shear row it suffices to use \(E={\rm diag}(1,-1,0)/\sqrt2\) and rotation invariance of the quadratic form on spin two.

| Unit Frobenius polarization | \(S=0\) | \(S=1\) | \(S=2\) | Unfiltered signed first moment |
| --- | ---: | ---: | ---: | ---: |
| Scalar \(E=I/\sqrt3\) | \(2/3\) | \(3/4\) | \(5/12\) | \(5/36\) |
| Any symmetric traceless shear | \(0\) | \(3/16\) | \(7/48\) | \(35/144\) |

The native commutator itself has a signed response at low frequency, with both rods instantaneous and no bandwidth parameter in the Hamiltonian. With the selected joint state and physical exchange generator, define its one-sided Laplace transform
\[
 {\cal L}_E(\nu)=\tfrac12\int_0^\infty e^{-\nu t}i\langle[X(E,t),X(E,0)]\rangle\,dt
   =\sum_{\Delta\ne0} W_\Delta\,\frac{\Delta}{\Delta^2+\nu^2},\qquad \nu>0 .
\]
Here \(\Delta=E_S-E_1\) is signed and \(W_\Delta\) is the table entry. In native units the unmodified scalar and shear give \({\cal L}_{\rm scalar}(0^+)=-11/20\) and \({\cal L}_{\rm shear}(0^+)=7/80\). The finite commutator removes precisely degenerate transitions at all positive \(\nu\). The Abel limit describes linear dynamical response in the specified pure state. An adiabatic stationary-energy Hessian in the degenerate middle multiplet would require a prescription for its splitting. This indefinite low-frequency response is a property of the raw two-body ports once the physical clock and vacuum pin are chosen.

Both unfiltered first moments are positive. Finite temporal response changes the ratio in a measurable way. Make the **same** causal exponentially weighted port for all six polarizations, \(X_\tau=\int_0^\infty e^{-t/\tau}X(-t)\,dt/\tau\), using the physical exchange clock. This is an additional temporal prescription. Its amplitude at Bohr frequency \(\omega\) is multiplied by \(1/(1+i\omega\tau)\). Put \(L=(1+25\tau^2/36)^{-1}\), \(H=(1+25\tau^2/9)^{-1}\). The signed scalar and shear moments are then

\[
 s_\tau=-\frac59 L+\frac{25}{36}H,\qquad t_\tau=\frac{35}{144}H.
\]

The scalar turns negative at \(\tau>6/(5\sqrt{11})\) in native \(J=\hbar=1\) units. At \(\tau=2/\sqrt{15}\) one has \(s_\tau/t_\tau=-1/2\) and \(t_\tau=105/752\). Rotation symmetry and irreducibility therefore give the full signed first moment
\[
 \tfrac12\langle[X_\tau(E),[K_{\rm av},X_\tau(E)]]\rangle
 =\frac{105}{752}\left({\rm tr}(E^2)-\tfrac12({\rm tr}E)^2\right).
\]
A frequency decomposition or a change of the strain normalization is unnecessary to *use* this port. Equivalently, the filtered first moment equals \(\nu^2{\cal L}_E(\nu)\) of the raw port at \(\nu=1/\tau\). The metric ratio occurs at one definite Laplace frequency \(\nu=\sqrt{15}/2\), while the low-frequency ratio is \(-44/7\). The selected bandwidth and the complementary exchange clock are physical ingredients. The microscopic equations given here do not fix the bandwidth. The signature is a one-cell response. The sign for the ground of the preparation Hamiltonian with its own real-time generator still obeys the positive spectral sum rule. If such cells are placed on a spatial lattice, the five comparisons above exchange constituents *inside* each cell. Intercell transport of the physical tensor, its speed, and physical transverse constraints require independent intercell dynamics. If the comparisons instead connect the constituents across the entire lattice, the simultaneous-permutation result of the previous section applies globally.

## A weaker site clock and a register that preserves waves

Site lapses need only resolve local energy sums. A test with a single mobile defect gives an independent obstruction. On a connected simple graph with at least two vertices, use the position space with site generators

\[
 h_x=\mu|x\rangle\langle x|+
 t\sum_{y\sim x}(|x\rangle-|y\rangle)(\langle x|-\langle y|),\qquad t>0.
\]

This is the one-defect restriction of cell exchange hopping with a local excitation gap. Internal polarizations are spectators. At \(\mu=0\) each \(h_x\) has a unique top eigenvector \(s_x=d_x|x\rangle-\sum_{y\sim x}|y\rangle\), where \(d_x\) is the degree. These columns of the graph Laplacian span the mean-zero subspace. Adjacent \(s_x,s_y\) have inner product \(-d_x-d_y+\#\{\text{common neighbors}\}\ne0\). Products of their spectral projectors along paths supply all \(|s_x\rangle\langle s_y|\). Consequently the generated algebra is the full matrix algebra on the mean-zero space plus the scalar block on constants. At \(\mu>0\) each top eigenvalue satisfies \(\lambda_x/t>d_x+1\), by the Rayleigh quotient on the previous top state. Its eigenvector is \((\lambda_x/t-1)|x\rangle-\sum_{y\sim x}|y\rangle\). These columns are strictly diagonally dominant, span all positions, and retain nonzero adjacent overlaps. The algebra now contains every position matrix. In identical mirrors with \(p\) degenerate polarizations the respective physical dimensions are \(2p^2\) and \(p^2\). This calculation concerns a mobile cell defect with exchange dispersion. Whether it carries a relativistic graviton spectrum is a separate dynamical question.

A different reference does preserve every relational wave. Place \(n\) distinct labels on \(n\) sites, restricted to one occurrence of each. A tag arrangement is \(g\in S_n\), carrying the regular representation. The invariant isometry is

\[
 W\psi=(n!)^{-1/2}\sum_g U(g)\psi\otimes |g\rangle.
\]

Invariance fixes every component in terms of its value at the identity arrangement. Hence the exact common kernel is a copy of the whole input Hilbert space. There is a rate cost for using *physically adjacent* tags to propagate a specified relational bond \(a,b\). In the tag frame, its action on branch \(g\) is \({\bf1}_{g(a)\sim g(b)}h_{ab}\). Its compression is \(p h_{ab}\), with \(p=2|E|/[n(n-1)]\). Its squared norm outside the kernel on \(W\psi\) is \(p(1-p)\|h_{ab}\psi\|^2\), by subtracting the squared compressed norm from the full squared norm. On bounded-degree graphs \(p=O(n^{-1})\). This estimate addresses that gate and leaves other reference dynamics open.

## Reproduction

Run the Python file linked below. On the two 16-state cells it constructs the physical Casimirs, the full \(256\)-state parent, and the five simultaneous-spin-two target vectors. For \(\Gamma=1,\delta=0.3\) it gives preparation gap \(0.3\), signed responses \((-1,2,2,2,2,2)\), and preparation responses \(1.2\). Under five independent bond comparisons the kernel has dimension 35 and the largest singular value of the compressed singlet imbalance is below \(10^{-14}\). The six-site position tests yield commutant dimensions 2 and 1. Enumerating the 720 six-site tag configurations gives adjacent-gate expectation \(0.4\) and variance \(0.24\). [Executable check](scripts/tensor_two_boundary_exchange_clock.py)
