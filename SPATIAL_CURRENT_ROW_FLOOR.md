# A four-site obstruction to commuting momentum constraints

Consider a real scalar on a periodic spatial lattice and one component of its momentum density. On any four consecutive sites of a line of length at least five, a positive sum of squared, current-shifted spin annihilators has a strictly positive lower bound for **every normalized joint state**. The bound is independent of the spin capacity, of the scalar energy and of the state on the remaining sites. At fixed spacing and nonzero coupling, it applies to a positive density of blocks in a growing box. It tests the proposed microscopic construction in which the original commuting spin lowerers are shifted by local quantum currents. [Microscopic row and source](FLAT_VACUUM_LAPSE_TEST.md) · [Six-component exchange](SIX_COMPONENT_CAUSAL_EXCHANGE.md)

## Assumptions and result

Take one chosen lattice axis, with oriented centered derivative \((D\phi)_i=t(\phi_{i+1}-\phi_{i-1})\), \(t\ne0\), and \(E_i=e_ie_i^t\). In the finite-volume scalar Schrödinger representation set \(\hbar=1\) and write
\[
 G(U)=\tfrac12(\pi^tU\phi+\phi^tU^t\pi)
     =-i[(U\phi)\cdot\nabla_\phi+\mathrm{tr}(U)/2],\qquad
 j_i=-G(E_iD).
\]
The actual derivative normalization, for example \(t=1/(2a)\), must be used with the corresponding source gain. The spin rows \(b_i\) act on a separate register. They commute with one another and obey \([b_i,b_i^\dagger]\le C_*I\) on the four sites, uniformly in the spin capacity. Both properties hold for fixed real-space combinations of the normalized collective spin lowerers. Put \(A_i=b_i-i\eta j_i\) for real \(\eta\ne0\). In the normalization \(A_i=b_i-i\gamma j_i/\sqrt2\), take \(\eta=\gamma/\sqrt2\).

For each block of four consecutive sites \(I\) and normalized state in the row form domain,
\[
 \delta_I=\Big(\sum_{i\in I}\|A_i\psi\|^2\Big)^{1/2}
 \ \ge\
 d_0=\min\!\left(1,\frac{|\eta t|^2}
 {768\,[\sqrt{1+C_*}+2\sqrt{24}\,|\eta t|]}\right)>0.                 \tag{1}
\]
The numerical constant is a conservative bound. Consequently a Hamiltonian \(\Gamma R^2\sum_i A_i^\dagger A_i+H_{\rm slow}\), \(\Gamma>0\), \(H_{\rm slow}\ge-C\), has lower bound \(\Gamma R^2 n_{\rm blocks}d_0^2-C\) for any collection of disjoint four-site blocks. A fixed product trial with bounded row errors and slow energy also bounds the fixed-volume infimum above by \(O(R^2)\). Thus the absolute unrenormalized energy in slow-clock units grows on the order of \(R^2\) under these hypotheses. In physical refinements one must track \(\Gamma,\eta,t,C_*\) and the time conversion separately. A general additional unbounded stress drive would require its own lower bound on the combined form.

## Why one adjacent pair already has empty joint kernel

Let \(x,y=x+1\) be distinct neighboring sites with the stated ordinary centered derivative. The real matrix
\[
 C=[E_xD,E_yD]=t(e_x e_y^tD+e_y e_x^tD)
\]
has eigenvalues \(-t^2,t^2\) on the invariant span of \(e_x,e_y\), respectively. Its image is that span, so it is diagonalizable with all remaining eigenvalues zero. The commutator of the two shifted rows on smooth tests is
\[
 [A_x,A_y]=-i\eta^2G(C).
\]
If both rows annihilate a state, this also holds distributionally, since the linear differential and finite-spin operators and their adjoints preserve smooth test functions. A real invertible change of scalar coordinates, including its constant Jacobian in the unitary map, turns \(G(C)\) into \(-it^2(u\partial_u-v\partial_v)\). In each quadrant use \(r=\tfrac12\log|uv|\), \(s=\tfrac12\log|u/v|\). The invariant volume is \(2e^{2r}dr\,ds\) and \(u\partial_u-v\partial_v=\partial_s\). A distributional solution of \(\partial_s\psi=0\) in \(L^2\) vanishes because \(s\) ranges over the real line. The axes have zero measure. This argument allows arbitrary entanglement with spectator degrees of freedom. By itself an empty kernel need not give a strictly positive spectral lower bound. Four adjacent constraints give the bound in (1).

## Three local commutators

Number the block \(0,1,2,3\). Use the readout \(w=((D\phi)_0,\ldots,(D\phi)_3)/t\) and the \(4\times4\) open-interval centered derivative \(D_0\) with entries \(+1\) above the diagonal and \(-1\) below it. Motion along the coordinate vector field \(E_iD\phi\) gives \(\dot w=t v_i w_i\), \(v_i=D_0e_i\). This identity is exact even when the outside scalar coordinates are correlated with the block. It follows by differentiating the four measured components. The halo of one lattice site is used in measuring \(w\). A length-four periodic lattice would alias an outside neighbor back into the block. The readout has rank four for all lengths under consideration since \(\det D_0=1\).

Write \(L_i=v_ie_i^t\). The induced real matrix for \([E_iD,E_{i+1}D]\) on \(w\) is \(t^2 J_i\), \(J_i=[L_i,L_{i+1}]\). In coordinates \(w=(a,b,c,d)\), the three actions are
\[
 J_0w=(a,-b,-a,0),\qquad J_1w=(c,b,-c,-b),\qquad J_2w=(0,d,c,-d).
\]
Use the minors \(m_i^{kl}=w_k(J_iw)_l-w_l(J_iw)_k\). Direct substitution gives four polynomial identities,
\[
 m_0^{02}+m_2^{02}=-a^2,\quad m_0^{13}+m_1^{13}=-b^2,\quad
 m_1^{02}+m_2^{02}=-c^2,\quad m_0^{13}+m_2^{13}=-d^2 .
\]
Each minor occurs at most twice. With the Euclidean norm on component pairs \(k<l\), this yields
\[
 \sum_{i=0}^2 \|w\wedge J_iw\|^2\ge\tfrac14\sum_{k=0}^3 w_k^4
 \ge\tfrac1{16}\|w\|^4 .                                                \tag{2}
\]
In particular these three current commutators have no common real invariant line.

## Bounded witnesses for all normalized states

Each \(J_i\) has eigenvalues \(+1,-1,0\). Its three spectral projectors are
\[
 P_+=v_{i+1}e_i^t,\qquad P_-=-v_i e_{i+1}^t,\qquad P_0=I-P_+-P_-.
\]
Set \(M_i=\sum_{\lambda}P_\lambda^tP_\lambda\). Then \(J_i\) is self-adjoint for this metric, and \(I/3\le M_i\le4I\). For the lower bound use \(\sum P_\lambda=I\) and Cauchy–Schwarz. For the upper bound the two nonzero spectral components have total squared norm at most \(2(w_i^2+w_{i+1}^2)\). The zero component deletes coordinates \(i,i+1\) and optionally adds each deleted coordinate to a distinct neighbor, so \(\|P_0w\|^2\le2\|w\|^2\).

Use the real multiplication operator \(F_i(w)=\langle w,J_iw\rangle_{M_i}/\|w\|_{M_i}^2\), with any value at the null set \(w=0\). For \(X_J F(w)=(Jw)\cdot\nabla_w F(w)\), differentiation of the Rayleigh quotient gives
\[
 \|F_i\|_\infty\le1,\qquad
 X_{J_i}F_i=2\min_s\frac{\|(J_i-s)w\|_{M_i}^2}{\|w\|_{M_i}^2}
 \ge \frac16\frac{\|w\wedge J_iw\|^2}{\|w\|^4}.
\]
By (2), \(\sum_{i=0}^2 X_{J_i}F_i\ge1/96\) pointwise almost everywhere. The other derivatives are bounded too. Differentiating along \(L_k w\), using the variance of a variable with spectrum in \([-1,1]\) and \(\|L_k\|\le\sqrt2\), gives
\[
 |X_{L_k}F_i|\le2\sqrt{12}\,\|L_k\|\le2\sqrt{24}.
\]
This is the point at which the size of the matter coordinates drops out. The multipliers preserve the current graph domains. Indeed the complete linear flows send \(w\) to an invertible linear transform of \(w\), and along these flows the bounded derivatives above give the multiplication commutators by differentiation in \(L^2\). The weak calculation can first be done for compactly supported smooth states, then closed in the common row form norm. At finite spin the \(b_i\) are bounded. Cutoff and mollification give a common first-order graph core for these finitely many linear-coefficient currents.

## The lower bound and permissible subtractions

Write \(e_i=\|A_i\psi\|\), \(\delta=\delta_I\). The upper bound on the self-commutator gives \(\|A_k^\dagger\psi\|^2\le e_k^2+C_*\). Since \([j_k,F_i]\) is bounded by \(2\sqrt{24}|t|\), each test satisfies
\[
 \|A_k^\dagger F_i\psi\|\le
       \sqrt{\delta^2+C_*}+2\sqrt{24}|\eta t|.
\]
The imaginary part of \(\langle F_i\psi,G([E_iD,E_{i+1}D])\psi\rangle\) has magnitude \(t^2\langle X_{J_i}F_i\rangle/2\), by integration by parts. Equivalently use the real part of the corresponding shifted row commutator. Move each of its two left factors onto \(F_i\psi\) and sum over the three pairs. This gives
\[
 \frac{\eta^2t^2}{192}\le
 \big[\sqrt{\delta^2+C_*}+2\sqrt{24}|\eta t|\big](e_0+2e_1+2e_2+e_3)
 \le 4\big[\sqrt{\delta^2+C_*}+2\sqrt{24}|\eta t|\big]\delta .
\]
The cases \(\delta\le1\) and \(\delta>1\) give (1).

The argument also tests a source with its spatial mean removed. On a box with a second parallel scalar line, take mean-zero smearing profiles \(f_i=e_i-e_z\), using the same spectator site \(z\) on that line for each of the four tests. Its bare current commutes with all four currents on the first line and all \(F_i\). Therefore the three commutators, angular derivatives and proof above persist with \(b_{f_i}\) and their fixed upper self-commutator bound. To retain an extensive bound, pair each active block with a distinct spectator site of another line, for example by a cyclic permutation of the lines followed by choosing the first site of the corresponding block. The sum of all squared difference errors is at most ten times the sum of the original squared row errors. This covers removal of a global mean while retaining the indicated zero-mean profiles.

Subtracting a scalar multiple of the identity from a current, including its vacuum expectation, preserves every commutator and every bound used here. Wick ordering the composite \(j_i^2\) inside the expanded Hamiltonian can add nonconstant quadratic counterterms; the resulting Hamiltonian requires a new stability and constraint analysis. A state-independent subtraction from the total Hamiltonian can change its absolute ground energy. Its eigenvectors and the lower bound on their original row errors are unchanged. This calculation leaves excitation energies relative to an interacting ground undetermined. A model with a non-Abelian geometric constraint or matter-dependent spin rows changes the commutator tested above.

[Reproducible row calculation](scripts/tensor_spatial_current_row_floor.py) tests the polynomial identities on a basis and all pairwise sums of basis vectors, which fixes every quadratic coefficient. It also verifies the exact four-site readout on rings of lengths 5, 6, 7 and 11. A separate example uses five two-level spin sites, one cyclic difference of lowerers per site, and a scalar occupation cutoff with every outgoing state retained. At \(\eta t=1\) the minimum total squared row errors are \(2.500000000\) through matter degree one and \(1.627487219\) through degree three. These finite variational values complement the analytic bound on the complete scalar Hilbert space.

Weakening the coupling as the inverse square root of spin capacity instead gives a calculable interaction proportional to a squared commutator for finite quantum registers. [Weak-coupling Hamiltonian](QUANTUM_GAUSS_CURVATURE.md)
