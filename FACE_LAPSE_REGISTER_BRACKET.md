# Varying the lapse of overlapping face registers

A signed energy shift at constant lapse leaves a measurable coefficient undetermined. Dropping the coframe divergence makes the bracket of two lapse generators vanish on a flat coframe with arbitrary spatially varying momentum. There is also a separate finite-dimensional obstruction when neighboring quantum detectors share a momentum or a coframe. Both effects admit explicit calculations. [Face variables and the single-detector ground energy](FACE_CONSTITUTIVE_DEFECTS.md)

## The off-shell bracket in coarea variables

Work on a periodic slice, or take compactly supported smearings. Use an invertible oriented coframe \(e\), coarea \(b=v e^{-T}\), \(v=\sqrt{\det b}\), \(u_a^i=b_a^i/v\), canonical momentum \(\Pi\), and \(J=b^T\Pi/v\). Evaluate at the rotational Gauss surface \(J=J^T\). The scalar and spatial momentum constraints can take arbitrary values. Keep the spatial flat spin connection in parallel gauge. Write \(Y=J-(\operatorname{tr}J)I\), \(K[N]=\int Nv(\|J\|^2-(\operatorname{tr}J)^2)/2\), and \(D[\beta]=\int \Pi:\mathcal L_\beta b\). Here \(b\) is a vector density of weight one. Let \(T\) be the torsion scalar, \(V\) its contracted torsion vector, and
\[
 H_\eta[N]=K[N]+\tfrac12\int NvT+\eta F[N],
 \qquad F[N]=\int v V^i\partial_iN,\qquad
 vV^i=-u_a^i\partial_j b_a^j .
\]
The teleparallel curvature identity and integration by parts make \(H_1\) precisely the ADM generator for the metric variables, with its usual hypersurface bracket. This comparison uses the ADM kinetic normalization fixed above. [Teleparallel Hamiltonian](https://arxiv.org/abs/gr-qc/0002059) · [Canonical gravity](https://arxiv.org/abs/gr-qc/0405109)

For \(w_i=N\partial_i M-M\partial_iN\), set
\[
 A^i=\left(u_c^iY_{ca}-\tfrac12\operatorname{tr}Y\,u_a^i\right)\partial_j b_a^j
       +u_a^i\partial_j(b_c^jY_{ca}).
\]
The canonical bracket, evaluated on the rotational Gauss surface, is
\[
 \boxed{\{H_\eta[N],H_\eta[M]\}
   =D[q^{-1}w]+(\eta-1)\int w_i A^i .}
\]
Indeed \(\delta_N b=\{b,K[N]\}=N bY\) gives
\[
 \delta_N(vV^i)=-NA^i-(\partial_jN)u_a^i b_c^jY_{ca}.
\]
The last coefficient is symmetric in \(i,j\) and cancels between the two lapses. The potentials have zero mutual Poisson brackets. Thus the change from \(H_1\) is the displayed term. For \(\eta\ne1\) this statement uses the canonical extension in face variables. The individual torsion terms with a fixed parallel frame need not descend separately to the quotient by internal rotations.

At \(b=I\), \(Y=-2\pi\) for metric momentum \(\pi\). Then \(A^i=-2\partial_j\pi^{ji}\), which is exactly the momentum-constraint density. The resulting bracket equals \(\eta D[w]\). With period \(2\pi\), \(N=1\), \(M=2+\cos x\), and only \(\pi^{xx}=\cos x\) nonzero, the spatial mean of \(D[w]\) is \(-1\). This fixes \(\eta=1\) even using only positive test lapses. Nonlinear coframes require the full expression for \(A\).

## Finite-gap failure for two neighboring quantum detectors

On a finite slow Hilbert space, form a column \(X\) of local controls. Set \(U_X\psi=(\sqrt\Delta\psi,-X\psi)\) and \(h(X)=\Delta I-U_XU_X^\dagger\). The isometry \(w_X=U_X(\Delta I+X^\dagger X)^{-1/2}\) transfers \(-X^\dagger X\) onto the graph subspace. The energy on its orthogonal complement is \(\Delta I\).

Give neighbors distinct detector flags and a shared slow space. On the intersection of their graph subspaces the component with one excitation in each flag must equal both \(X_iY_j\psi_{00}/\Delta\) and \(Y_jX_i\psi_{00}/\Delta\). Every component is determined by \(\psi_{00}\), so an injective commutator excludes a common graph state. This occurs for the one-control qubit example \(X=\sigma_x,Y=\sigma_z\). Each isolated ground energy is \(-1\). For positive lapses \(n,m\) the ground of the actual sum exceeds \(-n-m\) by
\[
 \frac{\Delta+1}{2}\left(n+m-\sqrt{(n+m)^2-4nm(1-k)}\right),\quad
 k=\frac{1+\sqrt{1-16c^4s^4}}2,\quad
 c^2=\frac\Delta{\Delta+1},\quad s^2=\frac1{\Delta+1}.
\]
In fact \(h_i=-I+(\Delta+1)(1-P_i)\) with \(P_i=w_i w_i^\dagger\). In the first graph subspace, the matrix of the second projection, resolved on its blank and excited flags, has diagonal blocks \(c^2I,s^2I\) and off-diagonal blocks \(-cs(c^2-s^2)\sigma_z\). Its largest eigenvalue is \(k\). Diagonalizing the corresponding pair of projections gives the formula. The excess is \(4nm/[(n+m)\Delta]+O(\Delta^{-2})\) at fixed positive \(n,m\), which depends nonlinearly on their ratio. A subtraction linear in lapse cannot remove it for every pair. For \(X=I+\sigma_x,Y=I+\sigma_z\) even the intended signed-energy commutator is nonzero, while the undressed commutator compressed on the two blank flags is zero.

## A finite-range register reproducing the prescribed bracket

At a fixed bounded regulator, extend each graph isometry to a local unitary \(u_x\) taking the blank to \(w_{X_x}\). The direct rotation of a graph supplies such a unitary. Color the overlapping fixed-radius stencils so that same-color gates are disjoint. A bounded-degree lattice needs a bounded number of colors. Apply all the gates once, in color order, to form \(U\). For \(W=U|\mathrm{all\ blank}\rangle\) replace the local terms by
\[
 \bar h_x=Uu_x^\dagger h(X_x)u_xU^\dagger .
\]
The depth bound makes the resulting interactions finite range. Every \(\bar h_x\) preserves \(W\)'s image. Additional slow-space terms must also be conjugated by \(U\).

The same graph interactions can produce the oriented lapse-gradient current. Let the three vector entries of \(X\) be \(X_a=\sqrt v V_a\), with the remaining entries reserved for the scalar corrections. Define \((C_i)_a=\sqrt v\,u_a^i\) on the vector entries and zero elsewhere. For a fixed nonzero real offset \(s\), conjugate \(h(X\pm sC_i)\) by their respective local graph rotations to align both with a common blank. Their difference, divided by \(-4s\), gives on that blank
\[
 J_i=\tfrac12(X^\dagger C_i+C_i^\dagger X).
\]
The excited blocks cancel exactly. For commuting classical controls this measures \(vV^i\). After conjugating by \(U\), weight this operator by the discrete derivative of \(N\). Periodic summation by parts equivalently weights the negative backward divergence of this operator by site lapses, for a forward lapse derivative. This fixes a Hermitian ordering even when coframe and torsion controls fail to commute.

For any resulting prescribed ordered target on the regulated slow space one has
\[
 H[N]W=W H_{\rm target}[N],\qquad
 [H[N],H[M]]W=W[H_{\rm target}[N],H_{\rm target}[M]] .
\]
All graph rotations can be independent of \(N\), so this identity also applies under a time-dependent lapse. If \(N\) is promoted to a separate clock coordinate then its conjugate momentum commutes with \(U\). This is exact implementation of the target algebra on an invariant subspace. Obtaining an anomaly-free gravitational constraint algebra from the ordered target still requires a continuum argument. The normalization of the oriented gradient readout, the overlapping conjugations, and the treatment of lapse and shift as multipliers remain additional microscopic choices. Bounded circuit depth alone gives no uniform bound on generator norms as lattice spacing goes to zero.

There is a distinct dynamic response if one embeds \(N\) directly into the original static square completion. For a flat orientation and vanishing torsion and momentum controls at \(N=1\), the vector control at one cell is \(X(N)=-\sqrt{Nv}\,\nabla\log N/2\). The normalized real graph ground obeys
\[
 \|(1-P)\partial_s\Omega(1+s f)|_{s=0}\|^2=\frac{v|\nabla f|^2}{4\Delta}
\]
in the orthonormal frame. A cell-volume weight multiplies the numerator if incorporated into \(X^\dagger X\). The real gauge has zero Berry connection. The displayed term still measures leakage under lapse-momentum differentiation, and contributes if the clock has an ordinary kinetic energy. The scalar static contact from square completion leaves that derivative unchanged.

The checker diagonalizes the undressed overlapping pair, constructs both shifted graph matrices, compares the complete commutator on the joint subspace, and differentiates a normalized graph ground with respect to the lapse. It independently computes the classical bracket by complex-step variations of the torsion potential on general non-diagonal coframes with inhomogeneous off-shell momenta. The three errors for \(\eta=0,0.4,1\) are each below \(1.6\times10^{-7}\) on a \(48^3\) grid for the specified data. [Reproduce the checks](scripts/tensor_face_lapse_bracket.py)
