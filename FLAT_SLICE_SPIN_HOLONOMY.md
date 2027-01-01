# A spin probe of two independent bends of a flat spacetime slice

A three-spin ground doublet measures the signed intrinsic curvature of a bent slice of Minkowski space, to leading order about its rest normal. Two oscillator modes give a positive ground doublet that measures the same connection at every tilt. With ordinary spatial hopping the mobile oscillator acquires a positive energy shift even on an intrinsically Euclidean slice. A nearest-neighbor transport constructed from the commutator of its own clock Hamiltonians removes that shift exactly. These probes use externally given timelike normals. This leaves the evolution of the normals, independently propagating geometry, and the gravitational constraint on matter to be derived. [What a flat embedding can reproduce](EMBEDDING_VERSUS_GRAVITY.md)

## The signed observable

Use a spacelike graph \(X(x)=(f(x),x)\) in Minkowski space. At \(\nabla f=0\) its metric is Euclidean and its extrinsic curvature is \(K_{ij}=\partial_i\partial_j f\) up to the overall normal convention. Its normal has spatial part \(p=\nabla f/\sqrt{1-|\nabla f|^2}\). Parallel transport of a tangent vector is the tangential projection of its ambient derivative. The tangent fiber at each point is the same three-plane perpendicular to the future normal \(n=(\sqrt{1+p^2},p)\) as the tangent fiber of the unit hyperboloid at \(n\). Thus the spatial connection is the pullback of the hyperbolic normal connection, including at critical points of the map to normals. The Gauss equation gives \(R=\mathrm{tr}(K^2)-(\mathrm{tr}K)^2\). A rank-one bend has zero scalar curvature. Bends with two principal curvatures of equal magnitudes can give opposite signs. [Wigner rotation and hyperbolic normal space](https://arxiv.org/abs/gr-qc/0501070)

In the canonical boost frame \(B=\exp[\chi\hat n\cdot\sigma/2]\), \(p=\sinh\chi\,\hat n\), the compact component of \(B^{-1}dB\) is
\[
 {\cal A}=-\frac i2(\cosh\chi-1)\,\sigma\cdot(\hat n\times d\hat n).
\]
In particular \({\cal F}_{ij}(p=0)=-i\epsilon_{ijk}\sigma_k/2\) in normal-momentum coordinates. Given physical qubit axes, its traceless holonomy resolves the sign of a plane's curvature. The scalar trace of that holonomy alone loses its leading signed part.

## A finite three-spin measurement and a sharp cost

Use \(H_0=(S_1+S_2)\cdot S_3-0.8 S_1\cdot S_2\) in exchange units. The pair \(12\) is a triplet in the ground doublet \(P\) and excited quartet \(Q\). Their gap is \(\Delta=3/2\). The other doublet has energy above the quartet and is uncoupled by \(S_3\). For \(D_i=QS_{3i}P\), angular momentum addition gives \(PS_{3i}P=-J_i/3\) with \(J_i=\sigma_i/2\). Consequently
\[
 D_i^\dagger D_j=\tfrac29\delta_{ij}I-\tfrac i9\epsilon_{ijk}\sigma_k,\qquad
 D_i+D_i^\dagger=[H_0,[H_0,S_{3i}]]/\Delta^2 .
\]
The latter formula implements the vector using local spin matrices. Let \(V_i=3D_i/\sqrt2\). Use the affine probe \(H_0-\Delta\,p_i(V_i+V_i^\dagger)/\sqrt2\). Addition of a common constant makes this finite-dimensional Hamiltonian positive throughout any bounded control interval. Its ground remains twofold degenerate. To first order its tilt derivative into the quartet is \(V_i/\sqrt2\), so its exact ground curvature at rest is the displayed \({\cal F}_{ij}\). The relative drive strength is a calibration. In particular the finite-tilt profile produced by this affine three-spin coupling differs from the hyperbolic profile.

This mechanism has an optimal cost. For any smooth rotationally covariant positive-Hilbert-space ground projector \(P(p)\) carrying one spin-half doublet at the origin, use an isometry \(W\) onto it and define
\[
 T_{ij}=W^\dagger(\partial_iP)(\partial_jP)W
       =g\delta_{ij}I+i b\epsilon_{ijk}\sigma_k .
\]
The form is fixed by rotations and Hermiticity. The full Gram matrix is positive. Its eigenvalues on \(1\otimes\tfrac12\) are \(g+2b\) on the doublet and \(g-b\) on the quartet. Indeed the two invariant projections are \(\sigma_i\sigma_j/3\) and its complement. The curvature is \(T_{ij}-T_{ji}\), so the required sign and normalization impose \(b=-1/4\) and \(g\ge1/2\). The three-spin probe attains equality. Its ordinary survival loss under a small normal change is \(1-\mathrm{tr}(P(p)P(p+dp))/2=g|dp|^2+o(|dp|^2)\) at rest. Multiplying such losses on an intrinsically flat bent slice can yield a positive cost even when the oriented curvature is zero.

Finite spin limits the usable tilt range. In a rotation-equivariant identification of physical spin at \(\hat n=e_z\), write \(W^\dagger J_+ W=z\sigma_+\). The projected magnetic states have magnetic indices \(\pm1/2\), so \(|z|\le j_{\max}+1/2\) by the raising matrix element in every available physical spin. Matching transverse rotations in the canonical boost frame requires \(z=\cosh\chi\). Equivalently the angular curvature contains \(i(1-|z|^2)\sigma_z/2\). Thus a fixed spin cap cannot implement arbitrarily large canonical boosts. A graph doublet with components \(\cos\theta\) in \(P\) and \(\sin\theta\,\hat n_i V_i\) in \(Q\) gives the desired connection if its mixing is chosen as \(\sin^2\theta=\cosh\chi-1\) on \(1\le\cosh\chi<2\). This last profile is an optional engineered choice.

## A positive Hamiltonian affine in the entire normal

Use onsite bosons \(c=(a,b)^t\), occupation \(N=c^\dagger c\), and
\[
 E=(N+1)/2,\quad J_i=c^\dagger\sigma_i c/2,\quad
 F_i=\tfrac12\sum_{jk}c_j^\dagger(\sigma_i i\sigma_y)_{jk}c_k^\dagger,\quad
 K_i=(F_i+F_i^\dagger)/2,\quad V_i=i(F_i-F_i^\dagger)/2 .
\]
The oscillator commutators on the finite-particle core give
\[
 [K_i,K_j]=-i\epsilon_{ijk}J_k,\qquad -i[K_i,E]=V_i,\qquad
 -i[K_i,V_j]=\delta_{ij}E .
\]
The squeezes \(U=\exp(-i\chi\hat n\cdot K)\) exist as ordinary finite-mode Bogoliubov unitaries. For \(\Lambda>1/2\) take
\[
 h(n)=n^0E+\mathbf p\cdot V+\Lambda {\bf1}_{N\ {\rm even}}
     =U\big(E+\Lambda {\bf1}_{N\ {\rm even}}\big)U^\dagger .
\]
The spectrum is positive, its lowest energy is 1, and the ground is the transported one-boson doublet. The gap is \(\min(1,\Lambda-1/2)\) at every tilt. The parity cost is an input that puts the spin-half sector at the physical ground. The self-adjoint operator can be defined by this unitary conjugation. Equalities of the quadratic oscillator expressions hold there on their natural domains.

In the rest doublet \(PK_iP=0\) and \(PJ_iP=\sigma_i/2\). Compressing \(U^\dagger dU\) retains exactly the compact part of the canonical boost connection for all \(n\). Boosting the rest doublet accesses only the spin-three-halves sector at first order, and attains the lower bound \(g=1/2\). For a boost along \(z\) the probabilities at \(N=2r+1\) are \((r+1)(1-z)^2z^r\), \(z=\tanh^2(\chi/2)\). This follows by expanding a squeezed one-boson state, or substituting into the tridiagonal energy recurrence with off-diagonal magnitude \(\tfrac12\sinh\chi\sqrt{(r+1)(r+2)}\). The same physical doublet gives \(\langle J_+\rangle_{+,-}=\sum_r (r+1)\Pr(r)=\cosh\chi\). The normal response follows from a fixed oscillator Hamiltonian for all tilts. The model uses an unbounded onsite tower and an external physical normal.

## Mobile probe on an intrinsically Euclidean slice

Consider a second measurement with hopping stiffness \(t>0\), spacing \(a\), and physical onsite Hamiltonian \(\Gamma[h(n)-1]\). The carrier hops between neighboring sites with identity on its internal oscillators. A developable slice admits proper arclength coordinate \(s\) with ambient tangent \((\sinh\kappa s,\cosh\kappa s,0,0)\) and two straight transverse directions. Its intrinsic metric is exactly Euclidean and its only principal curvature is \(\kappa\). Normals are related by collinear boosts. On the infinite lattice the unitary change to the onsite rest frames makes the zero-comoving-momentum fiber exactly
\[
 H(0)=\Gamma[h(1,0)-1]+\frac{2t}{a^2}[1-\cos(a\kappa K)].
\]
Here \(K\) is the axial boost. The constant transverse directions make no contribution in this fiber. The return amplitude in the ground doublet is \(P\exp(-ixK)P=\mathrm{sech}^2(x/2)P\) by the zero-pair component of the preceding explicit distribution in the continuous real phase. Consequently the scalar compressed energy is \(\varepsilon=2t\tanh^2(a\kappa/2)/a^2\) and \(\|K^2P\|=1\) from the fourth derivative of the return. Put \(\delta=\Gamma\min(1,\Lambda-1/2)\). The kinetic term is positive, its off-diagonal block has norm at most \(t\kappa^2\), and the excited compression of the full Hamiltonian is at least \(\delta\). Resolving that compression below the gap gives, when \(\varepsilon<\delta\),
\[
 \varepsilon-\frac{t^2\kappa^4}{\delta-\varepsilon}
 \ \leq\inf\operatorname{spec}H(0)\leq\varepsilon .
\]
Thus the genuine finite-gap mobile probe detects \(+t\kappa^2/2\) to leading order as \(a|\kappa|\to0\) and \(t\kappa^2/\delta\to0\). A scalar coupling proportional to intrinsic \(R\) vanishes in this example. This observable concerns the specified stationary hopping Hamiltonian. A spacetime matter observer can have additional clock or shift couplings.

## A nearest-neighbor transport from the clock commutator

There is a local alternative that uses the same internal Hamiltonians. For neighboring controls let \(s=-n_x\cdot n_y=\cosh\chi\), using the Minkowski product. Define
\[
 L_{yx}=\exp\!\left(\frac{\chi}{\sinh\chi}[h(n_y),h(n_x)]\right)
\]
with the continuous coefficient 1 at coincidence. Both controls act on the internal space of the **same mobile carrier**. Operators acting at disjoint sites in a tensor product would commute. The commutator is a skew quadratic Lie generator, exponentiated in the oscillator representation. In the rest frame of \(n_x\) it is \(-i\sinh\chi K_{\hat n}\). Covariance gives the corresponding normal-plane boost in any frame. Hence \(L_{yx}h(n_x)L_{yx}^\dagger=h(n_y)\). Acting along the geodesic between the normals gives parallel transport because \(PK_{\hat n}P=0\) in its initial rest frame. Equivalently, the polar factor of the overlap between the two ground frames gives the same spin transport. The positive norm factor in that overlap is \(\mathrm{sech}^2(\chi/2)\).

Replace the hopping quadratic form by \(t\sum_{xy}\|\psi_y-L_{yx}\psi_x\|^2/a^2\), with bonds counted once. The ground-doublet bundle and its orthogonal complement are exactly invariant even at finite onsite gap. On the developable slice the link cancels the moving frames and the zero-momentum energy is exactly zero. On a general smooth slice its spin holonomy tends to the signed intrinsic curvature. The gain \(\chi/\sinh\chi=1+O(\chi^2)\) tends to unity on close normals.

If a proper Lorentz transporter depends only on an ordered pair of future normals, carries the first to the second, respects parity and Lorentz covariance, and tends continuously to the identity at coincidence, this normal-plane boost is unique. For a distinct pair, the stabilizing rotations form \(SO(2)\). The difference from the boost lies in the initial little group and commutes with that \(SO(2)\), hence is a rotation around the relative spatial direction. Parity reverses that polar direction and leaves rotations axial, so its twist would have to be zero or a half-turn. Continuity from coincidence chooses zero. Independent frame rods or curvature-bearing links are additional data outside this comparison. Lorentz covariance of the normal family and the physical choice to implement this transport in the hopping remain dynamical assumptions.

The executable checks all eight physical three-spin states and obtains the curvature from polar factors of ground-state overlaps around all three coordinate faces. It differentiates the induced spatial metric separately. For oblique principal bends \((0.7,0.9,0)\) and \((0.7,-0.9,0)\) it obtains \(-1.2598469\) and \(+1.2598469\) at spacing \(0.02\), against the intrinsic values \(\mp1.26\). It also checks the oscillator algebra on a finite-particle core, the large-tilt doublet through \(\cosh\chi=10\), noncollinear commutator transport, and the finite-gap mobility bound. [Reproducible tests](scripts/tensor_flat_slice_spin_holonomy.py)

A separate lattice Hamiltonian aligns the normals without putting them into its couplings. Its full product-ground classification explains which extra vacua prevent this from selecting just a physical spacetime frame. [Autonomous normal alignment](AUTONOMOUS_NORMAL_ALIGNMENT.md)
