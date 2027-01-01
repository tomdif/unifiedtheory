# Exact relational hopping with a quantum adjacency register

A physical Hamiltonian can propagate a wave at the full input hopping rate under exact simultaneous relabeling constraints. The adjacency must travel with the matter and its spatial reference. The graph symmetries determine how many physical waves remain. The earlier fixed-link clock gives the complementary case in which the adjacency stays pinned to external hardware. The use of pair registers for a quantum graph and for edge-controlled matter hopping also appears in earlier work. [Fixed-link comparison](TWO_BOUNDARY_EXCHANGE_CLOCK.md) · [Konopka, Markopoulou and Severini](https://doi.org/10.1103/PhysRevD.77.104029) · [Hamma et al.](https://doi.org/10.1103/PhysRevD.81.104032)

## Exact physical dynamics and multiplicities

Let \(G=S_n\) permute the \(n\) microscopic vertices, write \(U(g)\) for its action on the target Hilbert space \(V\), and choose a base adjacency with its marker configuration \(A\). The reference basis consists of the distinct configurations in the orbit \(G/H\), with \(H={\rm Stab}(A)\). Impose the positive simultaneous-relabeling penalties \(I-U(s)\otimes L(s)\) for any generating set of elementary transpositions \(s\). Here \(L\) acts by left translation on \(G/H\). At zero energy, every coefficient is determined by its value at the base configuration. The resulting isometry from the \(H\)-invariant data is

\[
 W\psi=\frac{1}{\sqrt{|G/H|}}\sum_{gH} U(g)\psi\otimes|gA\rangle,\qquad
 \psi\in V^H.
\]

It is well-defined because replacing \(g\) by \(gh\) leaves \(U(g)\psi\) unchanged. Conversely, invariance under the stabilizer forces the base coefficient to belong to \(V^H\). Thus the exact dimension is \(|H|^{-1}\sum_{h\in H}{\rm tr}\,U(h)\). An arbitrary superposition of distinct graph isomorphism classes gives a direct sum of these spaces when the geometry sectors are included. With ordinary registers indexed by all graph-label pairs and all possible tag arrangements, an alignment or sector condition is needed to select a particular relative graph.

Let \(h_{ij}\) denote any transported matter bond, \(U(g)h_{ij}U(g)^\dagger=h_{g(i)g(j)}\), and let \(\widehat A_{ij}\) be the edge occupation operator. The static-graph Hamiltonian is

\[
 {\cal H}=\sum_{i<j}h_{ij}\otimes\widehat A_{ij},\qquad
 H_A=\sum_{i<j} A_{ij}h_{ij}.
\]

On configuration \(gA\) the block is exactly \(U(g)H_AU(g)^\dagger\). This gives \({\cal H}W=WH_A\) and \(e^{-it{\cal H}}W=We^{-itH_A}\) at every time. There is no amplitude outside the physical sector. For unbounded oscillator bonds the identities follow on the joint operator domain by finite direct sum of the unitarily equivalent blocks. Finite comparison strengths suffice for these exact identities since \({\cal H}\) commutes with simultaneous relabeling.

On the simple undirected \(n\)-cycle, \(n\ge 3\), a single site defect transforms in the position representation. The unmarked stabilizer is dihedral. Its invariants consist of the constant mode. Marking just one vertex leaves reflection about it, with \(\lfloor n/2\rfloor+1\) position orbits and standing cosine waves. Marking the ordered endpoints of one edge fixes the entire ring and leaves every one of the \(n\) modes. A spectator polarization multiplies each dimension by its own dimension. These counts concern single defects. For many defects even the unmarked ring can carry relative correlations.

For positive exchange \(h_{ij}=J(I-P_{ij})\) the single-defect dispersion on the fully marked ring is exactly \(2J(1-\cos k a)\). A harmonic target with local energy \(\sum_i p_i^2/2 + c^2\sum_{\langle ij\rangle}(q_i-q_j)^2/(2a^2)\) instead has the exact frequencies \(2c|\sin(ka/2)|/a\), after fixing the center-of-mass mode if a normalizable vacuum is required. Both spectra are transported without rate renormalization. Internal tensor labels or a pre-existing transverse subspace transfer when the accompanying background structures and projectors transform covariantly. A graviton dispersion, transverse constraint and nonlinear metric interaction still need a microscopic origin in the target or graph dynamics.

## A positive finite selector for a connected ring

There is an explicit ground-sector implementation of the marked directed ring. Give each vertex a clock label \(m_i\in\mathbb Z_n\) and each ordered pair a binary occupation \(b_{ij}\). Penalize deviations of every in-degree and out-degree from one using their squares. Add the nonnegative potential

\[
 \sum_{i\ne j} b_{ij}\,{\bf1}_{\,m_j\ne m_i+1\pmod n}.
\]

At zero energy the occupied directed edges give a union of cycles. Following any one of these cycles increments the label by one at each step, so its length must be a positive multiple of \(n\). The graph has exactly \(n\) vertices. Thus there is a single cycle and each label occurs exactly once. Conversely every placement of the \(n\) distinct labels determines a unique such adjacency and has zero energy. The \(n!\) zero configurations form a free orbit under simultaneous relabeling. All comparisons preserve this diagonal potential, and taking the common positive ground then gives precisely the encoded matter space above. A target Hamiltonian controlled on occupied edges commutes with the graph selector. If a combined Hamiltonian must have its *entire* ground inside the selected sector, its energy on competing sectors must also be bounded or offset. A positive normalized exchange target has a common zero fully polarized state.

This supplies an exact finite connectivity check through the chosen label increment rule. It encodes an order-\(n\) cycle and costs \(\lceil\log_2 n\rceil\) bits per vertex for the labels. A uniform lattice dimensionality or topology emerging without this input would require a distinct selection argument. Global shifts of the clock labels were treated as physical changes of the reference. Gauging those shifts as well restores a translation stabilizer and removes the freely marked absolute momentum of a single defect.

## Physical locality of the implementation

All candidate pairs appear in the microscopic graph Hamiltonian, although only bounded degree-many bonds per site act within a selected sparse configuration. An edge-qubit realization uses \(O(n^2)\) qubits. A generating transposition of vertices simultaneously exchanges their matter, their marks and \(n-2\) pairs of incident undirected edge registers. A fixed-layout device must pay for these operations or supply a routing architecture. If a prescribed tagged edge is usable only when it also lies in a fixed physical wiring graph \(F\), its allowed fraction on the permutation orbit of a fully marked graph is \(2|F|/[n(n-1)]\). In fact the entire one-particle hopping Laplacian compresses to this fraction of \(H_A\) when each occupied edge is intersected with \(F\), by linearity of the group average.

The physical subspace can be exactly invariant even with slow preparation. Take the generators of the comparison penalty on a fixed hardware ring and restrict to a permutation-invariant matter state. In the free graph orbit, functions \(F(g)=f(g(0))\) of the position of one mark carry an exact copy of the ordinary hardware-ring position representation. Thus \(\Gamma\sum_{\langle ij\rangle}(I-L((ij)))\) has nonzero energy \(2\Gamma(1-\cos(2\pi/n))\) in this sector. The comparison gap is at most \(4\pi^2\Gamma/n^2\), even though the graph-controlled Hamiltonian has full-rate exact dynamics inside its kernel. This concerns preparation or robustness under perturbations coupling outside the kernel.

There is also a direct dynamical distinction on fixed hardware. For a bounded-degree selected graph the one-particle nearest-neighbor matrix has \(\|H_A\|\le2Jd\). In a labeling where a graph edge connects two very distant hardware sites \(i,j\), its amplitude has derivative \(-i(H_{gA})_{ji}\) of magnitude \(J\) at zero time, with error after a short interval bounded by \(t^2\|H_A\|^2/2\). For strictly range-limited physical hopping on a frozen graph background the derivative across those sites is zero. It cannot realize the same unrestricted branch dynamics for every placement. This comparison assumes identifiable hardware positions and no initially encoded nonlocal measurement or relaying protocol. Locality measured by the *selected graph* yields bounded propagation along that graph. Exact encoded dynamics on one orbit alone does not determine a fixed-layout implementation.

## What noncommuting local exchange clocks do to the wave

On a connected clock-configuration graph give each oriented edge \(a\to b\) a data unitary \(U_{ba}\), with its adjoint on the reverse edge. The positive history quadratic form is \(\sum_{a\to b}\|\psi_b-U_{ba}\psi_a\|^2\), counting each unoriented edge once. A root value determines all coefficients along a spanning tree. Every remaining edge requires its associated loop unitary to fix the root value. Consequently the dimension equals the dimension of the common fixed space of the loop transports in the already encoded target. An overall phase also matters for a square-norm constraint; a scalar loop phase contributes a twist unless a compensating clock phase is physically supplied.

For an elementary clock square advance two neighboring *relative* ring bonds by \(U=\exp(-i\theta P_{12})\) and \(V=\exp(-i\theta P_{23})\), where the indices are the physical marks. The fully marked adjacency permits both data gates with unit strength. On three single-defect positions, the two transpositions fix the uniform vector and act as \(2\times 2\) Pauli reflections on the remaining plane. Their unit Bloch axes have inner product \(-1/2\), since their product is a three-cycle with trace \(-1\) on the plane. Direct multiplication gives the commutator loop eigenvalues \(e^{\pm i\gamma}\) there, with

\[
  \cos\gamma=1-\tfrac32\sin^4\theta .
\]

For every \(\theta\notin\pi\mathbb Z\) the remaining root data have dimension \(n-2\) and exactly equal amplitudes on those three positions. Taking all overlapping neighbor squares forces a one-particle wave to be spatially constant. Spectator polarizations are preserved. This is an obstruction to independent flat histories for overlapping finite exchange gates. Commuting gates on separated links are compatible.

The positive square history resolves the size of the violation at finite strength. Transport to a common frame on a spanning tree turns the two affected channels into four-site rings with boundary twists \(\pm\gamma\). Their ground eigenvalue for the stated unnormalized form is
\[
  2-2\cos(\gamma/4)=3\theta^4/16+O(\theta^6).
\]
At a full swap \(\theta=\pi/2\) this is \(2-\sqrt3\). The exact kernel remains smaller at arbitrarily small nonzero pulse angle, while the soft penalty on the lost modes tends to zero.

A pure simultaneous relabeling is the identity in the constrained data and produces no such loss. For relative gates a flat square can be built explicitly by letting the upper \(U\)-edge depend on the other clock reading, \(U'=VUV^\dagger\), so \(U'V=VU\) on all states. At full swaps the upper edge acts on labels 1 and 3. Repeating the conjugation through adjacent swaps can produce endpoints arbitrarily far apart in the original ring. Covariant transport or a deformation algebra with nontrivial spatial action can therefore change the flat-history test. Its locality and its consistency have to be checked in the physical reference being used.

## Reproduction

The executable enumerates all graph placements and the three stabilizers on six vertices, all zero-cost marked cycles on five vertices, and the full six-position data on a four-corner quantum clock. It independently builds and diagonalizes the clock incidence matrix. At six sites the retained wave dimensions are \(1,4,6\) and intertwining error vanishes to machine precision. The finite square at \(\theta=\pi/2\) gives soft energy \(0.267949192\). [Executable verification](scripts/tensor_covariant_adjacency_clock.py)
