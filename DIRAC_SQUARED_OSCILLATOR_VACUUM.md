# A local oscillator realization of the static Dirac energy difference

One finite lattice Hamiltonian with positive-norm fermions and oscillators has ground energy equal to twice the [Dirac flavor contrast](DIRAC_POSITIVE_FLAVOR_CONTRAST.md). Its homogeneous continuum energy cancels while its static shear stiffness remains finite. The same microscopic modes produce a positive temporal shear inertia that diverges with the coordinate cutoff. [Finite-volume spectra and response calculation](scripts/tensor_dirac_squared_oscillators.py)

## A positive oscillator register with the required zero-point energy

Let \(D=D(q,N)\) be the Hermitian one-particle **energy** matrix of a finite gapped spatial Dirac lattice at fixed frame and positive static lapse. Write \(n\) for its complex dimension and define
\[
 D_{\mathbb R}=\begin{pmatrix}\operatorname{Re}D&-\operatorname{Im}D\\
 \operatorname{Im}D&\operatorname{Re}D\end{pmatrix}.
\]
This real symmetric matrix has each energy eigenvalue of \(D\) twice. Equip the \(2n\) real coordinates \(Q\) with canonical momenta \(P\) and commutator \([Q_j,P_k]=i\hbar\delta_{jk}\). For a fixed positive oscillator mass \(M\), put
\[
 H_B=\frac{P^TP}{2M}+\frac{M}{2\hbar^2}\|D_{\mathbb R}Q\|^2 .
\]
Each Dirac level \(e\) supplies two oscillators with angular frequency \(|e|/\hbar\). Their total ground energy is \(|e|\), and hence \(E_B=\operatorname{Tr}|D|\). The gap ensures a normalizable oscillator ground at finite volume. For four complex spinor components there are eight real coordinates and eight canonical momenta per site. These are auxiliary harmonic modes with internal indices. The construction assigns them no relativistic spinor-particle interpretation.

If \(D\) has finite hopping range \(r\), each square \(\|(D_{\mathbb R}Q)_x\|^2\) involves only the radius-\(r\) neighborhood of \(x\), and the stiffness itself has range at most \(2r\). No matrix absolute value or square root is built into the local couplings. The absolute value appears when diagonalizing the oscillators. For the number-conserving Fock Hamiltonian with the empty-state energy taken as zero, one Dirac flavor has ground energy
\[
 E_F(D)=\sum_{e<0}e=\tfrac12(\operatorname{Tr}D-\operatorname{Tr}|D|).
\]
In the tested Dirac models the Clifford on-site term is traceless and the spatial differences have no diagonal hopping entry. Thus \(\operatorname{Tr}D=0\), including on the inhomogeneous test backgrounds. A nonzero trace would have to be retained with its actual frame dependence.

Use two identical fermionic copies for each flavor in assignment \(A\), and one real oscillator register for each flavor in assignment \(B\). Ordinary tensor addition of their independent Hamiltonians gives exactly
\[
 E_{\rm ground}=2\sum_{i\in A} E_F(D_i)+\sum_{j\in B}\operatorname{Tr}|D_j|
 =2\left(\sum_{i\in A} E_F(D_i)-\sum_{j\in B} E_F(D_j)\right).
\]
This equality holds on every tested static background at finite size. It compares actual eigenvalues with a common energy reference, keeping the oscillators' ordinary zero-point term. All excitation gaps are positive. The regulated fermionic ground energy itself can have either reference-dependent sign. A geometry-dependent choice of normal-ordering constants would change the force and define another Hamiltonian.

In the 75-flavor dyadic example this single-system shear stiffness is \(8m^2\ln 2/(3\pi^2)\); the corresponding coefficient of \(\int\sqrt q R\) on the static axial family is \(-4m^2\ln2/(3\pi^2)\). The same homogeneous energy and stress cancellation follows in the thermodynamic continuum comparison specified in the flavor calculation. Boundary and finite-volume energies need not vanish. The single-system construction also works with the four-flavor moment-matched assignments.

## Positive local lapse densities for the oscillator

The fixed-inertia construction works for any finite-range Hermitian \(D(q,N)\). Its microscopic dependence on a varying lapse need not be linear. For the particular Dirac prescription \(D_N=N^{1/2}D_0(q)N^{1/2}\), with \(N\) the positive site multiplication extended to all components, there is an exactly lapse-linear oscillator alternative
\[
 H_B[N]=\frac{P^TNP}{2M}
 +\frac M{2\hbar^2}(D_{0,\mathbb R}Q)^TN(D_{0,\mathbb R}Q).
\]
These are sums of \(N_x\) times fixed positive local densities. The squared angular frequencies are the eigenvalues of
\[
 \hbar^{-2}N^{1/2}D_{0,\mathbb R}N D_{0,\mathbb R}N^{1/2}
 =\hbar^{-2}(D_N)_{\mathbb R}^2 .
\]
The ground energy is again exactly \(\operatorname{Tr}|D_N|\). At finite spacing the sandwich fermionic hopping is itself generally nonlinear in \(N\), whereas the symmetric prescription \(\{N,D_0\}/2\) is linear. Their link matrix elements differ by \(-\tfrac12(\sqrt{N_x}-\sqrt{N_y})^2(D_0)_{xy}\). They agree to linear order about constant lapse. These two microscopic choices can be distinguished with finite inhomogeneous lapses.

On a periodic \(3\times3\times4\) carrier, the checker builds the local four-component axial Dirac hopping, squares the real matrix, and diagonalizes the actual oscillator stiffness. At strain amplitude \(0.17\), lapse amplitude \(0.23\), and \(ma=0.41\), the total ground energy for the symmetric prescription is \(5.4615386839\) and for the sandwich prescription is \(5.4913122587\) in lattice energy units. Each agrees with twice its own fermionic flavor contrast within \(1.1\times10^{-11}\). At the same strain and uniform lapse both give \(5.5321600836\). The checker verifies the absence of stiffness entries beyond two lattice hops.

## An uncancelled temporal shear stiffness

For a real external parameter \(h\) entering an instantaneous Hamiltonian \(H(h)\) through position only, let \(V=\partial_hH\). At a simple gapped ground the Euclidean energy Hessian \(\Gamma\) satisfies, in \(\hbar=1\) units,
\[
 \Gamma(i\nu)-\Gamma(0)=2\sum_{n>0}
 \frac{|\langle n|V|0\rangle|^2\nu^2}
 {(E_n-E_0)[(E_n-E_0)^2+\nu^2]} .
\]
This follows by integrating the two-sided spectral expansion of the connected correlation; the instantaneous contact cancels. Thus the induced coefficient \(\mathcal I=\lim_{\nu\to0}(\Gamma(i\nu)-\Gamma(0))/\nu^2\) is nonnegative in each independent subsystem. The zero-point sign difference in the *static* energies does not reverse this response.

For the spatially homogeneous plus shear let \(X,Y,Z=\sin p_x,\sin p_y,\sin p_z\), \(b=X^2+Y^2\), \(c=Y^2-X^2\), \(e^2=b+Z^2+(ma)^2\). The linear vertex is \(-X\alpha_x+Y\alpha_y\). The sum of squared occupied-to-empty matrix elements at this momentum is \(2(b-c^2/e^2)\) and the particle-hole gap is \(2e\). Two Dirac seas therefore give \(\mathcal I_{2F}=(b-c^2/e^2)/e^3\) in lattice units. For the partner the squared Dirac block is scalar \(e^2 I\). Each real oscillator of frequency \(e\) contributes \((\partial_h e)^2/(8e^3)\) through its two-quantum excitation, and \(\partial_h e=c/e\). The eight real modes per momentum give \(\mathcal I_B=c^2/e^5\). For a Fourier pair related by complex conjugation this counting refers to their combined real mode space, or equivalently its per-momentum average.

Even at the **same** mass, where the sea-plus-oscillator static energy cancels identically for all backgrounds, the temporal response at each flat momentum sums to \(b/e^3\). For \(n_f\) flavors on each side of any of the finite moment-matched assignments, the masses drop out of the leading high-cutoff inertia. Restoring physical frequency and volume gives
\[
 \mathcal I_{\rm phys}=\frac{n_f}{a^2}(C_{\rm lat}+o(1)),\qquad
 C_{\rm lat}=\int_{\rm BZ}\frac{\sin^2p_x+\sin^2p_y}{|\sin p|^3}\frac{d^3p}{(2\pi)^3}
 \simeq0.6071254 .
\]
The bound by a constant over the distance to the nearest cone is integrable and justifies the limit. The direct transition check evaluates the fermion and oscillator matrix elements separately. For the dyadic system \(a^2\mathcal I_{\rm phys}/75\) was \(0.5841151,0.6050225,0.6069534\) at \(am=0.08,0.02,0.005\), respectively.

This yields a single static vacuum curvature response under a specified shear coupling. With a fixed laboratory time, the divergent positive temporal inertia and finite spatial stiffness prevent these matter sectors alone from producing a cutoff-independent relativistic shear wave with nonzero speed. A consistent dynamical completion must account for this inertia and for the other metric and lapse responses.
