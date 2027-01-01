# A dynamical clock for a moving spin constraint

A kinetic clock coupled to a moving positive penalty transports a spin polarization and acquires a calculable change in inertia. A two-level frozen spin gives the complete dispersion relation. With two clock coordinates, the same pair operations give an exactly solvable spherical rotor with a curved polarization plane. Both constructions specify the moving penalty and the clock kinetic energy as microscopic inputs. [Executable spin and laboratory-rotor checks](scripts/tensor_spin_polarization_clock.py)

## One clock and an exact finite-spin sector

Use \(\hbar=1\), a clock coordinate \(s\in\mathbb R\) with \(p=-i\partial_s\), inertia \(I>0\), and gap \(\Delta>0\). Pick one active mode \(A\) in a spin block and one independent penalized mode \(B\) in a second block. Define
\[
 G=\eta(A^\dagger B^\dagger-AB),\quad U(s)=e^{sG},\qquad
 H_{\rm lab}=p^2/(2I)+\Delta U(s)N_B U(s)^\dagger .
\]
The two terms are positive. The closed pair operation preserves \(d=N_A-N_B\). In the frame \(\psi_{\rm lab}(s)=U(s)\psi(s)\) the conserved Fourier momentum \(k\) labels the matrix \((k+K)^2/(2I)+\Delta N_B\), \(K=-iG\). A localized physical state uses a wavepacket of these fibers.

Take \(B\) to be a single [finite spin register](SPIN_BLOCK_WAVE_PARENT.md) of capacity one and the active register to have capacity \(R\). At \(0\le d<R\) the invariant subspace consists of \(|d,0\rangle,|d+1,1\rangle\). The native raising matrix element is \(c=\eta\sqrt{(d+1)(1-d/R)}\). Thus \(K^2=c^2 I_2\) and the exact bands are
\[
 E_\pm(k)=\frac{k^2+c^2}{2I}+\frac\Delta2
 \ \pm\sqrt{\frac{\Delta^2}{4}+\frac{c^2 k^2}{I^2}} .
\]
The lower-band rest offset is \(c^2/(2I)\), including at infinite gap. Its inverse inertia is \(E_-''(0)=1/I-2c^2/(I^2\Delta)\). When \(\Delta<2c^2/I\), the zero-momentum extremum splits into two minima at \(k=\pm\sqrt{c^2-I^2\Delta^2/(4c^2)}\). Their group velocity vanishes. The lower-band population of the actual laboratory penalty \(U(s)N_BU(s)^\dagger\) is
\[
 p_B(k)=\tfrac12-\frac{\Delta}{4\sqrt{\Delta^2/4+c^2k^2/I^2}}
 \le \frac{c^2 k^2}{I^2\Delta^2}.
\]

For a normalized lower-band packet supported on \(|k|\le K_0\), choose its eigenvector phase with positive overlap with \(|d,0\rangle\). Replacing the dressed state with the transported vector \(U(s)|d,0\rangle\) times its clock envelope costs at most \(\sqrt2|c|K_0/(I\Delta)\) in norm. Evolving that envelope with the rest offset and quadratic dispersion above adds at most \(|t|c^4 K_0^4/(I^4\Delta^3)\). The second bound follows from the exact remainder of \(\sqrt{1+x}\) after its linear term at \(x=0\). This gives finite-time transport on a specified band and bandwidth. On the real clock line a fixed momentum is a generalized eigenstate.

For \(R=5,d=2,\eta=0.65,I=1.3,\Delta=5.7\), the offset is \(0.2925\) and inverse inertia is \(0.6113360\), compared with the uncoupled \(1/I=0.7692308\). A spectral derivative on the laboratory clock period \(2\pi/|c|\), with four different Bloch momenta and the rotating spin projector sampled directly, gives maximum eigenvector residual \(6.4\times10^{-15}\).

## Oscillator limit and a gap estimate

For two ordinary bosons on the same fixed \(d\ge0\) sector, let \(n=N_B\) and \(c_n=\eta\sqrt{(n+1)(n+d+1)}\). At fixed \(k\) set \(T=(k+K)^2/(2I)\), \(P=|0\rangle\langle0|\), \(Q=1-P\), and \(e=\langle0|T|0\rangle=(k^2+c_0^2)/(2I)\). The vector \(w=QT|0\rangle\) has entries only at \(n=1,2\), of absolute sizes \(|k c_0|/I\) and \(|c_0c_1|/(2I)\). Put \(y=N_B^{-1}w\) on \(Q\) and
\[
 M=\langle w,y\rangle=\frac{c_0^2k^2}{I^2}+\frac{c_0^2c_1^2}{8I^2}.
\]
The positive form \(T+\Delta N_B\) has compact resolvent in this sector since its form norm controls the number form. If \(\Delta>e\), its ground eigenvalue \(E\le e\) is simple, and the rest of the spectrum is at least \(\Delta\) by the min-max principle. Elimination gives \(e-E=\langle w,(\Delta N_B+QTQ-E)^{-1}w\rangle\). Consequently
\[
 \frac{M}{\Delta}-\frac{\langle y,Ty\rangle}{\Delta^2}
 \ \le e-E\le\frac{M}{\Delta}
 +\frac{e\|w\|^2}{\Delta(\Delta-e)} .
\]
The lower bound uses the trial vector \(y/\Delta\) in the variational formula for the inverse. The upper bound drops \(QTQ\ge0\) and uses \(N_B\ge1\) on \(Q\). Both bounds involve only finitely supported vectors. They also hold with any hard occupation cutoff retaining levels zero to two, using that cutoff's kinetic matrix.

The ground population is \(M/\Delta^2+O(\Delta^{-3})\) uniformly on compact momentum bands at fixed \(I,d,\eta\). Indeed, with \(R_E=(\Delta N_B+QTQ-E)^{-1}\) on \(Q\),
\[
 R_Ew=y/\Delta-R_E(QTQ-E)y/\Delta .
\]
The residual vector on the right has finite support and bounded norm. The energy form and \(\|R_E\|\le1/(\Delta-e)\) imply \(\|N_B^{1/2}R_E\|=O(\Delta^{-1})\). Normalization then gives the asserted number expectation. The substantially larger bosonic Hilbert space therefore retains an explicit finite-gap correction to the quadratic dispersion and a second virtual channel even at rest. The script checks these enclosures on a finite oscillator truncation. The displayed estimates apply directly to the infinite oscillator.

## Two clock coordinates and curvature of the selected plane

Use two active capacity-one registers \(A_1,A_2\) and one frozen capacity-one register \(B\). On the conserved sector \(N_{A_1}+N_{A_2}-N_B=1\) the basis is \(|100\rangle,|010\rangle,|111\rangle\). Each generator \(A_i^\dagger B^\dagger-A_iB\) rotates one of the first two axes into the last. Their commutator rotates the active plane. Thus for every real unit vector \(n\in S^2\), finite products of the two pair operations produce the projector \(|n\rangle\langle n|\) from the original frozen projector. This is a sector of three separate registers. Other occupations of the original many-spin vacuum are outside this construction.

Promote the orientation to a round quantum rotor, with the globally defined laboratory Hamiltonian
\[
 H_{S^2}=-\Delta_{S^2}^{\rm component}/(2I)+\Delta\,nn^T
 \quad\text{on}\quad L^2(S^2;\mathbb C^3).
\]
Here the Laplacian differentiates ordinary Cartesian components. The low-energy plane at each \(n\) is the tangent plane \(P=1-nn^T\); it can be specified without a global frame. The projected derivative on tangent sections is the round-sphere Levi-Civita connection. At orthonormal tangent directions \(e_1,e_2\),
\[
 P[\partial_1P,\partial_2P]P=e_1e_2^T-e_2e_1^T .
\]
Its parallel transport along an oriented closed loop rotates by the enclosed solid angle modulo \(2\pi\), with sign determined by the orientation convention. The real plane has rotation group \(SO(2)\). The underlying generators that move the plane do not commute. This geometric holonomy concerns parallel transport in the selected bundle. The freely evolving quantum ground has no prescribed classical loop. [Wilczek and Zee](https://doi.org/10.1103/PhysRevLett.52.2111)

The laboratory spectrum tests that connection at finite gap. Write \(L=l(l+1)\) and form the normalized vector harmonics \(R=nY_{lm}\), \(E=\nabla Y_{lm}/\sqrt L\), \(M=n\times\nabla Y_{lm}/\sqrt L\) for \(l\ge1\). The toroidal \(M\) is an exact eigenstate of energy \(L/(2I)\) with zero frozen population, since each Cartesian angular-momentum generator commutes with the scalar Laplacian. The action on \(E,R\) is the block
\[
 \begin{pmatrix}
 L/(2I) & -\sqrt L/I\\
 -\sqrt L/I &(L+2)/(2I)+\Delta
 \end{pmatrix}.
\]
In fact \(-\Delta^{\rm component}(nY)=(L+2)nY-2\nabla Y\). The tangent quadratic form is the intrinsic gradient energy plus \(\|E\|^2\) from the unit sphere's second fundamental form. By the round-sphere Ricci identity this gives the Hodge Laplacian, with eigenvalue \(L\) on \(\nabla Y\). The \(l=0\) sector consists only of the radial harmonic with energy \(\Delta+1/I\). The three vector harmonics at all \(l,m\) supply the usual complete decomposition. [Barrera, Estévez and Giraldo](https://doi.org/10.1088/0143-0807/6/4/014)

The lower poloidal energy and its exact frozen population are
\[
 E_{\rm pol}=\frac{L}{2I}+\frac{D-\sqrt{D^2+4L/I^2}}2,
 \qquad p_{\rm frozen}=\tfrac12\left(1-\frac{D}{\sqrt{D^2+4L/I^2}}\right),
 \qquad D=\Delta+I^{-1}.
\]
At \(l=1,I=1.3,\Delta=5.7\) the poloidal and toroidal energies are \(0.591198\) and \(0.769231\), with respective frozen populations \(0.026084\) and zero. The script integrates the actual laboratory multiplication operator \(nn^T\) in a Cartesian orbital basis and independently recovers both energies, their multiplicities and their populations for \(l=1,2,3\).

The full finite-spin apparatus also has a competing passive vacuum. At \(d=R\), the state \(|R,0\rangle\) is annihilated by both pair raising and pair lowering, and by \(N_B\). Its conditional energy is identically zero at every \(s\). It gives a zero-energy state for a Neumann clock on a bounded interval and a zero-energy infimum on the real line. The three-register state \(|110\rangle\) is dark for both moving generators and the frozen number as well. Thus energy minimization in the unrestricted registers does not force a transporting state. An explicit local way of isolating the empty-pair sector is to add \(\lambda(N_A-N_B)^2\) to the one-clock model. It commutes with the moving projector; all nonzero integer difference sectors then cost at least \(\lambda\). If \(\lambda>\eta^2/(2I)\), the \(d=0,k=0\) trial energy already lies below all of them on the line in the wavepacket limit. This additional penalty measures only number difference. Its sufficient strength depends on the magnitude of the pair coupling.

The one-coordinate gain \(\eta\), the gap, the bare clock inertia, the shape of the two-coordinate rotor and the choice of penalty as a function of clock position are specified couplings. Flipping \(\eta\) conjugates the one-clock Hamiltonian by frozen-site number parity and leaves the spectrum invariant. These clocks demonstrate an inertial response and geometric transport generated by autonomous evolution once the couplings are given. Selecting the spin constraint polarization and its gains from the unmodified gravitational vacuum remains open.
