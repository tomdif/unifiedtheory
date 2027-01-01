# The excited singlet as a relational clock reference

Three identical four-spin cells with positive energy penalties admit a unique ground state whose conditional target exhibits a signed trace oscillation. Both the clock reading and the local trace rod are rotational scalars. Five shear readouts test the other sign. The construction selects a specified energy density through an energy-sharing interaction and uses two cells as a clock. A physical laboratory pulse still encounters the ordinary positive spectrum above the ground. [Five-bond cell and its original coherent kinetic response](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md)

## A scalar clock made from the same exchanges

Set \(\hbar=1\), write \(e=H_5/J+7/4\) and use the original labels \(\Omega,\eta,Q_m\) for the triplet-pair singlet, pair-singlet product and quintet. Their \(e\) values are \(0,1,3\). The whole cell has integer labels \(0,1,2,3\); level 2 consists entirely of a spin-one triplet. For a target \(A\) and a *single* identical clock on a fixed additive energy shell, the presence of target levels 0 and 3 forces the total energy label to be 3. Its complementary clock levels for \(\Omega,\eta,Q_m\) are then 3,2,0 and carry respectively spin 2,1,0. A standalone rotationally invariant clock POVM cannot connect those inequivalent representations. A readout using an independently supplied oriented frame would change this condition.

Two clock cells \(B,C\) suffice. Choose normalized total-spin-zero states \(c_k\) of \(e_B+e_C\) with labels \(k=0,1,2,3\). Use \(c_0=\Omega\Omega\), \(c_1=(\Omega\eta+\eta\Omega)/\sqrt2\), \(c_2=\eta\eta\). For \(c_3\) keep the first pair of \(B\) and second pair of \(C\) in singlets, and couple the remaining two triplets to total spin zero. The clock cells then carry energies 1 and 2. In their four-dimensional span the phase state is \(|\tau\rangle=\tfrac12\sum_k e^{-ik\tau}c_k\). For any chosen offset the four phases separated by \(\pi/2\) form an orthonormal readout, or \(4|\tau\rangle\langle\tau|d\tau/(2\pi)\) defines the continuous POVM with the complementary outcome added. The encoding \({\cal I}|s\rangle=|s,c_{3-e_s}\rangle\) gives conditional target evolution \(e^{-i e_A\tau}\) up to a common phase, with \(\tau=Jt_{\rm rel}\). The clock is periodic.

## A positive interacting ground and a bare exchange implementation

Use \(\Delta,\kappa,u>0\) and the positive interaction
\[
 H_{\rm base}=\Delta(e_A+e_B+e_C-3)^2+
 \kappa\sum_{i<j}(e_i-e_j)^2+u\sum_i {\bf S}_i^2 .
\]
Here \({\bf S}_i\) denotes total spin on cell \(i\). All three terms commute. Their only common zero is \(a=|\eta,c_2\rangle\), since the energies must all equal one and there is precisely one spin singlet at that label on each cell. The orthogonal spectrum is bounded below by \(\delta=\min(\Delta,2\kappa,2u)\). This choice fixes the total energy per cell to one and energetically favors sharing it equally; that energy density is a microscopic input.

Put \(V=({\bf s}_{1,A}\cdot{\bf s}_{3,A})({\bf s}_{3,B}\cdot{\bf s}_{1,C})\). It has norm at most \(9/16\). Let \(V_{\rm res}\) denote its blocks preserving \(e_A+e_B+e_C\); the finite average over ten rotations by \(2\pi j(e_A+e_B+e_C)/10\) computes it exactly. Add \(\lambda(9I/16-V_{\rm res})\) to the base at positive \(\lambda\) with \(9\lambda/16<\delta\). The two native bonds applied to \(a\) each produce a coupled triplet-pair singlet with amplitude \(\sqrt3/4\). Fixing their phases this way, write \(b=|\Omega,c_3\rangle\). The target spin, total clock spin and the two unused clock pair singlets are conserved by \(V\). In this sector the shell of total energy three contains only \(a,b\). Their parent matrix is
\[
 \frac{9\lambda}{16}I+
 \begin{pmatrix}0&-3\lambda/16\\-3\lambda/16&6\kappa+4u-\lambda/4\end{pmatrix}.
\]
The diagonal \(1/4\) in \(V_{\rm res}\) comes from the product of two crossed-bond expectations \(-1/2\). The orthogonal sector has energy at least \(\delta\), while the lowest eigenvalue displayed is below \(9\lambda/16\). Its unique ground \(\Psi=Aa+Bb\) has \(A,B>0\), \(A^2+B^2=1\). Thus nontrivial system–clock entanglement is obtained from an exchange matrix element.

The unaveraged positive interaction \(\lambda(9I/16-V)\) also selects a unique ground. In the preserved four-dimensional sector ordered as target \((\eta,\Omega)\) times clock \((c_2,c_3)\), its bare exchange is exactly \(M\otimes M\) with
\[
 M=\begin{pmatrix}0&\sqrt3/4\\\sqrt3/4&-1/2\end{pmatrix}.
\]
In this basis the base energies are \(0,\Delta+2\kappa+4u,\Delta+2\kappa,6\kappa+4u\). The unique lowest state follows from the min–max principle: the base has a simple zero, all orthogonal energies are at least \(\delta\), the perturbation is positive, and the energy of \(a\) is \(9\lambda/16\). For \(P\) onto the shell and this ground \(\Psi_\Delta\) of energy \(E_\Delta<\delta\), the off-shell equation gives
\[
 \|(1-P)\Psi_\Delta\|\le
 \frac{\sqrt6\,\lambda\,|\langle b|\Psi_\Delta\rangle|}{8(\Delta-E_\Delta)} .
\]
Only \(b\) has off-shell matrix elements, each of modulus \(\sqrt3/8\). The resulting two-dimensional Schur correction vanishes as \(\Delta\to\infty\), so the strongly matched unaveraged ground tends to \(\Psi\). The exchange product and energy-sharing squares are additional interactions beyond a sum of ordinary Heisenberg pair bonds.

## Actual rod and clock responses

Conditioning the exact matched ground on \(\tau\) gives \(A\eta+B e^{i\tau}\Omega\), after removing its overall phase. Its two orthogonal target components give probability \(1/4\) for each of the four discrete readings, or \(d\tau/(2\pi)\) for the continuous POVM. The clock's native translation \(e^{-i(e_B+e_C)s}\) sends \(|\tau\rangle\) to \(|\tau+s\rangle\); the probability is uniform although the conditioned rod changes. Write \(D_1={\bf s}_1-{\bf s}_2,\ D_2={\bf s}_3-{\bf s}_4\). The local bond-quadrature rod \(X(S)=\sum_{ij}S_{ij}D_1^iD_2^j\) with \(S_0=I/\sqrt3\) connects \(\eta\) and \(\Omega\) with unit amplitude. Its conditional mean is \(2AB\cos\tau\), and the conjugate quadrature \(-i[e,X(S_0)]\) gives \(2AB\sin\tau\). For a real STF tensor \(S\), \(X(S)\eta=Q(S)\) and \(\langle Q(S),Q(S')\rangle=S:S'\). Its conditional mean vanishes identically in this selected ground because every conditional target is a singlet. A nonzero shear one-point signal requires a further directional preparation or conditioning. Individual oriented shear measurements use a chosen tensor direction, while their summed autocorrelation is a scalar.

The relational two-time readings use the encoded observable \({\cal I}e^{ie_A\tau}X(S)e^{-ie_A\tau}{\cal I}^\dagger\), with the two measurements' operator ordering specified. With the second time at zero the trace autocorrelation is \(A^2e^{i\tau}+B^2e^{-i\tau}\); the shear correlation is \(A^2 e^{-2i\tau} S:S'\). These are correlations of observables on the history code. Their time labels specify clock readings and can be realized by joint encoded measurements. Under the physical parent time the stationary ground has the usual positive spectral representation for every Hermitian operator.

The limit \(\lambda\downarrow0\) gives the exact original signed gaps \(-J,2J\) with unit spectral weights at \(\eta\). At nonzero mixing the frequency signs remain resolved but their weights change. In the equally calibrated reciprocal-gap test for rank-one shape velocity, the trace weight is \(1/3\) and the shear weight \(2/3\). The resulting sum is
\[
 \tfrac13[-A^2/J+B^2/J]+\tfrac23 A^2/(2J)=B^2/(3J).
\]
Thus exact null cost at the pure reference and a nonzero conditional trace signal are distinct operating points of this model. At \((\Delta,\kappa,u,\lambda)=(1,0.13,0.10,0.20)\) the true resonant ground energy is \(0.111256898\) with competing-sector floor \(0.20\). The conditional trace visibility is \(0.06622597\), shear correlation weight \(0.99890233\), and the residual reciprocal-gap cost is \(0.000365892/J\). [Native 4096-component calculation and conditional rods](scripts/tensor_five_bond_relational_ground.py)

Replicating this construction gives commuting local matching charges \(G_x=e_{A,x}+e_{B,x}+e_{C,x}-3\). For any lapse profiles \(N,M\) one has \([G[N],G[M]]=0\); the corresponding independent conditional generators \(\sum_x N_x e_{A,x}\) commute as well. They do not transport an adjacent rod. A target hop changing the local energy at two sites preserves only their sum unless it also acts on the compensating clocks. This supplies a local relational time and an operational signed response. The spatial deformation generator and common proper-time dynamics have yet to be derived.

There is a further restriction if a proposed rod is an actual constrained normal of a joint positive parent satisfying \(H\ge\Gamma R^2(CB-\eta_{\rm src})^\dagger(CB-\eta_{\rm src})\), summed over rows. For a real quadrature in direction \(C^\dagger y\), the root-mean-square conditional *mean* of its difference from the sourced value is at most \(\sqrt2\,\|y\|\sqrt{\langle H\rangle}/(R\sqrt\Gamma)\) under any POVM on separate clock cells. Cauchy–Schwarz bounds each conditional-mean square by twice the corresponding conditional expectation of the squared annihilation defect; averaging the outcomes recovers its unconditional bound. This includes the continuous phase POVM above. A finite unsourced normal displacement at bounded energy cannot persist on a set of clock outcomes with probability bounded below under these assumptions. The trace rod \(X(S_0)\) in the three-cell model has not been identified with such a constrained normal. [Conditional normal-rod bound and geometric interpretation](COAREA_WAVE_OPTICAL_FOCUSING.md)

## A sourced spin length in the same stationary ground

Attach a fourth system with one native collective lowering mode \(B_R|n\rangle=\sqrt{n(1-(n-1)/R)}\,|n-1\rangle\). Use the *resonant* history Hamiltonian above, denoted \(H_{\rm hist}\). Supply a target-local source \(X=|\eta\rangle\langle\Omega|+|\Omega\rangle\langle\eta|\), extended by zero outside the two target singlets. This is the trace readout restricted to its singlet block. For \(g>0\) take
\[
 H_R=\Gamma R^2(B_R-gX)^\dagger(B_R-gX)+f_R(N)+H_{\rm hist},\qquad
 f_R(n)=n-n^2/R+n^3/R^2 .
\]
The quadrature being read is \(Q_R=(B_R+B_R^\dagger)/\sqrt2\). All terms in this Hamiltonian are positive. In the ordered history sector \(a,b,o=|\Omega,c_2\rangle,r=|\eta,c_3\rangle\), \(X\) interchanges \(a,o\) and \(b,r\). Both \(X\) and \(H_{\rm hist}\) preserve the sector and its complement.

There is a unique global ground at every positive integer capacity for the parameters above, \(g=0.15,\ \Gamma=1\). First, \(H_R\ge H_{\rm base}+f_R(N)\ge\min(\delta,3/4)(I-|a,0\rangle\langle a,0|)\), since \(f_R(n)\ge3n/4\). This gives a full-system first-excited-energy floor \(0.20\). For an upper bound condition the two normalized product spin-coherent vectors of amplitude \(\pm g/\sqrt R\) per microscopic spin on the two \(X\)-eigencomponents of \(a\). On each branch \(\langle B_R\rangle=\pm g/(1+g^2/R)\), and the variance \(\langle B_R^\dagger B_R\rangle-|\langle B_R\rangle|^2=g^4/(R+g^2)^2\). Thus the scaled squared defect is at most \(g^4(1+g^2)\) before multiplication by \(\Gamma\). Also \(f_R(N)\le N\) and \(\langle N\rangle\le g^2\). The two spin-coherent vectors have overlap \([(1-g^2/R)/(1+g^2/R)]^R\). Its loss from unity is at most \(2g^2\) for \(g^2<R\). The trial energy therefore obeys
\[
 E_R\le9\lambda/16+(1+\Delta+2\kappa)g^2+\Gamma g^4(1+g^2)=0.1638676\ldots .
\]
The strict separation selects a unique ground with a uniform gap exceeding \(0.036\), inside the four-history sector. The result persists whenever this trial bound is strictly below \(\min(\delta,3/4)\).

Inside this sector \(X^2=I\). The limiting isometry into oscillator Fock space is \(Jv=|g\rangle P_+v+|-g\rangle P_-v\) for the two eigenprojections of \(X\). Since \(\langle g|-g\rangle=e^{-2g^2}\), its compressed Hamiltonian and quadrature are
\[
 H_{\rm eff}=(1-p)H_{\rm hist}+pXH_{\rm hist}X+g^2 I,\qquad
 p=\tfrac12(1-e^{-2g^2}),\qquad J^\dagger QJ=\sqrt2gX .
\]
For convergence, the lower number bound gives compactness on this finite register. The bounded-energy spin defect tends to zero in norm, so every ground limit lies in \(J\)'s range. The bounded history operator converges in expectation, and projection to a finite particle cutoff gives the lower limit of \(f_R\) as the canonical number form. Conversely, truncating each coherent branch at total occupation \(\lceil\log R\rceil\) and applying the exact native spin similarity gives recovery vectors whose squared stiff defect times \(R^2\) tends to zero by the Poisson tail. Their slow energy converges to the displayed form. This proves ground energy and vector convergence since the limiting ground below the same spectral floor is simple. [Displaced spin convergence](FINITE_SPIN_STATIC_GAUSS.md) · [Quantum-source overlap formula](QUANTUM_MATTER_SPIN_GAUSS.md)

Write the effective register ground as \(A_g a+B_g b\), with both coefficients positive and normalized. Its block has off-diagonal entry \(-(1-p)3\lambda/16\) and diagonal difference \((1-p)(6\kappa+4u-\lambda/4)+4up\); the competing \(o,r\) block is above the ground by the parity and gap bounds. The isometry \(J\) commutes with clock readout. Therefore the limiting conditional spin length is
\[
 \langle Q\rangle_\tau=2\sqrt2\,g A_gB_g\cos\tau .
\]
At finite \(R\) the ground has positive combined parity, with \(a,b\) supported at even \(N\) and \(o,r\) at odd \(N\). Indeed the opposite parity has no \(|a,0\rangle\) and hence energy at least \(\delta\) for the chosen parameters. At each occupation the two clock labels are tagged by orthogonal target states, so each discrete clock outcome still has probability exactly \(1/4\). The ground can be chosen real. Its conditional length is proportional to \(\cos\tau\); conditioning the squared-defect bound gives
\[
 |\langle Q_R\rangle_\tau-\sqrt2g\langle X\rangle_\tau|
 \le 2\sqrt{2E_R/\Gamma}/R .
\]
This bound and convergence of the bounded conditional \(X\) reading also establish convergence of the unbounded limiting length measurement.

The coupled limit has energy \(0.161515419\) and conditional length amplitude \(0.013938142\). Direct finite-spin matrices give amplitudes \(0.012251612,\ 0.013813227,\ 0.013930127,\ 0.013936131\) at \(R=4,16,64,128\). The last differs from the predicted amplitude by \(2.01\times10^{-6}\). The total ground is stationary under laboratory evolution. Conditioning selects the variation because the **chosen** source \(gX\) is correlated with the separate clock. The argument supplies a single prescribed row. Several simultaneous rows require compatible source images and, for the same conditional coherent-space proof, jointly normal commuting shifts. This construction leaves their microscopic selection and the spatial deformation bracket open. [Direct joint clock–spin measurement](scripts/tensor_five_bond_relational_ground.py)

A spatial scalar constraint gives a separate test of the energy labels exchanged by this clock. A local transfer retains bare interference in growing boxes only when the total change in its gravitational charge vanishes. [Spatial clock interference and charge increments](QUANTUM_MATTER_SPIN_GAUSS.md#a-clock-energy-transfer-tests-equality-of-gravitational-charge)
