# A curvature force on a moving quantum geometry at fixed Planck constant

A half-filled fermion band on a measured spatial metric can generate the operator of multiplication by \(\tfrac12\int N R\,dV\) on a quantum wavefunction of that metric. Its states can move between geometries with different scalar Laplacians. The construction has an explicit joint scaling of the fast gap, detector gain and spatial cutoff. It applies on a fixed compact spatial slice and a fixed finite number of smooth geometry variables. The clock and metric couplings specified below are physical inputs.

## The microscopic Hamiltonian

Choose a real common half-density basis for a regulated scalar on the slice. At geometry \(q\) its rod operator is \(D_q=-\Delta_q\) in that basis. Take two orbitals per spatial state with the total fermion number equal to the number of spatial states. Put \(A=m^2+D_q\). In fixed reference units take the mixing to be one. The one-body energy with a bounded real clock profile \(N\) is
\[
 B_N(q)=m^2\begin{pmatrix} A^2&A\\ A&I\end{pmatrix}
            +s\begin{pmatrix}N&0\\0&0\end{pmatrix},
 \qquad s=48\pi m^3 .
\]
For a smooth family we allow \(N\) itself to depend smoothly on the finite geometry coordinates, with two bounded derivatives on the chart. A profile that depends on the metric is a specified feedback. It has to be held fixed or differentiated according to the experiment being compared. The underlying positive square uses the row \((A,I)\). The detector counts first-orbital occupations. Take the physical energy on the half-filled sector to be
\[
 H_N=K_N+\mathrm d\Gamma(B_N)-6m^2\int N\,dV_q .
\]
Here \(K_N\) acts on the slow variables and \(\mathrm d\Gamma\) sums the one-body energies of the occupied fermions. The last term is a calibrated volume counter. Its geometry dependence requires including it in the actual generator. Reversing the detector sign and the subtraction gives the other sign of the curvature force. The fast square stays positive. A finite sequence may use different clock profiles with the common fast square held on. [Original occupied-band and mechanical metric readings](VOLUME_SCREEN_INDUCED_CURVATURE.md)

## Energy and particle-hole estimates independent of the number of fast modes

Take a fixed compact, uniformly elliptic smooth metric family in three spatial dimensions, without spatial boundary. Refine the fast spatial representation sufficiently for each \(m\). The estimates needed of the discretization are \(\mathrm{Tr}(A^{-2})=O(m^{-1})\) and accuracy \(O(m^{-1})\) or better in the *volume-subtracted and amplified* curvature energy. A spatial continuum at each fixed mass followed by a diagonal sequence of meshes suffices with uniform convergence on the compact family. Ordinary unweighted convergence of a discrete trace with increasing \(m\) gives no such rate by itself. On the round sphere an explicit simultaneous angular cutoff is given below.

Without its detector \(B_0\) has an exactly zero band \(P\) and bright energies at least \(g=m^2(m^4+1)\). The first-orbital block of \(P\) is \((A^2+1)^{-1}\). Write \(Q=1-P\), \(U=s\,\mathrm{diag}(N,0)\), \(u=\|U\|\). Then
\[
 \|QUP\|_{\rm HS}^2\le s^2\|N\|^2\,\mathrm{Tr}(A^{-2})=O(m^5).
\]
If \(P'\) projects onto the lowest half of the dressed one-body spectrum, put \(t=\mathrm{Tr}(QP'Q)\). The variational principle for a filled band and the Cauchy–Schwarz inequality on its off-diagonal block give
\[
 0\ge E'-\mathrm{Tr}(PU)
   \ge (g-2u)t-2\|QUP\|_{\rm HS}\sqrt t .
\]
\(E'\) is the actual energy sum. Therefore the energy loss is at most \(\|QUP\|_{\rm HS}^2/(g-2u)=O(m^{-1})\), and \(t=O(m^{-7})\). The squared sine of the angle between the many-body Slater states is bounded by the sum \(t\) of the one-body squared principal sines. These bounds include signed weak readouts at large \(m\).

The difference between the trace of the detector and \(s\,\mathrm{Tr}(NA^{-2})\) is \(O(m^{-2})\) since \(\mathrm{Tr}(A^{-4})\le m^{-4}\mathrm{Tr}(A^{-2})\). The local scalar heat coefficients, integrated against \(t e^{-m^2t}\), give
\[
 s\,\mathrm{Tr}(NA^{-2})-6m^2\int N\,dV_q
 =\tfrac12\int N R(q)\,dV_q+O(m^{-2}).
\]
Thus it is an eigenenergy of the *dressed* fast vacuum that approaches the curvature functional. Its leading additional error is \(O(m^{-1})\). Simply comparing the expectation of the counter in the undisturbed ground state would miss this error. [Local heat expansion](https://arxiv.org/abs/hep-th/0306138)

## Preserving quantum motion of the geometry

Let \(\Omega_*\) be the common configuration with every second orbital filled. The sum of first-orbital occupations in the original dark vacuum is \(O(m^{-1})\). With the determinant phase fixed by positive overlap, \(\|\Omega'_q-\Omega_*\|=O(m^{-1/2})\) uniformly in \(q\). The reference state can have bare fast energy of order \(m^2\) times the number of sites. The low-energy preparation is the dressed band. The common state only identifies Hilbert spaces in the norm comparison.

On any finite geometry register write \(J\psi(q)=\Omega'_q\psi(q)\), \(J_*\psi(q)=\Omega_*\psi(q)\). Since \(J_*\) commutes with a bounded slow kinetic operator, \(\|(K_N\otimes I)J-JK_N\|\le 2\|K_N\|\|J-J_*\|\). Combining this with the energy estimate and Duhamel's formula yields the target propagator of
\[
 H_N^{\rm eff}=K_N+\tfrac12\int N R(q)\,dV_q .
\]
For fixed register and bounded time the full joint-vector error is \(O((1+|t|/\hbar)m^{-1/2})\). No commutation of the slow kinetic energy with the measured metric is required.

There is also a continuous-coordinate result. Let the slow variables range over a compact finite-dimensional smooth chart with compatible boundary conditions, e.g. Dirichlet on a fixed radius interval. Write \(C=A^{-1}\), \(\sigma=48\pi m\). Represent the actual lower band as the graph of a matrix \(Z\) from second to first orbitals. Substituting \(Z=C(X-I)\) into \(B_N(Z,I)^t=(Z,I)^t\,m^2(AZ+I)\) gives the contraction
\[
 X=\sigma C N C-C(I+\sigma N)C X+C^2 X^2 .
\]
Since \(\|C\|\le m^{-2}\), this has a unique small solution with \(\|X\|=O(m^{-3})\). The graph is invariant, has the reference rank and its restricted spectrum is \(O(m^{-1})\), separated from the bright band. No product in this equation assumes that \(C\) and \(N\) commute.

Assume the first and second derivatives of \(A\) satisfy uniform form bounds \(\|A^{-1/2}(\partial^j A)A^{-1/2}\|\le C_0\) for \(j=1,2\). These follow from bounded derivatives of the uniformly elliptic coefficients in a common half-density variational discretization. The identities for the inverse and the Schatten Hölder inequality give \(\|\partial^j C\|=O(m^{-2})\) and \(\|\partial^j C\|_{\rm HS}=O(m^{-1/2})\). For instance \(C'=-C^{1/2}(A^{-1/2} A' A^{-1/2})C^{1/2}\), with \(\|C^{1/2}\|_4^2=\|C\|_{\rm HS}\). The second derivative has the same outer factors. Differentiating the contraction twice gives \(\|X\|_{C^2}=O(m^{-3})\) in operator norm, and \(\|Z\|_{C^2,{\rm HS}}=O(m^{-1/2})\). These are bounds on true eigenvectors in a common chart.

The filled graph vector in the real overlap gauge is the normalized expansion of its Slater minors. Its one-pair amplitude is \(Z\); higher terms are its exterior powers. Their squared norms are bounded by \(\|Z\|_{\rm HS}^{2j}/j!\) in the \(j\)-pair sector. Differentiating the minors and their scalar normalization yields
\[
 \|\Omega'-\Omega_*\|+\|\partial\Omega'\|+\|\partial^2\Omega'\|
                 =O(m^{-1/2}),
\]
where primes on the state label denote the dressed band. This controls the kinetic recoil and the Born–Huang contribution omitted by a fixed-background calculation.

For a slow second-order kinetic operator with smooth coefficients, applying it to \(J\psi\) gives the bound
\[
 \|(H_N J-JH_N^{\rm eff})\psi\|
 \ \le\ C m^{-1}\|\psi\|+C_K\hbar^2m^{-1/2}\|\psi\|_{H^1}.
\]
Take self-adjoint realizations and a form domain propagated with bounded \(H^1\) norm for the times in question. This holds in particular for positive elliptic slow kinetics on the compact parameter family used here. Duhamel on a smooth core and density give convergence of the true dynamics at fixed nonzero \(\hbar\), including finite sequences of weak clock profiles. A signed gravitational kinetic energy alone would not justify the \(H^1\) bound. Neither the number of independent slow field modes nor spatial volume is taken to infinity in this estimate. [Noncommuting graph and live slow-packet test](scripts/tensor_york_live_vacuum_graph.py)

## An explicit simultaneous limit

On a round three-sphere of radius \(R\) the scalar levels are \((n^2-1)/R^2\) with multiplicity \(n^2\), \(n\ge1\). At uniform detector setting \(N=1\) the lower eigenvalue for each mode is
\[
 \frac{2s m^2}{m^2(A_n^2+1)+s+
               \sqrt{[m^2(A_n^2+1)+s]^2-4s m^2}} .
\]
The mode sum with angular cutoff \(n\le m^5\), followed by the actual volume subtraction, gives
\[
 E_{\rm ren}=6\pi^2R-\frac{72\pi^3R^3}{m}+O(m^{-2}).
\]
For example the second term follows by expanding the eigenvalue below its dark-state expectation, with leading contribution \(-s^2 m^{-2}\sum n^2 A_n^{-4}\). Rescaling \(n=mR t\) gives the stated coefficient. The omitted leading bare trace tail is \(sR^4/m^5=O(m^{-2})\). At \(m=8192\) the finite-cutoff energies were \(58.945108487\) and \(87.906686068\) at radii \(1\) and \(1.5\), approaching \(59.217626407\) and \(88.826439610\). The explicitly bounded numerical summation tail was below \(1.7\times10^{-9}\). At the same mass \(m\|\Omega'_1-\Omega'_{1.5}\|^2=0.60867227\), compared to the analytic limit \(0.60868358\). [Exact level sums, tails and Slater overlaps](scripts/tensor_york_joint_curvature_phase.py)

This is a construction of the quantum spatial curvature energy from the occupied vacuum coupled to a clamped-density counter. A finite probe range leaves a measurable [clock-order defect](SPECTRAL_LAPSE_LOCALITY.md). The gap and detector scaling removes it for fixed weak clock profiles and finite-dimensional smooth geometry dynamics. Quantum refoliation and a physical continuum Hilbert space for all local gravitational modes are further requirements.

In the [closed scalar-clock model](CLOSED_UNIVERSE_VACUUM_CLOCK.md) the same estimates yield a physical positive-frequency radius evolution and an independently testable reflection at large volume.

An independent three-site fermion calculation retained 19 slow rotor modes with noncommuting spatial rods. The rotor probability moved by more than 0.55 in summed absolute difference. Raising the fast mass from 8 to 14 reduced the norm of the evolved component outside the dressed band from \(3.45\times10^{-9}\) to \(1.54\times10^{-11}\). The separately computed graph projectors agreed to \(8.7\times10^{-16}\). The finite-ring error here tests motion and leakage. The spatial heat-coefficient limit requires refining the fast representation as described above. [Exact finite-matrix dynamics](scripts/tensor_york_live_vacuum_graph.py)

Ten Lean theorems verify the Riccati identity in a noncommutative algebra, existence and uniqueness under explicit contraction bounds, and conditional estimates for the angle, energy loss and Slater product. Their formal inputs include the scalar variational inequality. The spatial heat expansion, many-body interpretation and propagator argument above are analytic steps. [Lean formalization](UnifiedTheory/Audit/LiveVacuumCurvatureGraph.lean)

On the [compact Bianchi II quotient](BIANCHI_II_VACUUM_CLOCK.md) the vacuum also supplies the exponential curvature wall for a quantum anisotropy. The full compact spatial spectrum gives an independent microscopic test of the wall force.

In the [polarized Gowdy wave](GOWDY_OCCUPIED_BAND_PROPAGATOR.md), exhausting finite sets of smooth shape coordinates gives an infinite-mode limit of the combined, gauge-fixed propagator. The curvature contribution alone has divergent vacuum variance.
