# A quantum matter transition in the shifted collective-spin parent

Two finite quantum systems can exchange the constrained spatial tensor at mixed Born order. For smooth pulses at fixed box this coefficient can be taken in the true finite-spin dynamics **before** the capacity limit. The all-orders-in-gain construction below also permits a moving quantum register with commuting source coordinates. A complex overlap of the spin vacua then changes actual matter hopping amplitudes. The spatial constraint, source normalization and couplings are those supplied in the [finite-spin Gauss parent](FINITE_SPIN_STATIC_GAUSS.md).

## Autonomous matter hopping at finite gain

Let the matter Hilbert space be finite dimensional and let the sources of the stiff rows be matrices diagonal in a fixed orthonormal basis, with eigenvalues \(\eta_s(t)\in{\rm ran}\,C_{\mathbb C}\). Write \(\zeta_s=C^+\eta_s\). Add an arbitrary bounded Hermitian matter Hamiltonian \(H_m\), which may hop between source labels. Take the original quadratic slow wave with a positive pin and allow real bounded slow drives diagonal in the same basis. At fixed box and on a fixed finite time interval, the limiting physical vector has components \(|\zeta_s(t)\rangle\otimes\chi_s(t)\), where \(\chi_s\) is a tangential Fock vector. The effective Hamiltonian on these vectors consists of three terms:

* The source-dependent compressed slow wave at each \(s\).
* The diagonal connection \(\operatorname{Im}(\zeta_s^\dagger\dot\zeta_s)\).
* The actual matter hopping with matrix entries
\[
 (H_m)_{rs}\exp\big[-\|\zeta_r-\zeta_s\|^2/2+
 i\,\operatorname{Im}(\zeta_r^\dagger\zeta_s)\big].
\]

The proof uses the block-diagonal displacement \(W=\sum_s |s\rangle\langle s|\otimes W(\zeta_s)\). Compressing \(W^\dagger H_m W\) onto the source-free normal vacuum gives the overlap. The normal corrector and unitarity proof for moving classical sources applies componentwise; the extra finite matrix is bounded and its displaced entries are Weyl translations, which preserve the domain of every power of occupation. Time-independent sources and hopping give an autonomous Hamiltonian. For instance a two-register square with \(\zeta_{xy}=x\alpha+y\beta,\ x,y\in\{0,1\}\), has phase \(-2\operatorname{Im}(\alpha^\dagger\beta)\) around the oriented sequence \(00,10,11,01,00\) in its effective hopping. Rephasing the four register states leaves this loop phase invariant.

## Differentiation at the microscopic cutoff

Consider two bounded gains \(g_A,g_B\), smooth linear source histories switched off on a neighborhood of the initial time, and fixed collective box and pin. All functions in this section can be taken \(C^\infty\) with bounded derivatives on the time interval. The initial spin is the exact unforced collective ground. The comparison below controls the finite-spin mixed derivative in norm with an \(O(R^{-1})\) bound at fixed time, on an initial spin ground tensored with any unit matter vector. Constants depend on the box, time, source derivatives and register dimension.

Put \(\delta=1/R\), and let \(S_R\) be the diagonal spin similarity. On interior occupations it obeys both \(S_R^{-1}B_\alpha S_R=a_\alpha\) and
\[
 S_R^{-1}B_\alpha^\dagger S_R=a_\alpha^\dagger(1-\delta N_x).
\]
Consequently the conjugated microscopic Hamiltonian on this chart is *exactly*
\[
 \Gamma\delta^{-2}D+\Gamma\delta^{-1}L+F_0+\delta F_1+\delta^2 F_2,\qquad
 D=A^\dagger A,\quad A=Ca-\eta,\quad
 L=-\sum_\mu\left(\sum_\alpha \bar C_{\mu\alpha}a_\alpha^\dagger N_{x(\alpha)}\right)A_\mu .
\]
Here \(F_0\) is the canonical slow wave and drives plus \(H_m\). The \(F_j\) are finite polynomials in ladders with bounded matrix coefficients, including the occupation guard. The crucial property is \(LP=0\), with \(P\) the time-dependent projection onto \(\ker D\). This identity holds for each gain, without multiplying an uncontrolled spin error by \(R^2\).

For commuting source labels, \(D^+\) in the conditionally displaced frame is the source-free normal number pseudoinverse. It is bounded at fixed box and preserves all number moments. Construct a series \(v_n=w_n+W\chi_n\) with \(Pw_n=0\) and \(P W\chi_n=W\chi_n\). Start with \(w_0=w_1=0\) and use \(v_{-1}=v_{-2}=0\). At order \(n\ge0\) solve
\[
 \Gamma D w_{n+2}=(i\partial_t-F_0)v_n-\Gamma Lw_{n+1}-F_1v_{n-1}-F_2v_{n-2}. \tag{1}
\]
First set the \(P\)-projection of the right-hand side to zero. This is a driven Schrödinger equation for \(\chi_n\) with the same projected Hamiltonian as at order zero and known lower-order forcing. Then \(D^+/\Gamma\) yields \(w_{n+2}\). This recursion is triangular because \(LP=0\). On a compact time interval all these vectors and any prescribed finite number of time and gain derivatives have bounded moments of every order. The diagonal quadratic evolutions act affinely on ladder operators, and bounded matrix hopping in the projected frame preserves weighted occupation norms. Inhomogeneous terms in (1) have finite polynomial degree. Duhamel's formula on each weighted norm and induction give the bounds, also after differentiating the finite-dimensional Weyl displacements on these domains.

For any fixed desired power \(M\), continue (1) far enough to form \(S_R{\bf1}_{\mathcal N\le R^{1/8}}\sum_{n=0}^{J}\delta^n v_n\) with residual \(O(R^{-M})\) in norm, uniformly with its first two gain derivatives. For example, solving through \(n=M\) and retaining \(v_{M+1},w_{M+2}\) leaves terms starting at \(O(R^{-M-1})\); unused tangential parts can be chosen smoothly. In the interior this follows by coefficient matching. A boundary row from a finite-degree polynomial touches only finitely many layers at the occupation cutoff. Their norms decay faster than any required power because arbitrarily high number moments are available. This remains so after the factor \(R^2\). The similarity is bounded there and independent of the gains.

The initial vectors of this construction can agree with the true unforced ground to any specified power. To see this, use the stationary version of (1) at zero source, replacing \(i\partial_t\) by the formal eigenvalue \(\sum_{j\ge0}\delta^j e_j\). At leading order the pinned tangential oscillator has a simple ground. At each higher order the projection along that ground determines \(e_j\), and its orthogonal tangential component is found by the reduced resolvent of the pinned oscillator. This resolvent preserves all number moments, as is seen by its fixed finite-mode squeezing diagonalization. The normal part is still found by \(D^+\). Normalize the truncated stationary series. The source-free spectral convergence of the spin parent ensures a gap bounded below to the second eigenvalue for large \(R\). The small eigenvector residual therefore bounds the distance to the true ground to the same order after choosing its phase. During the initial source-free interval the stationary solution times its eigenphase and the independent matter evolution supplies gain-independent initial coefficients for (1). [Source-free eigenvalue convergence](HOLOMORPHIC_TENSOR_PHASE.md)

Finally, on the entire finite-spin chart \(\|\partial_gH_R\|=O(R^{5/2})\) and \(\|\partial_g\partial_{g'}H_R\|=O(R^2)\). Duhamel's formula for the unitary propagator bounds its first and second derivatives by \(O_T(R^{5/2})\) and \(O_T(R^5)\). In the Duhamel estimate for the difference from the trial evolution, differentiating twice therefore costs at most \(O_T(R^5)\). Choose \(M\ge 8\). The resulting error tends to zero together with its two derivatives. Higher terms in the trial series contribute \(O(R^{-1})\), including their gain derivatives. The leading similarity also differs from the identity by \(O(R^{-1})\) on these vectors: on the cutoff its diagonal difference is bounded by \(C R^{-1}\mathcal N^2\), whose action is bounded using the fourth number moment. This proves the stated rate. Sources switched off near the final time also allow projection against the true unforced ground there.

## Two distinct quantum emitters

At mixed order the commuting-source hypothesis can be removed **within** either finite quantum subsystem. Write the source rows on \(A\) as \(\sum_\alpha z_\alpha(t)L_\alpha\) in a fixed Hermitian matrix basis, and similarly on \(B\). Complex \(z_\alpha\) are allowed, with adjoints put into the stiff square. The rows are required to lie in the complex range of \(C\), so the scalar row vector for each basis component also belongs to that range. Include any linear slow drives in the same decomposition. The coefficient \(\partial_{g_A}\partial_{g_B}\) of the microscopic propagator is bilinear in these supplied histories; this follows directly from the two ordered first-order insertions and the explicit instantaneous mixed term in the square. For each selected pair \(L_\alpha\otimes I,I\otimes L_\beta\), the two Hermitian matrices have a fixed joint eigenbasis, so the derivative theorem applies. Sum over the finite bases. This step makes no commutation assumption about two different charge or current matrices of the *same* emitter.

If the free matter Hamiltonian is \(H_A+H_B\), taking a transition on each subsystem replaces its single inserted operator by its actual interaction-picture matrix element. Thus the limiting mixed spin-ground transition amplitude is the bilinear canonical source functional evaluated on those directed transition histories, with the corresponding matrix elements for adjoint insertions. Expanding the finite-spin ordered propagator first also gives this factorization, so it includes the instantaneous mixed term. This statement concerns finite-time pulses on the sectors specified here. The conditional finite-gain theorem requires simultaneous diagonalizability, and the mixed theorem supplies neither same-emitter higher orders nor untruncated local matter algebras.

## On-shell response at a fixed exchanged energy in the six-channel parent

There is a stationary proof for an on-shell transition with energy transfers \(+\omega\) to emitter \(A\) and \(-\omega\) to emitter \(B\). Keep the finite box and positive pin, and assume \(|\omega|\) is separated from the positive source-free *limiting* excitation spectrum. Choose two elementary real gain parameters \(\alpha,\beta\), each specifying any fixed complex stiff-row displacement and real slow drive. The corresponding linear spin vertices \(V_{\alpha,R},V_{\beta,R}\) are Hermitian; they can multiply independent Hermitian emitter operators. Other finite matrices follow by the basis decomposition above. The ground expectation of each linear spin vertex is zero by unforced parity.

Let \(A_R=H_R(0)-E_{0,R}\) on the spin ground complement, \(x_{\alpha,R}\) the derivative of the true static normalized ground in parallel gauge at zero, and \(e_{\alpha\beta,R}\) its static mixed energy derivative. Differentiating the eigenvalue equation gives \(V_{\alpha,R}\Omega_R=-A_Rx_{\alpha,R}\). At \(\omega=0\) the static Hessian is the sum of the microscopic mixed contact and the two virtual contributions with denominator \(-A_R\). At nonzero transfer replace the two denominators by \(-(A_R+\omega)\) and \(-(A_R-\omega)\), respectively. Subtracting the zero-frequency value gives this exact coefficient, before multiplication by the emitter transition matrix elements:
\[
\begin{aligned}
 M_R(\omega)={}&e_{\alpha\beta,R}
 +\omega(\langle x_{\beta,R},x_{\alpha,R}\rangle-\langle x_{\alpha,R},x_{\beta,R}\rangle)\\
 &-\omega^2\big[
 \langle x_{\beta,R},(A_R+\omega)^{-1}x_{\alpha,R}\rangle
 +\langle x_{\alpha,R},(A_R-\omega)^{-1}x_{\beta,R}\rangle\big].
\end{aligned}
\]
The contact can grow as \(R^2\). The subtraction cancels it against the associated static virtual term prior to taking any large-capacity limit.

To control the derivatives, use the stationary recursion above for *static real gain parameters near zero*. Its leading ground is the conditional normal coherent state times the displaced pinned tangential ground. Its energy and the reduced tangential resolvent vary smoothly in the parameters by oscillator translation. The normalized approximate eigenpair and its first two derivatives therefore have residual \(O(R^{-M})\) for arbitrarily chosen \(M\). At zero the true spectral gap is uniformly bounded below. Use a fixed-radius resolvent contour surrounding only the ground eigenvalue there. For each finite \(R\) it remains valid in a neighborhood of zero; the size of this neighborhood need not be uniform. The first two derivatives of the resolvent on the contour at zero cost \(O(R^{5/2})\) and \(O(R^5)\). Applying the identity for the action of the resolvent on an approximate eigenvector and integrating the contour shows that the exact ground projection applied to the trial vector agrees with it, with two derivatives, to \(O(R^{-M+5})\). Normalizing and taking the energy-weighted contour gives the same control on the energy and its derivatives. Removing the ground component from each vector derivative fixes the parallel gauge independently of the trial phase. In particular \(x_{\alpha,R}\to x_\alpha\) and \(e_{\alpha\beta,R}\to e_{\alpha\beta}\) with \(O(R^{-1})\) errors, where \(x_\alpha\) and \(e_{\alpha\beta}\) belong to the displaced canonical ground.

On the ground complement the two finite-spin resolvents converge strongly, in the common occupation space, to the corresponding tangential resolvents extended by zero on the normal complement. To see this, first retain only excitations below a fixed high energy avoiding the limiting spectrum. There are finitely many and their cluster projections converge in norm by the source-free parent theorem. Above the cutoff the reciprocal energy denominators are uniformly small. The assumed spectral separation at \(\pm\omega\) controls all remaining denominators. It follows that the displayed on-shell mixed coefficient converges to the expression obtained by substituting the limiting data. The antisymmetric inner product retains the oriented coherent-state contribution \(-2i\omega\,\operatorname{Im}\langle\partial_\alpha\zeta,\partial_\beta\zeta\rangle\). The final resolvents act only on physical tangential components and carry the propagating spin-two pole. This result does not assign a finite value to an exactly resonant finite-box eigenfrequency or establish asymptotic scattering in infinite volume.

## Exact on-shell finite-spin benchmark

Consider a single active collective normal channel with \(\gamma=\Gamma R^2\), and use
\[
 H=\gamma(B-g_A Z_A-g_B Z_B)^\dagger(B-g_A Z_A-g_B Z_B)+f_R(N)+H_A+H_B ,
 \qquad f_R(n)=n-n^2/R+n^3/R^2 .
\]
This is the isotropic guarded slow energy up to a constant. For an initial and final normal vacuum and two distinct matter transitions of energy changes \(+\omega,-\omega\) respectively, let \(X=\langle f|Z_A^\dagger Z_B|i\rangle,\ Y=\langle f|Z_B^\dagger Z_A|i\rangle\). The on-shell mixed Feshbach coefficient at zero gain is exactly
\[
 M_R=\frac{\gamma(\delta_R-\omega)}{\gamma+\delta_R-\omega}X+
     \frac{\gamma(\delta_R+\omega)}{\gamma+\delta_R+\omega}Y,\qquad
 \delta_R=f_R(1)-f_R(0)=1-1/R+1/R^2 .
\]
Indeed the direct term is \(\gamma(X+Y)\). Each linear vertex creates or annihilates exactly one native spin excitation with matrix element one. The two time orderings have intermediate-energy denominators \(-(\gamma+\delta_R\mp\omega)\). For bounded \(\omega\) and large \(R\) they are nonresonant. The finite derivative therefore converges at \(O(R^{-1})\) to \((1-\omega)X+(1+\omega)Y\). Choosing strains \(Z_A=L_A,\ Z_B=iL_B\) with Hermitian \(L_A,L_B\) isolates the imaginary term \(-2i\omega\langle f|L_A L_B|i\rangle\).

The checker uses a full finite-gain Schur complement and differentiates the off-diagonal transition matrix numerically. At \(R=4,12,32,\ \omega=0.63\), and relative source angle \(0.71\), errors against the exact finite formula are below \(2.4\times10^{-7}\). A separate autonomous two-register experiment with fixed complex conditional shifts has loop phase \(-0.28\) radians. At time \(1.7\) the vector-norm errors of the actual coupled evolution against the geometric hopping prediction are \(0.02168,0.00704,0.00263\) at capacities \(8,24,64\). These numerical checks use one normal mode. The cutoff-derivative theorem above covers the original six-channel positive wave at fixed box. [Finite-spin transition and autonomous hopping checks](scripts/tensor_quantum_sourced_spin.py)

The same script evaluates both virtual orderings on the actual \(1\times2\times1\) six-channel spin parent, with coordinate and momentum displacements in the same unit normal direction, \(\omega=0.02\), and no slow drive. This transfer lies below the first excitation at both tested capacities. The full sums over the measured spin levels give \(-0.00097072i\) in dimension 49 and \(-0.02240336i\) in dimension 784. The limiting Berry coefficient is \(-0.04000000i\). The small capacities show a large finite-spin correction.

At coupling proportional to the inverse square root of capacity, noncommuting source operators give a finite fourth-order splitting of the quantum register. [Induced Hamiltonian and its capacity limit](QUANTUM_GAUSS_CURVATURE.md)

## A clock energy transfer tests equality of gravitational charge

A clock can interfere two branches in which one cell gains a unit of energy and a second cell loses it. A positive three-cell Hamiltonian implements this measurement with four equally probable phase readings. Here we attach the spatial scalar constraint to the *diagonal cell energy labels* and ask whether its vacuum retains the bare clock interference. Identifying these labels with the charge entering the scalar constraint is a new physical input. In particular the three-cell energy-sharing Hamiltonian is a different operator from their unperturbed sum. A source proportional to an off-diagonal transition was used in the independent single-rod construction. [Stationary clock, energy levels and conditional length](FIVE_BOND_RELATIONAL_GROUND.md)

Use a periodic cube of side \(L\) in units of one lattice spacing. First take the hard-constraint and large-capacity limit at each fixed box, with the identical canonical normal vacuum of the six-channel parent. For two commuting, static density labels, let \(\sigma_x\) be the change in the density entering \(BQ\), including its coupling. There is no current or momentum displacement in this test. Write \(\widehat\sigma(k)=\sum_x\sigma_xe^{-ikx}\), \(\lambda(k)=4\sum_i\sin^2(k_i/2)\) and \(P_\perp=I-\hat n\hat n^t\), where \(\hat n_i=2\sin(k_i/2)/\sqrt\lambda\) in the staggered frame. Use only nonzero modes. The least-norm static shift has \(\delta Q=-P_\perp\widehat\sigma/(2\lambda)\), since \(DQ=0\) and \(BQ=\lambda\operatorname{tr}(P_\perp Q)\). Its coherent annihilation shift is \(\delta\zeta=\delta Q/\sqrt2\). Thus the magnitude of the factor multiplying a bare inter-branch matrix element is \(e^{-W_L}\), with
\[
 W_L=\tfrac12\|\delta\zeta\|^2
     =\frac{1}{8L^3}\sum_{k\ne0}\frac{|\widehat\sigma(k)|^2}{\lambda(k)^2}.
\]
The factor \(1/8\) includes the two-dimensional trace of the screen projector. Orthogonality or correlations in other degrees of freedom can suppress the measured interference further. The calculation concerns this specific constraint and its isotropic oscillator normalization. The unmodified periodic curvature row has zero sum, so nonzero total charge requires a convention. For the unequal-charge comparison subtract a uniform compensating background separately in each sector. This leaves the nonzero modes exactly as displayed. The result also compares fluctuations about any common neutralizing background when both bare totals agree.

For a fixed localized charge difference of total \(m\ne0\), in three spatial dimensions one obtains
\[
 \lim_{L\to\infty}\frac{W_L}{L}
    =\frac{m^2}{8(2\pi)^4}
      \sum_{n\in\mathbb Z^3\setminus\{0\}}|n|^{-4}>0 .
\]
For \(k=2\pi n/L\) on the centered grid, \(\lambda\ge16|n|^2/L^2\). Dominated convergence applies to the rescaled sum, because \(\widehat\sigma\) is bounded and tends to \(m\) at the origin. For a fixed finite-support neutral difference, \(\widehat\sigma=O(|k|)\). The limiting integrand is then locally bounded by a constant times \(|k|^{-2}\); the sum over \(|k|<\epsilon\), divided by volume, is \(O(\epsilon)\) uniformly up to the first mesh spacing. The resulting infinite-volume overlap is strictly positive.

For a transfer of energy \(\delta e\ne0\) from target \(A\) to clock \(C\), with linear density couplings \(g_A,g_C\), the total difference is \(m=(g_C-g_A)\delta e\). Nonzero bare interference at fixed separation in arbitrarily large boxes therefore requires **equal charge per unit of transferred energy**. For nonlinear charge assignments the same reasoning equates the two actual charge increments. If unit steps can be exchanged between every pair of energy ladders and all their successive levels, all those increments must be equal; additive constants on each ladder are invisible. This gives a conditional equality test, leaving the common coupling, relativistic propagation and the nonlinear field equations undetermined.

At equal couplings and separation \(d\), let \(q=g\delta e\). Take infinite volume before large \(d\). Then
\[
    W_\infty(d)=\frac{q^2|d|}{32\pi}+O(q^2).
\]
Indeed the integral of \(2(1-\cos(k\cdot d))/|k|^4\) over \(\mathbb R^3\) with measure \(d^3k/(2\pi)^3\) is \(|d|/(4\pi)\). This follows by applying the radial Laplacian to the integral, using the Coulomb kernel \(1/(4\pi|d|)\) and its regular origin condition. The difference between \(\lambda^{-2}\) and \(|k|^{-4}\) is integrable on the Brillouin zone, and the continuum tail outside that zone is integrable. These give the bounded remainder. Consequently identical couplings allow finite visibility at each fixed separation, while the bare interference still decays when the two cells are moved arbitrarily far apart. Momentum-space section solves, finite cubes through \(192^3\), and an independent integral over the infinite lattice check both normalizations. At unit \(q\) the secant slope from 72 to 144 lattice spacings is \(0.00994742\), compared with \(1/(32\pi)=0.00994718\). [Reproduce the overlap checks](scripts/tensor_clock_cloud_visibility.py)

A detector that conditionally translates the entire field has a different matrix element: at any finite box a Weyl translation by the difference of the two clouds restores unit normal overlap. For a compact source of the special form \(\sigma=BB^t f\) with compact \(f\), this translation even has a finite-range representative \(\delta Q=-B^t f\), since the divergence annihilates the scalar row's adjoint. Thus the result bounds observables that leave the gravitational field alone. It allows a measurement that includes the field to change visibility. Physical gravitational observables can depend on their long-range dressing in perturbative gravity as well. [Giddings on gravitational dressing](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.100.126001)

### Interference in the selected ground

The three-cell history model gives a direct ground-state version of this comparison. Use its exact resonant exchange and the two histories \(a=|\eta,c_2\rangle\), \(b=|\Omega,c_3\rangle\). The energy labels of \(A,C\) change by \(-1,+1\) between them. Couple the scalar rows to the commuting local densities \(g_i(e_i-e_i^a)\), measured relative to the same fixed reference history \(a\) on the three cells. Keep a positive slow pin \(r\) and no current, stress, or additional linear drive in the spatial field. This is an explicit source assignment in the microscopic Hamiltonian. The spin source is diagonal in these energy labels; the bare exchange between histories is supplied by the separately specified interaction.

After the capacity limit, the tangential ground and the normal zero-point energy are common. For history \(b\) the positive slow spatial energy adds the diagonal shift
\[
 U_L=\frac1{4L^3}\sum_{k\ne0}\frac{(\lambda+r)|\widehat\sigma(k)|^2}{\lambda^2},
\]
whereas this shift vanishes for \(a\). Let \(h_{aa},h_{bb},v=h_{ab}\ne0\) be the *bare* history matrix. Compression in the two conditional normal vacua changes its diagonals to \(h_{aa},h_{bb}+U_L\) and its off-diagonal to \(v e^{-W_L}\). The second occurrence of the overlap enters when the target singlet transition is measured against the clock with the field left unmeasured. The amplitude of its cosine in the actual lower eigenstate is therefore
\[
  {2|v| e^{-2W_L}\over
   \sqrt{(h_{bb}+U_L-h_{aa})^2+4|v|^2 e^{-2W_L}}}.
\]
Each of the four phase readings still has probability \(1/4\), because the target singlets are orthogonal. With the parameters of the three-cell test, \(h_{aa}=0.1125\), \(h_{bb}=1.2425\) and \(|v|=0.0375\). This state is the register ground even allowing all other histories. The two-history block is invariant under the diagonal sources. The positive energy-sharing base costs at least \(0.20\) on its complement and commutes with the conditional displacements. The extra register interaction is positive and the compressed slow field energy, measured from its common vacuum constant, is nonnegative. The trial history \(a\) has energy \(0.1125\) relative to this same constant. Tangential wave excitations add positive energies at finite box and pin.

For equal couplings, finite separation and fixed \(r>0\), both \(U_L\) and \(W_L\) have finite limits, so the expression has a **strictly positive limiting amplitude**. Unequal couplings suppress the amplitude to zero, even if the diagonal energies are retuned to stay degenerate, since the bare readout itself carries at least one factor \(e^{-W_L}\). For a separation of four lattice spacings, both gains equal to one, and pin \(r=0.2\), the limiting amplitude is 0.05448681. Direct summation on the 192-site-per-side cube gives 0.0545857. The statement is about this sequence of ground-state observables, with capacity taken to infinity at each box. It does not require existence of all infinite-volume correlators of the proposed gravity theory. Here the readout is the bare singlet transition of the target. The separate off-diagonally sourced spin length construction has a different readout and coupling.

### A simultaneous finite-spin and volume bound

One can exclude unequal-source bare interference on a class of joint limits without assuming exact coherent state factorization. In a normalized branch \(u_s\) let the positive spin energy bound \(\Gamma R^2\|(CB_R-\eta_s)u_s\|^2\le E_s\) hold with the same normalization as above. This is a bound on the total squared row defect. It suffices that each branch has nonvanishing probability and the joint positive energy has bounded density. Set \(\zeta_s=C^+\eta_s\). Choose the real unit normal \(\ell=(\zeta_s-\zeta_t)/\|\zeta_s-\zeta_t\|\) in position space and \(b=\ell^t B_R\). For \(z_s=\ell^t\zeta_s\),
\[
   \|(b-z_s)u_s\|\le\epsilon_s,\qquad
   \epsilon_s=\|C^+\|\sqrt{E_s/\Gamma}/R.
\]
For the native collective transition \(B_{x\alpha}=R^{-1/2}\sum_r|0\rangle\langle\alpha|_{xr}\) the exact single-copy commutator along \(\ell_x\) is the difference of two positive rank-one terms of norm \(\|\ell_x\|^2\), divided by \(R\). Summing copies and sites gives \(\|[b,b^\dagger]\|\le1\) at every capacity. Thus the norm of \(((b+b^\dagger)/\sqrt2-\sqrt2z_s)u_s\) is at most \((\epsilon_s+\sqrt{1+\epsilon_s^2})/\sqrt2\). Apply this on the two sides of the overlap, subtracting the same Hermitian rod, to obtain
\[
 |\langle u_s|u_t\rangle|\le
 \frac{\epsilon_s+\sqrt{1+\epsilon_s^2}+\epsilon_t+\sqrt{1+\epsilon_t^2}}
      {2\|\zeta_s-\zeta_t\|}.
\]
The same upper bound applies to a matrix element of a contraction on spectator systems that commutes with this rod. Here \(\|C^+\|=O(L^2)\) by the minimum nonzero scalar singular value \(\sqrt2\lambda\), and a localized monopole difference gives \(\|\zeta_s-\zeta_t\|\asymp\sqrt L\). For \(E_s,E_t=O(L^3)\) one gets an upper bound \(O(L^{-1/2}+L^3/R)\). In particular the bare matrix element goes to zero for \(R/L^3\to\infty\). This finite-spin bound is polynomial and requires actual control of branch energies. The exponential rate above was obtained in the ordered coherent-vacuum limit.

### Can the commuting labels be the mobile energy itself?

There is an operator test for extending the static-label construction to an autonomous matter Hamiltonian. On a finite tensor-product lattice let \(H_m=\sum_x h_x\) with bounded local Hermitian energy densities of fixed support radius. The zero-mean scalar source would be \(k_x=h_x-H_m/V\). If **all** \(k_x\) commute on the full matter space and the box is large enough to separate their local currents, then all \(h_x\) commute and each is stationary.

To see this, set \(J_x=i[H_m,h_x]\), which is supported on the union of terms intersecting \(h_x\). At sufficiently distant sites,
\[
              iV[k_x,k_y]=J_x-J_y.
\]
If the left hand side vanishes, these two operators on disjoint tensor factors must both be scalar. Each has trace zero. Choosing a distant partner for every site therefore gives \(J_x=0\), after which \([k_x,k_y]=[h_x,h_y]\) everywhere. Quantitatively, two disjoint traceless Hermitian currents obey \(\|J_x-J_y\|\ge\|J_x\|\): choose an eigenvalue of the other current with the opposite weak sign. Thus at least one commutator of the projected densities has norm at least \(\max_x\|J_x\|/V\). On an eight-site spin ring with singlet projectors for the bond energies, the one-excitation band already exhibits a nonzero such commutator and a moving dispersion \(1-\cos k\). The ferromagnetic ground itself has zero current, illustrating why an assertion only on a single state needs a separate argument.

This test also constrains a stiff holomorphic implementation at fixed box. Suppose \(A_x\) is a fixed real linear combination of commuting collective spin lowerers minus \(k_x\), with the matter and spin factors distinct. Then \([A_x,A_y]=[k_x,k_y]\). At energy bounded independently of \(R\), a penalty \(\Gamma R^2\sum A_x^\dagger A_x\) gives \(\|A_x\psi_R\|=O(R^{-1})\). The finite collective matrices have \(\|A_x\|=O(\sqrt R)\), giving \(\|[k_x,k_y]\psi_R\|=O(R^{-1/2})\). If the reduced matter states have a common strictly positive lower eigenvalue, tracing the square upgrades this to \([k_x,k_y]=0\) on the entire fixed matter space. A family of bounded-energy states whose averaged marginal has that lower bound gives the same result. Hence mobile local energy cannot be represented in this way on a faithful matter sector. The conclusion applies to the literal Hermitian density shifts; momentum-dependent rows, derivative couplings, a restricted matter sector, and noncommuting geometric generators require their own analysis. [Clock transfer and mobile-bond check](scripts/tensor_clock_cloud_visibility.py)

A local imaginary correction to a source gives a further exact test. Set \(Z_x=h_x+i b_x\) for Hermitian bounded local \(b_x\) with \(\sum b_x=0\) and \(k_x=Z_x-H_m/V\). For separated supports the Hermitian part of \(iV[k_x,k_y]\) is still \(J_x-J_y\). The terms \(i[H_m,i b_x]\) are anti-Hermitian. Thus the same disjoint-support argument and norm lower bound exclude commuting rows for mobile energy, even with this correction. This includes a correction proportional to the local energy's time derivative. An interacting geometric row can instead generate the current in its commutator. [Spin-ring tests](scripts/tensor_exchange_lapse_rows.py) · [Operator identity for a local clock](EXCHANGE_CLOCK_SPATIAL_SHIFT.md)
