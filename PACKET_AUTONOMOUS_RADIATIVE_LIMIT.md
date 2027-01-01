# Autonomous spin motion driven by the passive spatial Hessian

Two ordinary fast ground energies can supply a stable spatial spring for the existing kinetic spin register. In the construction below the assembled Hamiltonian is time independent and evolves both the spins and the detector. Its small-amplitude, large-spin, and refinement limits give the canonically normalized free transverse-traceless two-point function. The measurable coframe displacement in this construction has vanishing pole residue unless an additional field normalization is supplied.

## Replacing a prescribed control with a quantum coordinate

Use \(L^3\) periodic sites, spacing \(a=L^{-1}\) on a unit torus, and the active symmetric collective-spin block of capacity \(R\). The wave parent already supplies the collective fields \(Q_i=(B_i+B_i^\dagger)/\sqrt2,\ P_i=(B_i-B_i^\dagger)/(i\sqrt2)\), the fast number-preserving penalty \(D_R=(CB)^\dagger(CB)\), and the onsite occupation guards. The combined lower spatial port has dimensionless real finite-range Hessian \(K_a\). With the real wave \(s_x=\epsilon\operatorname{Re}(S e^{iqx})\), the coefficient of \(\epsilon^2\) per site is \(S^\dagger K_a(q)S/4\). Divide the physical sum of fast energies by \(a\) to use this lattice normalization. [Spin wave parent](TENSOR_WAVE_VOLUME_LIMIT.md) · [Passive positive spatial port](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#a-positive-five-state-ground-energy-from-two-paths-on-a-square)

At each fixed \(L,R\), start with the actual local gapped fast operators \(H_f(u)\) at the chosen coframe coordinates, ordinary hopping sign, selected connection, and passive path pins. Write their flat tensor-product ground as \(\Omega\) and subtract its constant energy. Couple the physical displacement \(u_i=\eta Q_i\) and add
\[
 \eta^2 T_R=\eta^2\left[R^2D_R+
      \tfrac12\sum(P_i^2+rQ_i^2)+\sum_x
       \left(\frac{5rN_x}{2R}+\frac{rN_x^3}{R^2}\right)\right],
 \qquad r=L^{-4}.
\]
This uses the kinetic term from the spin wave parent. The identification of the slow coordinates, the relative clock rate, and the coupling of the two previously separate devices are explicit physical choices.

For the original bounded compact hopping one concrete ordering of an operator-valued local chart function \(H_f(u)-H_f(0)\) is its local Weyl lift. Smoothly extend the local difference with compact support inside the nondegenerate coframe chart and integrate its operator-valued Fourier transform against \(e^{i\eta k\cdot Q}\) by ordinary functional calculus. Only spins on the original finite stencil occur. The compact return and its pinned and transported Gaussian vectors are smooth in Hilbert norm, so this bounded local difference is smooth in operator norm. This defines a self-adjoint Hamiltonian and agrees through order two with symmetric ordering of its actual derivative operators; the choice of extension away from the flat chart drops out. The kinetic spin bandwidth can depend on \(R,L\); take \(\eta\) small at fixed \(R,L\) first.

Let \(V_i=\partial_i H_f(0),\ V_{ij}=\partial_i\partial_j H_f(0)\), \(P_0=|\Omega\rangle\langle\Omega|\), \(G=(H_f(0)-E_0)^+\), and
\(M_{ij}=\langle\Omega,V_i G V_j\Omega\rangle\). The first derivative of the total energy vanishes at flat rods: the integrated linear curvature is a periodic divergence and the path mismatch is squared. The low spin generator at order \(\eta^2\) is
\[
 T_R+\tfrac12\sum_{ij}K_{ij}\,\tfrac12\{Q_i,Q_j\}
 -\tfrac i2\sum_{ij}\operatorname{Im}M_{ij}[Q_i,Q_j],
 \qquad K_{ij}=\langle V_{ij}\rangle-2\operatorname{Re}M_{ij}.        \tag{1}
\]
In particular the static spring is inferred from the fast Hamiltonian; it need not be inserted separately. Expanding the resolvent around the gapped ground cluster or solving its high component to first order gives the virtual contribution \(-\sum M_{ij}Q_iQ_j\). The direct rotation between the two low projectors is \(I+O_{L,R}(\eta)\); the low generator remainder is \(O_{L,R}(\eta^3)\). Duhamel then gives \(O_{L,R,T}(\eta)\) state-norm error for the full evolution on the initial fast ground through times \(T/\eta^2\). The complete microscopic low spectrum has the same second-order limit. [Direct rotation construction](https://arxiv.org/abs/1105.0675)

Only components at the same site contribute to the last term of (1). In the symmetric occupation representation,
\[
 [Q_{x,a},Q_{x,b}]=(E_{ab}-E_{ba})/(2R),\qquad E_{ab}=a_a^\dagger a_b .
\]
These corrections preserve \(N\) and have absolute quadratic form bounded by \(C_L N/R\). A real fast matrix susceptibility has zero such correction. A complex example in the checker gives a projected evolution error \(0.36298\) when one omits the correction and \(0.000520\) when one includes it.

## A microscopic positive path operator with noncommuting spin controls

The positive five-state device can instead be assembled with ordinary controlled unitaries, with no chart cutoff for this part. Take the actual linear flat Cartan map for each link \(r_{i,c}(Q)\); higher-order choices for this link do not enter the squared path mismatch. Use the spinor edge
\[
 g_i=\exp[-i\eta\textstyle\sum_c r_{i,c}(Q)\otimes\sigma_c/2]
\]
and form its two ordered paths \(U,V\) around the elementary square. Each unitary acts on the spins and a carried two-component spinor. With a normalized Bell pair define \(\Phi_U\psi=(U\otimes I)(\psi\otimes\mathrm{Bell})\). This map is an isometry even when the spin entries of different edges fail to commute. With \(w=2\kappa a/\Delta\), define \(A\psi=\sqrt{1-w}\psi\oplus\sqrt w\,\Phi_U\psi\) and \(B\) with \(V\). The time-independent, positive local device is \(\Delta(2I-AA^\dagger-BB^\dagger)\).

At \(\eta=0\) its ground isometry is \(C=A(0)=B(0)\), with gap \(2\Delta\). The leading cost of a perturbed zero-space vector is the minimized sum of the two squared perpendicular displacements. Completing the square gives the effective operator
\[
 \frac{\Delta}{2}(A'-B')^\dagger(1-CC^\dagger)(A'-B')
 =\frac{\Delta w}{8}\sum_c L_{ij,c}(Q)^2
 =\frac{\kappa a}{4}\sum_c L_{ij,c}(Q)^2 .
\]
Here \(L_{ij}\) is the linearized difference of the two ordered paths. It is real and linear in the spin coordinates. The three Bell states \((\sigma_c\otimes I)\mathrm{Bell}\) are orthonormal and perpendicular to \(\mathrm{Bell}\). This gives the middle equality, with no imaginary commutator contact. At finite volume any sum of such independent fast pins has additive second-order response, since a single derivative excites only one of their initially independent fast sites. A direct two-flavor spin test with genuinely noncommuting edge controls evolves the entire positive five-state device; its low evolution error decreased from \(0.003888\) at \(\eta=.3\) to \(0.000281\) at \(\eta=.0375\).

There is also an all-orders single-coordinate example on the alternative shared Cartan bond. Let the two fitted cells be flat, and let the only varying backward neighbor have rods \(\operatorname{diag}(e^u,e^{-u},1)\). Two off-diagonal fast coordinates see \(b_0=(1-e^u,e^{-u}-1)\), \(b_1=0\), and \(M^tM=I\) on these coordinates. In units \(\kappa a=m=\hbar=1\) their frequencies are \(\sqrt2\); after the specified cancellation of their zero-point energies their joint energy is \(|b_0|^2/4=u^2/2+O(u^4)\). Insert \(u=\eta Q_R\) directly in the two exponentials by single-operator functional calculus. Adding \(\eta^2P_R^2/2\) gives \((P_R^2+Q_R^2)/2\) in slow time. The full spin and two-oscillator check, with five levels per fast mode, gave low evolution error \(0.000871\) at \(\eta=.0275\). At this order the oscillator calculation needs only the vacuum and one-excitation tangents. [Executable microscopic tests](scripts/tensor_packet_autonomous_hessian.py)

## Stability outside the TT sector and the finite-spin limit

Let \(\Pi\) be the real one-particle projector onto \(\ker C\). Assume the certified passive spring gain so \(\Pi K_a(q)\Pi\ge c\ell(q)\Pi\) with \(c>0\) independent of the mesh, where \(\ell(q)=4\sum_i\sin^2(q_i/2)\). The entire six-component Hessian satisfies \(\|K_a(q)\|\le A\ell(q)\) uniformly: the coframe-dependent curvature terms either have two undivided spatial differences or are products of two one-difference rotations, the true-level mixing and path square have four such differences. In particular \(K_a(0)=0\). Completing the square between TT and normal components gives
\[
 K_a(q)\ \ge\ \tfrac c2\ell(q)\Pi-C\ell(q)(1-\Pi)
\]
with a mesh-independent constant \(C\). This step permits an indefinite conformal stiffness away from the physical sector.

The least positive eigenvalue \(g_L\) of \(C^\dagger C\) is bounded below by \(c_0L^{-4}\). Write \(\|B\psi\|\) for the norm of the entire column of lowered states. Then
\[
 \|(1-\Pi)B\psi\|^2\le\langle D_R\rangle_\psi/g_L,\qquad
 \|(1-\Pi)B^\dagger\psi\|^2
 \le\|(1-\Pi)B\psi\|^2+C L^3\|\psi\|^2 .
\]
In the second inequality commute the raising and lowering fields and use reality and symmetry of the real-space projector. The commutator is onsite and its entries are uniformly bounded at finite capacity. Each of the \(L^3\) diagonal six-by-six blocks of the projector has norm at most one. Since \(\ell\le12\), the same bounds control the negative part of the spring in (1). The original onsite kinetic and guards give \(3rN/4+3rL^3\) from the collective occupation identity. Altogether, on active symmetric blocks, for sufficiently large \(R\) at fixed \(L\),
\[
 H_{\rm eff}\ge (R^2-C/g_L)D_R+(3r/4-C_L/R)N-C L^3 .
\]

Consequently the finite-spin number localization and exact kernel isometry apply also to this passive spring. Here are details for the ordered limit. On a fixed finite occupation cutoff the finite-spin matrix elements converge to the canonical ones, the on-kernel isometry tends to identity, and the orthogonal constraint has gap tending to infinity like \(R^2 g_L\). The contact in (1) vanishes on the cutoff. The displayed lower bound controls the high-number tail, so min-max and the finite-number core give the spectrum and evolution of the compressed canonical quadratic Hamiltonian. Each nonzero \(q\) has two oscillator frequencies from \((r+\Pi K_a\Pi)^{1/2}\). Frozen normal oscillators contribute only a constant. The six homogeneous modes have frequency \(\sqrt r\) and are kept out of the radiative readout. These are statements in the active symmetric sector. [Finite-spin kernel isometry and spectral argument](HOLOMORPHIC_TENSOR_PHASE.md)

Unbounded field insertions can be handled before removing the mesh. At fixed \(L\), let \(\psi_R\) be an effective low ground state and \(w_n=e^{\alpha\min(n,M)}\) in total occupation sector \(n\). The unbounded constraint term preserves \(n\). The remaining number-changing bands have \(|n-n'|=2\) and operator norm bounded by \(C_L(n+2)\) uniformly in \(R\). In the ground eigenvalue equation the double-commutator identity bounds the quadratic form of \(H_{\rm eff}-E_R\) on \(w\psi_R\) by \(C_L\sinh^2(\alpha)\langle w\psi_R,(N+1)w\psi_R\rangle\), since \((w_n-w_{n'})^2/(w_n w_{n'})\le4\sinh^2\alpha\). Choose \(\alpha>0\) small relative to \(r\) and use the coercive occupation bound. Splitting off number sectors below a fixed \(L\)-dependent threshold yields \(\sup_{R,M}\|w\psi_R\|<\infty\) for all sufficiently large \(R\). Thus \(Q_R(f)\psi_R\) converges in norm to \(Q(f)\Omega_{\rm can}\), including its canonical normal component if \(f\) is not physical. For TT test modes the latter component vanishes. Since the spin is finite dimensional at fixed \(L,R\), the preceding \(\eta\to0\) cluster limit also transfers the microscopic two-point function for such bounded-at-fixed-cutoff insertions.

## Refinement of the two-point function

Use centered nonzero modes \(q=2\pi m/L\) and identify the two TT spaces by the native component phases and transverse rotation from \(d_i=2\sin(q_i/2)\) to \(m_i\). At bounded \(m\) this identification tends to the continuum TT projector. The spring is \(\ell I+O(\ell^{3/2})\) on the TT space as \(q\to0\), uniformly in \(a\). In slow time \(Lt\) both rescaled frequencies \(\omega_{L,\alpha}=L\sqrt{r+\lambda_\alpha(K_a|_{\rm TT})}\) tend to \(2\pi |m|\). For \(|m|\ll L\),
\[
 |\omega_{L,\alpha}-2\pi|m||\le C(|m|^2/L+L^{-2}/|m|).
\]
Thus the phases converge uniformly on bounded times for \(|m|=o(\sqrt L)\). The global ellipticity gives \(\omega_{L,\alpha}\ge c'|m|\) on the whole centered Brillouin zone.

For a unit-\(\ell^2\) lattice Fourier mode define the canonical macroscopic field \(\Phi_m=L^{-1/2}Q_R(m)\). After the inner \(\eta\to0,\ R\to\infty\) limits its ground two-point matrix at time \(Lt\) is the TT block \(e^{-it\omega_L}(2\omega_L)^{-1}\) transported as above. It converges to
\[
 \frac{e^{-2\pi i |m|t}}{4\pi |m|}\,\Pi_{\rm TT}(m).
\]
The lower bound on \(\omega_L\) gives convergence by dominated summation for zero-mean smearings satisfying \(\sum_{m\ne0}\|\widehat f(m)\|^2/|m|<\infty\), sampled by Fourier restriction and projected to native TT. This avoids any choice of basis at a polarization degeneracy. For any countable collection of such tests and fixed compact time intervals one can choose a diagonal sequence of \(R(L)\) and sufficiently small \(\eta(L,R(L))\) realising the successive limits. No mesh-independent experimental running time is established. For three finite Fourier modes the checker found two-point matrix error \(1.88\,10^{-2}\) at \(L=64\) and \(5.43\,10^{-6}\) at \(L=4096\), using an illustrative gain \(\kappa=4\).

**Metric normalization.** The above is a propagator for the rescaled tangent field. The volumetrically averaged Fourier coefficient of the actual linear coframe displacement \(u_x=\eta Q_R(x)\) on the fixed physical torus is
\[
 \widehat u_m=L^{-3/2}\eta\,Q_R(m)=(\eta/L)\Phi_m .
\]
Its pole residue therefore scales as \((\eta/L)^2\) on the indicated small-displacement/refinement sequence. A physical normalization with nonvanishing Newton coupling, an independently selected spin–coframe interaction, and dynamics satisfying the nonlinear lapse and shift constraints are still needed to make this a microscopic derivation of general relativity.

This estimate fixes the *physical* volume to one and the macroscopic time to \(Lt\). In a box whose physical volume grows at fixed spatial spacing, even an ordinary field has a \(1/V_{\rm phys}\) variance in its volumetrically averaged nonzero Fourier coefficient. Its intensive structure factor multiplies that coefficient variance by \(V_{\rm phys}\). The powers of \(L\) from the fixed-torus refinement may not be transferred to that convention without specifying physical wavelengths and time units.

There is a separate bound for any proposed uniformly bounded-variance lattice coframe on the unit physical torus. Center its components and normalize \(\widehat h_m=L^{-3}\sum_x e^{-2\pi i m x/L}h_x\). Parseval gives
\[
 \sum_m\sum_\alpha\langle\widehat h_{\alpha,m}^\dagger
                       \widehat h_{\alpha,m}\rangle
 =L^{-3}\sum_{x,\alpha}\langle h_{\alpha,x}^2\rangle .
\]
If even one helicity has a positive massless spectral pole of residue at least \(Z\) up to physical momentum \(\Lambda\), its equal-time contribution through a spherical cutoff is at least \(\sum_{0<2\pi|m|\le\Lambda} Z/(4\pi |m|)\sim Z\Lambda^2/(8\pi^2)\). This applies to cutoffs inside the Brillouin zone as \(\Lambda\) grows. A finite physical band of graviton modes is compatible with bounded site variance. A uniform positive residue through an arbitrarily increasing physical cutoff requires growing site variance or a field renormalization.

## A growing block and the one-graviton pole

On the unit physical torus let \(q=2\pi m/L\ne0\) be a centered lattice momentum, \(v\) a unit physical polarization including its staggered component phases, and \(D\) any selection of the six equal-time coordinate components within a cube of radius \(b\ge1\) lattice sites. Write \(v_D=(e^{iqx}v)|_D\) and \(C_D\) for the restricted Gaussian vacuum covariance. Uniformly in the mesh and polarization,
\[
 v_D^\dagger C_D^{-1} v_D\ \le\ C b^2(1+b|q|),\qquad
 Z_F(m)\ \le\ C_m\,\operatorname{Var}(F)\,(b/L)^2
 \quad\text{at fixed }m.                                             \tag{2}
\]
Here \(Z_F=2\omega_{\rm phys}|\langle1_m|\widehat F_m|0\rangle|^2\) and \(\widehat F_m\) is the physical Fourier average of translates of the same possibly nonlinear measurable block readout. The second bound follows by regressing the linear one-particle wavefunction on the block coordinates and applying Cauchy–Schwarz, giving \(\operatorname{Var}(F)v_D^\dagger C_D^{-1}v_D/L^2\). Thus a **submacroscopic** block \(b=o(L)\) cannot give finite graviton residue at any fixed nonzero physical momentum when its variance stays bounded. This concerns coordinate observables of the Gaussian tangent vacuum in the ordered limits. General measurements of time histories, momenta, or an interacting microscopic vacuum require their own analysis. [Gaussian regression in the finite stencil](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md#a-nonlinear-local-coframe-readout-and-the-one-graviton-pole)

**A local operator that produces exact constrained extensions.** With \(d_j=2\sin(k_j/2),\ \ell=|d|^2,\ p_{ij}=e^{i(k_i+k_j)/2}\), set \(B=\ell I-dd^t\). In symmetric-tensor coordinates the symbol of \(\mathcal D=\ell^2\Pi_{\rm TT}\) is
\[
  H\ \longmapsto\ p\odot\left[B\widetilde H B-
                 \tfrac12 B\,\operatorname{tr}(B\widetilde H)\right],
 \qquad \widetilde H=\bar p\odot H ,
\]
where \(\odot\) multiplies entries. At zero the symbol is zero. It is a finite Laurent stencil in the ordinary site translations. For example, in a term with four factors \(d_i d_j d_u d_v\) the component multiplier \(p_{ij}\bar p_{uv}\) combines these factors as \((e^{ik_i/2}d_i)(e^{ik_j/2}d_j)(e^{-ik_u/2}d_u)(e^{-ik_v/2}d_v)\), each a Laurent polynomial. Kronecker deltas in the other terms identify paired indices and leave only such paired factors or integer powers. All entries vanish to order four at zero, so every polynomial in the site coordinates of total degree at most three is annihilated. The output is in the exact constrained subspace on every momentum. [Staggered component conventions](scripts/compact_tensor_constraint_audit.py)

The restricted quadratic precision \(v_D^\dagger C_D^{-1}v_D\) equals the minimum of \(\langle Y,C^{-1}Y\rangle\) over full fields agreeing with \(v_D\). This follows by completing the square, or by using the minimizing extension \(Y=C\,{\rm res}_D^\dagger C_D^{-1}v_D\). Construct a competing extension in the TT subspace. For \(b\) smaller than a fixed fraction of \(L\), use a smooth compact sampled window \(\chi_b\) supported on a cube of radius \(O(b)\) and equal to one on \(D\) plus the fixed stencil buffer. Center the lifted coordinates \(x\) on the cube. When \(b|q|\le1\), put
\[
 A(x)=\chi_b(x)v\,\frac{e^{iq\cdot x}-\sum_{j=0}^3(iq\cdot x)^j/j!}{\ell(q)^2},
 \qquad Y=\mathcal D A .
\]
The buffer and the vanishing stencil moments imply \(Y=e^{iqx}v\) on \(D\) exactly, since \(\mathcal D(q)v=\ell(q)^2v\). On the window, the continuous expression sampled for \(A\) has \(j\)-th derivatives \(O(b^{4-j})\) for \(0\le j\le5\). This follows from Taylor's remainder, \(\ell(q)\asymp |q|^2\), and the cutoff derivative bounds \(O(b^{-j})\). Apply the four vanishing moments to \(A\) and its first derivatives. The result and its lattice gradient have pointwise norm \(O(1)\) and \(O(1/b)\) and support of volume \(O(b^3)\). In particular \(\|Y\|_2\le Cb^{3/2}\), \(\|\nabla_{\rm lat}Y\|_2\le Cb^{1/2}\).

On TT fields ellipticity and the upper spring bound give
\[
 \langle Y,C^{-1}Y\rangle
 \le C\{\sqrt r\,\|Y\|_2^2+\|Y\|_2\,\|\nabla_{\rm lat}Y\|_2\}.
\]
For \(r=L^{-4}\) this is \(O(b^2)\). Frozen normal vacuum noise is unnecessary for the upper estimate: the trial extension already satisfies all the constraints. If \(b|q|>1\), omit the subtracted polynomial. The same windowed plane potential has derivatives \(O(|q|^{j-4})\), giving \(\|Y\|_2\le Cb^{3/2},\ \|\nabla_{\rm lat}Y\|_2\le C |q|b^{3/2}\). If \(b\) is comparable to \(L\), the full plane wave itself costs \(O(L^3[|q|+\sqrt r])\) and gives (2).

**The effect of the homogeneous oscillators.** With all six homogeneous variances \(L^2/2\) retained, subtract the Taylor polynomial through degree four in \(A\). Its additional image on the block is the bounded constant \(v_0=\ell(q)^{-2}\mathcal D_4(q)v\), where \(\mathcal D_4\) is the degree-four Taylor symbol. Add \(v_0\) as a global homogeneous field at cost \(2L\|v_0\|^2\). The local part and its gradient now gain one factor \(O(|q|b)\). For \(b|q|\le1\) this sharpens the upper bound to \(C\min(b^2,L+|q|^2 b^4)\). If the homogeneous modes are fixed, the degree-three construction above still works, since its compact TT extension has zero global mean. No homogeneous-mode improvement is claimed in that ensemble.

**Sharpness for full cubes.** Suppose all six coordinates are observed on a full cube of radius \(b\), and the normal covariance and homogeneous modes are those above. When \(b|q|\le1\), the improved bound has the correct order. In the dual variational problem use a nonnegative sampled smooth interior bump of diameter comparable to \(b\) times \(v\) as a test. Its overlap with the plane is at least \(c b^3\) by restricting the bump to a small fixed fraction of the radius. On each nonzero momentum the covariance norm is at most \(C/|k|\). Repeated finite summation by parts bounds the bump's unitary Fourier coefficient by \(C_N b^3L^{-3/2}(1+b|k|)^{-N}\). Summing nonzero momentum shells costs \(O(b^4)\) in the covariance and the homogeneous term adds \(O(b^6/L)\). This yields a precision lower bound \(c\min(b^2,L)\). Taking the difference of two copies of the bump separated by \(s\asymp b\) along the largest component of \(q\) removes the homogeneous term, leaves covariance \(O(b^4)\), and gives overlap at least \(c|q|b^4\). The additional lower bound \(c|q|^2b^4\) gives the claimed order when combined with the first one. Cube radii and shifts can be rounded with fixed constants; bounded \(b\) follows by using a single-site test.

For \(b|q|\ge1\), the order for a full cube is \(b^3|q|\). Take \(g=e^{iqx}v\) on an inner cube and take the dual test \((1-T_j^s)g\), shifting in the largest momentum direction so that both terms stay inside the block. One can choose an integer \(s\le C/|q|\) with \(|1-e^{isq_j}|\ge c>0\). In the crossover region \(b|q|\asymp1\) a shift comparable to a fixed fraction of the cube width works. The overlap is \(\gtrsim b^3\). Since \(|1-e^{isk_j}|^2/|k|\le Cs\) and the homogeneous component cancels, the covariance is \(O(s\|g\|_2^2)\). This gives the matching lower bound. In particular a momentum-independent \(O(b^2)\) bound extending to checkerboard modes would be false.

[The block calculation](scripts/tensor_packet_block_capacity.py) verifies the finite native stencil, its polynomial moments, the exact matching of the compact extensions, and their Fourier constraint. For the scalar-dispersion spin wave with frozen normals it also forms and inverts the full six-component restricted covariance. At \(L=43,\ b=3,\ m=(1,1,0)\) the dimensionless block precision was \(157.936\). The explicit compact cutoffs give generous variational upper bounds; the powers in (2) follow from the uniform derivative estimates.
