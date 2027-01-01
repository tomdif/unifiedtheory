# What a quantum lapse register measures in the Lorentz packet vacuum

Two positive readings of a local quantum clock can detect the homogeneous scalar constraint by destructive interference. Requiring coherence for a continuous interval of readings gives a stronger condition at any fixed spacing. Every spatial spin holonomy seen by that clock must be the identity. Both conclusions follow from the same packet Hamiltonian and its true lower eigenvalue. They concern fixed spatial rods and links with zero shift. Quantized evolving spatial geometry would require an additional invariance proof.

## The unmodified flat pin

Use the Gaussian port in [the Lorentz packet construction](FOUR_SPIN_CROSSED_EXCHANGE_KINETIC.md). The time rod at a spatial plaquette is \(N I_2\), up to its orientation sign. In real coordinates set \(q=\operatorname{vec}_{\mathbb R} I_2\), with \(|q|^2=2\). The active normalized Gaussian has center \(Nq\) and momentum \(p\) fixed by the second rod. The tagged packet is \(\Omega_N=\sqrt{1-w}\,|0\rangle\oplus\sqrt w\,f_N\), with \(w=a^2\). At identity holonomy the entire local Hamiltonian is \(H_N=\Delta(1-\Pi_N)\), where \(\Pi_N=|\Omega_N\rangle\langle\Omega_N|\) and \(\Delta=a^{-4}\).

For \(N\ne M\) its two exact vacuum rays have overlap
\[
c=\langle\Omega_N,\Omega_M\rangle=1-w+w e^{-|q|^2(N-M)^2/4}<1.
\]
The normalized time average of \(\exp(-itH_N)\) projects onto \(\Pi_N\). The projections at two different rates have zero common range. The best simultaneous pin energy is \(\inf\operatorname{spec}[(H_N+H_M)/2]=\Delta(1-c)/2\). Averaging the microscopic force \(\partial_N H_N\) also loses the flat vacuum. In the given Gaussian phase \(\langle\Omega_N,\partial_N\Omega_N\rangle=0\) and \(\|\partial_N\Omega_N\|^2=w|q|^2/2\). Consequently
\[
\langle\partial_N H_N\rangle_{\Omega_N}=0,\qquad
\|(\partial_N H_N)\Omega_N\|=\Delta\sqrt{w|q|^2/2}.
\]
The two nonzero eigenvalues of \(\partial_N H_N\) are the positive and negative of this norm. Its zero spectral projection annihilates \(\Omega_N\). Internal Lorentz symmetry preserves the proper length \(N\) of the time rod.

## A two-reading clock and the exact finite constraint

Introduce orthogonal clock readings \(N_-,N_+>0\). At fixed rods and links let \(|\pm;g_\pm\rangle\) denote their tagged, normalized product ground states of all the ports in one cell, with energies \(E_\pm\). A unitary involution exchanges these two states. On their span its even projection is Haar averaging over \(\mathbb Z_2\). Relative rephasing of the two ground vectors just changes the clock basis. The controlled Hamiltonian is the direct sum of the two actual microscopic Hamiltonians. Starting in the even state, the probability of entering the odd sector is exactly
\[
p_{\rm odd}(t)=\sin^2 [(E_+-E_-)t/2]\qquad(\hbar=1).
\]
The even state survives for all times precisely when \(E_+=E_-\). Merely compressing the Hamiltonian onto the Haar singlet returns \((E_++E_-)/2\) for every configuration. Requiring exact dynamical survival of the singlet adds a selection rule. The unmodified system has no native swap symmetry when these two energies differ.

On a homogeneous cell let \(s_i>0\) be spatial rod lengths, \(b_i\) the boosts in \(g_i=\exp(a b_i\sigma_i/2)\), and \(E_a(N)\) the sum of the three oriented spatial port ground energies. The temporal ports are lapse independent here. The existing smooth small-loop expansion gives, locally in \(C^1(s,b)\) for fixed distinct rates,
\[
\frac{E_a(N_+)-E_a(N_-)}{a^3(N_+-N_-)}
  \longrightarrow C(s,b)=s_3 b_1b_2+s_1 b_2b_3+s_2 b_3b_1.
\]
At each regular point of \(C=0\) there is a nearby exact finite-spacing two-reading dark surface, a graph over the other coordinates. Indeed, choose a coordinate with nonzero derivative and a neighborhood where that derivative has constant sign bounded away from zero. The same holds for the finite difference at small \(a\). Its opposite signs on the two ends of a short transverse interval prove existence, and the derivative bound gives uniqueness. With \(s_i=1\), \(b=(-2,3,6)/7\), this derivative with respect to \(b_1\) is \(9/7\).

## Why an interval of lapse symmetry enforces spatial flatness

Allow a compact angle clock with \(N(\theta)=N_0+\epsilon\cos\theta\), where \(0<\epsilon<N_0\). Identify its true instantaneous ground lines by continuous unitary transport over the interval in \(N\). The angle path retraces the same interval, so a periodic frame exists. In this exact band the controlled Hamiltonian multiplies by \(E_a(N(\theta))\). In that frame the Haar projection onto the translation-invariant clock functions selects the constants. The squared norm of the generator's leakage out of the singlet is \(\operatorname{Var}_\theta E_a(N(\theta))\). Thus exact survival is equivalent to a constant energy over the full positive interval of readings.

For one spatial port let \(W\in SL(2,\mathbb C)\), \(L\) the real matrix of left multiplication by \(W^{-1}\), and \(K=I+L^TL\). Write \(x=K^{-1}(q+L^Tq)\), \(y=(L^T-I)p\). Direct Gaussian integration gives
\[
\langle f_N,T(W)f_N\rangle=d\,e^{-A N^2+i B N},\quad
A=\tfrac12(|x-q|^2+|Lx-q|^2),\quad B=y^Tx,\quad
d=\frac{16\,e^{-y^TK^{-1}y/2}}{\sqrt{\det K}}>0 .
\]
The orientation sign is absorbed in \(q\). The unitary overlap at \(N=0\) gives \(d\le1\). Also \(A=0\) requires \(Lq=q\). Since the time rod \(q\) represents an invertible matrix, this is equivalent to \(W=I\).

For \(W\ne I\), the tagged return \(c=1-w+w d e^{-A N^2+iBN}\) is real at \(N=0\) and tends to a real value at \(N\to\infty\). Those two values satisfy \(c_0=1-w+wd>c_\infty=1-w>0\). The two-dimensional ground block at real \(c\) gives the energy
\[
e(c)=\tfrac12\left[\Delta-\sqrt{\Delta^2+(1-c^2)/a^2}\right].
\]
It is strictly increasing on \(0<c\le1\). Therefore every nonidentity spatial port, regardless of the orientation of its curvature, has \(E_{a,W}(0)>E_{a,W}(\infty)\). An identity port has energy zero for every \(N\).

For \(0<a<1\) all these ground energies are real analytic in \(N\). The exact two-level square root has no level crossing because \(\Delta=a^{-4}>1/a\) and \(|\operatorname{Im}c|/a\le1/a\). If the sum over the spatial ports is constant on any open positive interval, real analyticity extends the identity to all \(N\). Evaluating its two endpoints gives a contradiction as soon as one \(W\ne I\). Hence **the exact interval-clock singlet at fixed spacing survives for all times if and only if every participating spatial holonomy is the identity**, for the stated Hamiltonian with any lapse-independent terms that add a constant to this band energy. The argument uses \(N=0\) and \(N\to\infty\) only to test an analytic identity. The clock itself samples a bounded interval bounded away from zero.

## What changes when the continuum limit is taken first

In the limiting affine model with independent compact clocks,
\[
H(\theta)=H_0+\sum_x(N_0+\epsilon\cos\theta_x)\,C_x ,
\]
the functions \(\sqrt 2\cos\theta_x\) are orthonormal under product Haar measure. On a constant clock vector with geometry component \(\psi\), let \(P\) be the product Haar projection. Then
\[
\|(1-P)H\psi\|^2=(\epsilon^2/2)\sum_x\|C_x\psi\|^2 .
\]
This holds on the common domain even for noncommuting \(C_x\). Instantaneous leakage vanishes exactly on the joint zero space. Permanent survival also requires preservation under \(H_0\) along the evolution. This formula explains how a local quantum clock could test the scalar charge if the actual dynamics had exact affine lapse dependence. The packet calculation shows that imposing the exact clock selection before taking the continuum limit gives spatially flat configurations. At finite spacing a two-reading clock selects a weaker, rate-dependent condition. A microscopic reason for selecting, preparing, and transporting a common constraint space of evolving geometries is still needed.

The [reproducible test](scripts/tensor_lorentz_packet_lapse_projection.py) compares the analytic Gaussian return with the original eight-dimensional integral and checks the flat-pin spectrum, the dark Kasner roots, and the third positive reading. For \(N_\pm=0.7,1.3\), at \(a=0.2,0.1,0.05\) the exact roots in \(b_1\) are \(-0.28618238,-0.28584661,-0.28574810\), approaching \(-2/7\). Adding the middle reading \(N=1\) at these roots splits the ground energy densities by \(6.109\times10^{-6},3.204\times10^{-7},1.813\times10^{-8}\), respectively.

## A signed microscopic port readout before the quantum clock returns

There is a way to couple to a signed charge without preparing the geometry-dependent port ground. In a static cell take the three true spatial ports at time rod \(u\) and a second set at zero time rod. Denote their respective tensor-sum Hamiltonians by \(H(u),H(0)\), their ground energies by \(E(u),E(0)\), and the product of the six inert Lorentz singlets by \(v\). At \(t_0=2\pi a^4\), form the unitary \(V=\exp[-it_0(H(u)\otimes1-1\otimes H(0))]\). The self-adjoint oriented hopping and its fixed inert matrix element are
\[
K=\frac{V^\dagger-V}{2it_0(1-a^2)},\qquad
k(u)=\langle v,Kv\rangle=E(u)-E(0)+O(a^6).
\]
The estimate is uniform over the rods and spin holonomies for sufficiently small \(a\). The unitary, its inverse and their signed hopping enter as microscopic controls.

To prove it, put \(w=a^2\). For one port the diagonal entry in the ground/transport plane is \(d=O(a)\) uniformly since the inert component contributes a real \(1-w\). The off-diagonal magnitude \(h=\sqrt{1-|c|^2}/(2a)\) is bounded because \(|c|\ge1-2w\). Diagonalizing across \(\Delta=a^{-4}\) tilts the bare pinned line by an angle \(O(a^4)\). The inert vector has bare line probability \(1-w\) and perpendicular norm \(\sqrt w\). Thus its true lower-level probability is \(1-w+O(a^5)\), including the interference term. Removing the integer gap periods leaves three spectral numbers: \(E=O(a)\), \(d-E=O(a^4)\), and \(0\). The upper two together have probability \(O(a^2)\). The inert mean after removing the periods is \((1-w)E+O(a^6)\). The six signed means add even when the cell ground energies cancel. All six-port residual sums have magnitude \(O(a)\), so replacing a residual \(s\) by \(\sin(t_0s)/t_0\) costs \(O(a^{11})\) in operator norm. A single rank-one fixed-tag pin with reflection \(2|v\rangle\langle v|-1\) can isolate the matrix element by averaging \(K\) with its reflected conjugate.

Suppose now that finitely many possible classical rod/link configurations label a quantum register, and the ports are diagonal controls in this basis. The signed hopping restricted to its fixed inert sector multiplies by \(k(u)\). For any geometry-band projector \(P\), compression \(P k(u)P\) differs from \(P[E(u)-E(0)]P\) in operator norm by \(O(a^6)\). On a fixed spatial volume the sum of these errors is \(O(a^3)\). In the example below an explicit geometry hopping Hamiltonian realizes the needed projector. Conjugating the signed hopping by actual pin half-periods and summing the conjugates specifies an exact finite Hamiltonian. A single product of pulses and evolutions only approximates evolution under that sum.

## Four noncommuting quantum probes and a mobile neutral pair

Choose the four unit vectors \(n_r\) along \((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\). Each vector is normalized to unit length. For a four-site register let \(V_{r\alpha}=\langle n_r,+|\alpha\rangle/\sqrt2\), where the ket is the positive eigenvector of \(n_r\cdot\sigma\). Then \(V^\dagger V=I_2\). The actual positive hopping pin \(G(I_4-VV^\dagger)\), \(G>0\), has a two-dimensional ground space. Its half-period gives the exact reflection \(2VV^\dagger-I_4\). Its off-diagonal hopping magnitudes all equal \(G/(2\sqrt3)\); the phases are fixed by the chosen spinors. In this band a site multiplication by \(3n_{r,i}\) compresses to \(\sigma_i\) because \(\sum_r n_{r,i}n_{r,j}=4\delta_{ij}/3\). This finite spinor construction uses the tetrahedral quantum measurement. [Renes, Blume-Kohout, Scott and Caves](https://arxiv.org/abs/quant-ph/0310075)

Take two such registers per arm. For label \((r,s)\) set \((h,x,y)=3n_r,\ z=3n_{s,3}\). With unit spatial rods use an \(xy\) loop \(W=\exp(a^2 X)\) with boost \((y,-x,0)\) and rotation \((0,0,-h)\), a \(yz\) loop with boost \((0,z,0)\), and an identity \(zx\) loop. These are specified local control data. Their signed packet energy divided by \(a^3\) tends to \(h u^0+xu^1+yu^2+zu^3\). Indeed the actual packet moment for \(v=(0,\mathbf v)\) is \(-B=-u^0\mathbf j\cdot\mathbf v+\mathbf k\cdot(\mathbf u\times\mathbf v)\). Read the time rod \(e_0\) and the three future timelike rods \(e_0+0.4 e_i\). Apply both register reflections and the inert-tag reflection to the signed hopping before forming the clock return. The pin ground sectors are then reducing subspaces, so the four restricted signed operators \(Q_A\) act on the same four-dimensional band. Subtracting the first reading from the latter three and dividing by \(0.4\) gives the four limiting matrices, in units \(a^3\),
\[
\sigma_x\otimes I,\quad \sigma_y\otimes I,\quad
\sigma_z\otimes I,\quad I\otimes\sigma_z .
\]

For each finite charge, the uniform clock gives
\[
F_M(Q_A)=I-\left|M^{-1}\sum_{n=0}^{M-1}e^{-int_0 Q_A}\right|^2 .
\]
On \(|d|\le C a,\ M t_0\sim a^{-7/4}\), the elementary scalar inequality \(d+F_M(d)/2\ge -O((Mt_0)^{-2})\) passes to each charge by spectral calculus. For \(M|t_0d|\le\pi\) this follows from \(1-\cos z\ge2z^2/\pi^2\) in the paired sum; outside that interval the normalized geometric sum has modulus bounded away from one. Replacing a signed charge in the linear energy by the true compressed energy difference costs \(O(a^6)\). Summing the inequalities preserves the lower bound without requiring simultaneous diagonalization. A charge comparison between two arms has the same estimates with twice the approximation constant. The construction gives a bound on a specified common quantum band.

As a finite-spacing test of a dark state, use two arms with conjugate hopping phases and take the **difference of their signed generators** \(D_A=Q_A\otimes I-I\otimes Q_A^T\). For \(\Phi=\tfrac12\sum_{\alpha=1}^{4}|\alpha\rangle\otimes|\bar\alpha\rangle\) the vector identity \(D_A\Phi=0\) is exact for every \(A\) and every spacing. This identity is sensitive to the order of operations. Let \(W=V\otimes V\) be the one-arm isometry. If the label differences are filtered first, the corresponding expectation in this same pair is
\[
\frac14\sum_{i,j}|(WW^\dagger)_{ij}|^2 F_M(k_i-k_j).
\]
This expression is strictly positive for a nonconstant, alias-free reading because the tetrahedral projectors connect all labels. At \(a=0.055\) the normalized four-charge penalty on the pair is \(1.49262\) in this order and zero with signed compression first. The first two recombined matrices then have commutator norm \(1.99970\), in units \(a^6\).

Give each lattice site an empty state and the occupied two-arm register. Add \(J\sum_x (I-\mathrm{Swap}_{x,x+1})\), \(J>0\), on a periodic chain. The swap exchanges whole site Hilbert spaces independently of their internal states. One occupied \(\Phi\) can now propagate with dispersion \(2J(1-\cos p)\) while all four exact clock penalties annihilate it. This example proves mobile neutral states under four genuinely quantum charge comparisons at finite spacing. The comparison enforces equality between arms. In the single-arm example the first charge is already invertible at small \(a\). Selecting the gravitational polarization, establishing an absolute common zero space for the full gravitational charges, and deriving its evolution from those charges remain separate steps. The tetrahedral hopping, conjugate arm, chosen curvature controls and spatial exchange are explicit inputs. [Signed strobe, spinor and propagation tests](scripts/tensor_packet_spinor_charge.py)

**An absolute single-arm test.** An ordinary two-spin singlet can also carry four absolute signed charges on one arm. For each label \((r,s)\) select target symbols
\[
h_{rs}=9(n_{r,x}n_{s,x}-n_{r,y}n_{s,y}),\qquad
\mathbf c_{rs}=3(\mathbf n_r+\mathbf n_s).
\]
The four compressed targets are \(S=\sigma_x\otimes\sigma_x-\sigma_y\otimes\sigma_y\) and \(J_i=\sigma_i\otimes I+I\otimes\sigma_i\). The scalar \(S\) has eigenvalues \(-2,0,0,2\). All four are independent and annihilate the same nonzero singlet. On a site containing that singlet, all four absolute physical readings \(S,\ S+0.4J_i\) therefore vanish. The whole-site swap propagates it by the preceding argument.

One can realize these target operators exactly with the signed microscopic readout at each sufficiently small fixed spacing. Write \(G_a(\xi)\) for the vector of the four recombined signed measurements divided by \(a^3\), using the two plaquettes above with \(\xi=(h,x,y,z)\). The map is continuous. The smooth packet expansion for the lower energies and the uniform sine estimate give \(G_a(\xi)=\xi+O(a)\) uniformly on each compact ball. For any fixed target \(b\), on a closed ball centered at \(b\), the map \(\xi\mapsto b+\xi-G_a(\xi)\) takes the ball into itself for small \(a\). Brouwer's theorem gives a solution of \(G_a(\xi)=b\), and every solution in this ball differs from \(b\) by \(O(a)\). Apply this construction to the sixteen targets. For \(a=0.1\) the largest control displacement was \(0.03150\). The maximum singlet residual in units \(a^3\) decreased from \(9.68\times10^{-4}\) with the continuum controls to \(3.14\times10^{-15}\) with the calibrated controls. This is an explicit synthesis of a chosen quantum sector. The relation between control parameters and spin labels, and their finite-spacing calibration, enter as assumptions. Deriving either relation from vacuum dynamics would give a different result.
