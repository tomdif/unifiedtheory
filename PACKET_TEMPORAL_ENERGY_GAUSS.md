# Temporal Gauss clocks on the propagating Dirac vacuum

The nearest-neighbor Dirac Hamiltonian gives an exact test of a proposal to store local matter energy in independent commuting electric fluxes. Its energy commutators already exclude the filled sea and every state a bounded energy above it in the refinement limit. A different clock coupling transports the same matter dynamics exactly and remains spatially localized on clock profiles of bounded slope. Its transport leaves the electric storage and gravitational dynamics to be determined. [External-source clocks and the preceding first link correction](TENSOR_PACKET_SELF_GRAVITY.md#152-the-first-link-correction-for-a-noncommuting-internal-source) · [Earlier prefix-clock construction](QUANTUM_ENERGY_DRESSING.md)

## What the independent fluxes do to the vacuum

On a cubic torus of side \(L\ge5\) in lattice units, spacing \(a\), put \(P_x=|x\rangle\langle x|\otimes I\). Take Hermitian Dirac matrices and the endpoint-symmetric local lapse energy
\[
 H=m\beta+\sum_i\alpha_i(T_i-T_i^\dagger)/(2ia),\qquad
 h_x=\{P_x,H\}/2,\qquad \sum_x h_x=H .
\]
At \(y=x+2e_i\) the two centers are nonadjacent. Expanding the four products leaves \(h_xh_y=P_xH^2P_y/4\). The Clifford identity gives \(H^2=m^2+\sum_i(2-T_i^2-T_i^{-2})/(4a^2)\), hence
\[
 [h_x,h_{x+2e_i}]
 =-\frac{(|x\rangle\langle x+2e_i|-|x+2e_i\rangle\langle x|)\otimes I}{16a^2}.
 \tag{1}
\]
For any one axis the sum over \(x\) of the squared commutators \(C_x^\dagger C_x\) equals \(I/(128a^4)\). The same result at \(m=0\) holds for one Weyl doublet.

Let \(F_x\) be any mutually commuting flux divergences on a separate register, with arbitrary degeneracy, and set \(G_x=F_x-h_x\). On a joint flux fiber the labels are scalars. On a fixed one-particle state their optimal values are \(\lambda_x=\langle h_x\rangle\). With
\[
 h_*=\max_x\|h_x\|=(|m|+\sqrt{m^2+3/(2a^2)})/2
\]
one has \(\|[h_x,h_y]\psi\|\le 2h_*(\|(h_x-\lambda_x)\psi\|+\|(h_y-\lambda_y)\psi\|)\). Squaring, summing (1) along one axis and using the fiber spectral theorem proves
\[
 \sum_xG_x^2\ \ge\ \frac{I}{2048a^4h_*^2}.
 \tag{2}
\]
For the stated local norm, the off-diagonal map from the center spinor to its six neighbors has all singular values \(\sqrt{3/(8a^2)}\). Diagonalizing its two-by-two star block gives \(h_*\). Arbitrary entanglement between matter and flux is covered by the fiber bound. The bound also applies to any subset of allowed joint flux labels and after fixed scalar energy shifts with corresponding shifts of the labels.

On Fock space fermionic second quantization obeys \([d\Gamma(X),d\Gamma(Y)]=d\Gamma([X,Y])\). Every common Gauss vector is therefore invariant under real plane rotations of the two site orbitals in (1), simultaneously on all internal spinor components. Commutators along paths give all \(SO\) rotations in each connected component of the two-step lattice. Each such component has at least three sites. The one-body density matrix, after tracing any fluxes, must be a site identity times an internal matrix on each component. Rotations acting independently on distinct components kill cross-component matrix elements. Equivalently, rotations by \(\pi\) in site planes eliminate all off-diagonal entries, and quarter turns equate diagonal entries. Every nearest-neighbor hopping expectation vanishes.

For four internal components the onsite mass energy is bounded below by \(-2|m|L^3\). The filled negative band has energy \(-2\sum_q\sqrt{m^2+s(q)/a^2}\), \(s(q)=\sum_i\sin^2 q_i\). Thus every exact Gauss state has excess above that sea at least
\[
 2\sum_q(\sqrt{m^2+s(q)/a^2}-|m|)
 \ \ge\ \frac{3L^3}{a^2(\sqrt{m^2+3/a^2}+|m|)}.
 \tag{3}
\]
The second inequality uses \(s\le3\) and \(\sum_qs(q)=3L^3/2\). It grows as \(\sqrt3 L^3/a\) at fixed mass. Subtracting the sea energy as a constant leaves this excess unchanged. This is an obstruction on a periodic lattice even if an auxiliary charge sink removes the restriction on the total Gauss label. The argument depends on the specified real energy density and independent commuting fluxes.

## Energy and a scalar mass source give different measurements

In a positive-energy plane wave, the uniform lapse measures \(E\). A scalar mass variation measures \(m\langle\beta\rangle=m^2/E\). The corresponding local \(m\beta P_x\) commute, while their sum \(m\beta\) has commutator \(2m\beta\sum_i\alpha_i\sin(q_i)/a\) with \(H\). On an open box an interior shift of ordinary electric flux preserves total boundary flux. It cannot supply this bulk change of total matter charge by itself. On the positive band, \(P_+(m\beta)P_+=(m^2/E)P_+\). The band projection changes the locality of the operator.

There is a general finite-range obstruction to making this latter charge sharp. A translation-invariant finite-range operator with finitely many orbitals per cell has a Laurent-polynomial Bloch matrix \(B(z)\) on the momentum axis \(z=e^{ik}\). Write \(d(z)=m^2-(z-z^{-1})^2/(4a^2)\), with \(m\ne0\). If \(m^2/\sqrt{d(z)}\) is an eigenvalue on a real momentum interval then \(\det(m^4I-d(z)B(z)^2)\) vanishes identically by analytic continuation. At a nonzero complex root of \(d\) it equals \(m^{4\dim B}\). This contradiction applies on an infinite lattice, or to a fixed Laurent stencil required to agree on a dense set of torus momenta. Approximate low-momentum calibration and interband-changing measurements of the desired diagonal expectation remain possible. The explicitly conserved \(m^2 H(H^2)^{-1}\) has the sharp positive-band eigenvalue and exponentially decaying spatial tails at \(m\ne0\).

## How much local clock dressing cancels the bare bracket

Write \(X_x\) for the origin change of oriented nearest-neighbor offsets \(A_{uv}\mapsto A_{uv}+s_u-s_v\). For \(G_x=-iX_x+\rho_x(A)\), \(\rho_x(0)=h_x\), an endpoint rule using only the links incident to \(x\) has \(X_x\rho_y=X_y\rho_x=0\) when \(y=x+2e_i\). Equation (1) survives at zero offset. On this graph every nonzero commutator is at separation one or two. For the second-neighbor case \(P_xH^2P_y\) vanishes unless the displacement is axial. Use the sum of the two consecutive physical nearest-link offsets for \(A_{x,x+2e_i}\). With \(I_{xy}=i[h_x,h_y]\), the local extension
\[
 \rho_x=h_x-\tfrac12\sum_{y} A_{xy}I_{xy}
\]
cancels the zero-offset commutator for every pair, since \(X_x A_{xy}=-X_y A_{xy}=1\). The same nearest-neighbor registers thus suffice at first order, provided the matter charge can read one additional link along an axis. This test concerns Hermitian generators in a regular local clock-coordinate chart. Discrete steps reproduce it to the corresponding order away from the seam.

## Exact transport when active local energies stop at different times

For any bounded finite-range matter terms, assign a real reading \(t_x\) to each energy term. At intermediate auxiliary time \(s\), advance exactly the terms with \(s<t_x\). Let \(V_{\mathbf t}(t,s)\) be the ordinary ordered propagator for \(H_{\mathbf t}(s)=\sum_{x:t_x>s}h_x\), and define
\[
 U(\mathbf t)=V_{\mathbf t}(\max t,\min t)\,e^{-i(\min t)H},
 \qquad \rho_x(\mathbf t)=V_{\mathbf t}(\max t,t_x)h_xV_{\mathbf t}(\max t,t_x)^\dagger .
\]
A variation of an endpoint inserts \(h_x\) at its stopping time, giving \(i\partial_xU\,U^\dagger=\rho_x\). This can be proved with fixed outer integration endpoints bracketing all readings. Changing coincident endpoints in either order changes their product only to second order, so the first derivative extends continuously through ties. The \(\rho_x\) are piecewise differentiable. As operators on the continuous clocks the generators are the common conjugates \(U(-i\partial_x)U^\dagger\) and commute strongly on their transported domains. Their curvature vanishes distributionally at the ties. Also \(U(\mathbf t+c)=U(\mathbf t)e^{-icH}\), \(\rho_x(\mathbf t+c)=\rho_x(\mathbf t)\), and the source on every synchronized slice is precisely \(h_x\). The \(\rho_x\) therefore depend only on time differences. This construction uses integrated offsets \(t_x-t_y\). Independent plaquette curls require additional rules.

The source can be approximated by clocks and energies in a neighborhood even on surfaces with large total elapsed time. Give the energy terms their bounded-degree overlap graph, and assume polynomial ball growth of degree \(d\), uniformly bounded local strength and support, and \(|t_z-t_y|\le\delta\) on each overlap edge. Let \(\rho_x^{(R)}\) use only terms centered within graph distance \(R\) of \(x\). Take uniform Lieb–Robinson constants for the switched finite-range interaction so that its local commutator bound has exponential factor \(e^{-\zeta(r-v|s|)}\). Then for \(v\delta<1\)
\[
 \|\rho_x-\rho_x^{(R)}\|\le C_\delta (R+1)^{d+1} e^{-\zeta(1-v\delta)R}.
\]
In the Duhamel comparison, only omitted terms touching the support of the truncated evolution contribute. Their centers lie in the shell at \(R+1\), whose stopping times are at most \(t_x+(R+1)\delta\). After this time their integrands vanish exactly. Before this time the truncated evolution satisfies the same local commutator estimate. Summing the shell and integrating over that interval proves the bound, with a fixed interaction-range allowance in the exponent absorbed into \(C_\delta\). This argument gives a volume-independent estimate at fixed microscopic parameters. The velocity in lattice units and the slope bound must be rescaled together in a refinement. [Time-dependent Lieb–Robinson estimates](https://arxiv.org/abs/1103.1122)

For finite clocks, dressing each elementary shift by \(U(\mathbf n+\hat x)U(\mathbf n)^\dagger\) yields commuting shifts on any specified periodic table of readings. The locality estimate applies on real-lifted patches satisfying the slope condition, including the short interpolation for the given step. It makes no claim of locality for unrestricted clock profiles at a seam. It supplies neither the electric energy on the encoded states nor the field-dependent spatial shift in the hypersurface-deformation algebra.

The checker multiplies the actual one-particle Dirac matrices on \(5^3\) sites, tests the source and curvature by independent differences of the unequal-time propagators, and truncates a 21-site source to radii \(2,4,6,8\). The respective truncation errors in operator norm were \(0.007648,\ 0.0003548,\ 0.00002067,\ 0.000001358\). These are finite-dimensional checks of the operator identities and the chosen clock construction. [Reproducible calculations](scripts/tensor_dirac_energy_gauss.py)

## Unitary tilted-slice readout and the filled vacuum

There is a different way to obtain the microscopic lapse generator. Sample the native two-band Weyl field at time \(T_x\) at site \(x\). Its row map and canonical anticommutator matrix are \(W_T(x,\cdot)=\langle x|e^{-iT_xH}\) and \(C_T=W_TW_T^\dagger\). The same-site block is exactly \(I_2\) for every profile. The off-site unequal-time anticommutators contain the tilt information. If \(C_T>0\), its positive inverse square root makes \(U_T=C_T^{-1/2}W_T\) unitary on the finite one-particle space. A common shift gives \(U_{T+c}=U_Te^{-icH}\). At \(T_x=\tau N_x\),
\[
 W_{\tau N}=I-i\tau NH+O(\tau^2),\qquad
 U_{\tau N}=I-i\tau\{N,H\}/2+O(\tau^2).
\]
Thus polar normalization of the sampled observables yields exactly the endpoint-symmetric lapse operator to first order. A prescribed moving profile transports the data by \(U_{T_2}U_{T_1}^\dagger\). An autonomous Hamiltonian for the clock and its response to the matter are additional inputs. Continuum one-particle evolution between spacelike spinor Cauchy spaces and its lift to varying Fock spaces are established separately. [Dirac Cauchy evolution](https://arxiv.org/abs/1404.1401) · [Polarization on Cauchy surfaces](https://arxiv.org/abs/1505.06039)

For \(|T_x-T_y|\le va\,\mathrm{dist}(x,y)\) with Euclidean lattice distance, the normalization is uniformly local at sufficiently small \(v\). Shift the infinite-lattice Fourier integral by \(i\eta n/|n|\) in dimensionless momentum for displacement \(n\). The anti-Hermitian part of the Weyl symbol has norm at most \(\sinh(\eta)/a\). The kernel is bounded by \(e^{-(\eta-v\sinh\eta)|n|}\). Periodization adds its translated images. The weighted block row norm of \(C_T-I\), with weights \(e^{b|n|}\), is bounded by \(((1+s)/(1-s))^3-1\), \(s=e^{-(\eta-v\sinh\eta-b)/\sqrt3}\). Here one uses \(|n|\ge\|n\|_1/\sqrt3\). For \(v=.01,\ \eta=\log100,\ b=.03\) the bound is below .773. The binomial series for \(C_T^{-1/2}\) therefore converges in the same exponentially weighted matrix norm. This estimate controls the normalization of the readout. It permits long common elapsed times in the sampling evolution.

The filled vacuum gives a stricter differential test. In volume \(V\) write \(N(x)=\sum_qN_qe^{iqx}\). For a transfer \(q\) the matrix element between a filled negative mode \(k\) and an empty positive mode \(k+q\) is
\[
 N_q\,\frac{E(k+q)-E(k)}2
 \langle u_+(k+q),u_-(k)\rangle .
\]
Its squared norm summed over a single cone is the contribution to the variance of the second-quantized normal-ordered lapse. For fixed \(q\ne0\) and large \(k\) in the continuum cone the summand is
\[
 \frac{|N_q|^2(\widehat k\cdot q)^2(|q|^2-(\widehat k\cdot q)^2)}{16|k|^2}
 +O_q(|k|^{-3}).
\]
Integrating the angular factor gives \(8\pi|q|^4/15\). Lattice Riemann sums then give \(V|N_q|^2|q|^4\Lambda/(240\pi^2)+o(\Lambda)\) with incoming physical momentum cutoff \(\Lambda\). For the native sine symbol this leading coefficient holds as \(\Lambda\to\infty,\ a\Lambda\to0\). On each high-momentum annulus the energy difference has an \(O_q((a|k|)^2)\) error and the spin-direction difference an \(O_q((a|k|)^2/|k|)\) error, which together change the sum by \(O_q(a^2\Lambda^3)\). For real \(N\) the distinct transfers add. The two-band finite-spacing polar transport is exactly unitary. In three spatial dimensions its spatially varying infinitesimal generator has divergent vacuum variance in the fixed sea under refinement. A scalar phase subtraction preserves that variance. Finite-time implementability requires its own criterion.

On \(5^3\) sites the raw Gram spectrum for the tested profile was \([0.729120,1.375693]\), the largest transport or composition residual was \(2.37\times10^{-13}\), and the exact finite particle–hole sum for the cosine lapse agreed with the dense matrix computation to \(3.61\times10^{-16}\) with zero-energy modes omitted from both. On a torus of side \(2\pi\) with \(q=e_z\) and \(|N_q|=1\), the shell from 48 to 96 gave variance per unit cutoff \(0.10473410\) for the native sine and \(0.10473420\) for the continuum cone, against the exact coefficient \(\pi/30\). [Executable tilted-clock and filled-sea checks](scripts/tensor_clock_filled_vacuum.py)

## Which energy selects the occupied modes on a moving graph?

The same detector can measure the occupied correlator \(W_T P_-W_T^\dagger\), where \(P_-\) is the filled flat negative band. After CAR normalization its occupied projector is \(P_T=U_TP_-U_T^\dagger\). Advance all readout times by an additional common amount \(c\). Multiplying the derivative at \(c=0\) of \(W_{T+c}W_T^\dagger\) by \(i\) measures \(W_THW_T^\dagger\). Consequently
\[
 L_T=C_T^{-1/2}W_THW_T^\dagger C_T^{-1/2},\qquad
 P_T=\mathbf1_{(-\infty,0)}(L_T).
 \tag{4}
\]
This is an exact finite-lattice equality wherever the Gram is positive, with the strict negative sector on both sides. The middle kernel in (4) is \(\langle x|He^{-iH(T_x-T_y)}|y\rangle\). The exponential locality proof above applies with the additional analytic Weyl symbol in its integrand, at cost \(O_\eta(a^{-1})\). Thus this detector constructs an exponentially local generator at finite spacing on the small-slope family, even for long common elapsed times. Fixed-profile uniform advance in (4) and changing the shape of the slice are different experimental operations.

In the flat continuum Weyl theory the corresponding generator is strictly local. For a spacelike graph use \(B=I-\sigma\cdot\nabla T\) and \(D=-i\sigma\cdot\nabla\). In the coordinate measure \(d^3x\) one has
\[
                        L_T=B^{-1/2}D B^{-1/2}.
 \tag{5}
\]
Indeed, if \(D\phi=E\phi\), the normalized graph sample is \(\chi=B^{1/2}e^{-iET}\phi\). Acting on its inner factor gives \(D(e^{-iET}\phi)=E B e^{-iET}\phi\), proving (5) on both spectral bands. Unitary Cauchy evolution gives completeness. This recovers the full occupied continuum projector for any smooth prescribed spacelike graph using the inherited inertial time. It gives positive excitation energies after filling, relative to that chosen Hamiltonian. Quantizing the clocks, selecting their equations of motion, and finding a state from intrinsic geometry alone require additional information. [Cauchy evolution and generalized Fourier transforms](https://arxiv.org/abs/1404.1401)

For the infinitesimal graph \(T=\tau N\) the intrinsic spatial metric is \(\delta_{ij}-\tau^2\partial_iN\,\partial_jN\). Its intrinsic Weyl sign, in the symmetric triad frame, has zero first variation. The measured projector instead obeys \(\dot P=-i[\{N,D\}/2,P_-]\). At centered momentum \(k\), write \(n=k/|k|\), \(K_{ij}=\partial_i\partial_jN\), the convention for the linearized extrinsic curvature used here. Its order \(-1\) Weyl symbol is
\[
                \dot P_{-1}(x,k)=-\frac{\sigma\cdot(n\times K(x)n)}{4|k|}.
 \tag{6}
\]
To see the coefficient, let \(n_\pm=(k\pm q/2)/|k\pm q/2|\). For one Fourier component the exact matrix of \(\dot P/N_q\) is \(-i[k\cdot(n_+-n_-)]I/2+\sigma\cdot[(n_++n_-)\times k]/2\). The scalar is \(O_q(|k|^{-2})\); the vector contributes \((n\cdot q)\sigma\cdot(n\times q)/(4|k|)\). Fourier inversion gives (6). The term is off-diagonal between helicities and sees only the traceless curvature. After its subtraction the \(O_q(|k|^{-2})\) remainder is square-summable in three dimensions. For smooth \(N\) one sums the finite-transfer estimates using rapid Fourier decay, splitting \(|k|\le2|q|\) from the large-\(k\) expansion. Any other homogeneous order \(-1\) symbol differing on an open set of positions and directions leaves nonsummable Hilbert–Schmidt weight. Lower orders and changes commuting with the leading energy sign retain freedom.

There is an exact local way to supply that term using the measured common advance. At flat geometry (4) implies
\[
 \dot L=-i[\{N,H\}/2,H]=-\tfrac i2[N,H^2].
 \tag{7}
\]
This uses two-step bonds on the native lattice. In the continuum it equals \(\{\nabla N,p\}/2\), with the spatial contraction understood. This scalar advection changes the leading energies while preserving the principal helicity spaces. Its spatial variation produces precisely the correction (6). A purely multiplicative \(b(x)\cdot\sigma\) added to the intrinsic first-order Weyl Hamiltonian cannot generate (6) for anisotropic \(K\). Its off-diagonal contribution is proportional to \(b-(n\cdot b)n\), which must vanish on all three curvature eigenaxes, forcing \(b=0\). The supplied tangent shift in (7) follows from the inertial advance on the graph. The same derivation supplies no preferred inertial time or normal Hamiltonian on a fluctuating spacetime.

On the \(5^3\) lattice the strict occupied projector obtained from the measured derivative (4) agreed with the occupied Gram to \(1.39\times10^{-12}\). The spectral derivative from the two-step operator (7) had error \(1.22\times10^{-9}\). On a continuum graph curved along all three directions the two frequency signs gave relative eigenmode residuals below \(1.4\times10^{-14}\). On successive momentum shells \([12,24),[24,48),[48,96)\) the squared norms of the uncorrected projector derivative were \(2.509,5.027,10.053\). Subtracting (6) gave \(0.001244,0.000624,0.000312\). These calculations establish the first-variation cancellation and preserve the earlier fixed-sea divergence for a generator acting on the *unmoved* vacuum. [Graph-energy and projector tests](scripts/tensor_clock_filled_vacuum.py)
