# A tensor-wave test with the lapse and all shifts free

The [finite Newton coupling test](STATIONARY_TT_WAVE_TEST.md) gives a transverse-traceless inertia that grows at least linearly in the smallest squared mass \(X\). The native forward derivative permits a finite-spacing mixing between the shear and a transverse shift. Two physically reflected copies of the same Hamiltonian eliminate that mixing for one polarization. Four protect both. The argument applies to contact terms, geometric phase response and the full linear retarded kernel at each frequency.

## Physical copies on one common geometry

Use a periodic cubic lattice and the [stationary microscopic Hamiltonian](STATIONARY_SIGNED_VACUUM.md) in an orientation \(s=(s_x,s_y,+1)\). Its derivative in spatial direction \(i\) is \(D_i^{s_i}=s_i(T_{s_i e_i}-1)/a\). Equivalently, pull back the entire forward-copy prescription by the spatial reflection \({\rm diag}(s_x,s_y,1)\), including tensor components, scalar and Proca factors, CAR guard rows and the shift contraction. Each copy has its own fast Hilbert space. They all couple to the same \(q,N,\beta\), and their actual Hamiltonians add. The vacuum of the product transforms under every point-group operation permuting copies. Distinct copies are necessary for this construction. Merely relabeling an observed forward response does not change its Hamiltonian.

At wave vector \(k\hat z\ne0\) choose the plus tangent \(\delta q_{xx}=-\delta q_{yy}=2\sigma f(z)\). Take the orientations \((+,+,+)\) and \((-,-,+)\). Interchange \(P:x\leftrightarrow y\) preserves each oriented model. The reversal \(R:(x,y)\mapsto(-x,-y)\) exchanges them. Their characters distinguish the physical perturbations:

| Fields at \(k\hat z\) | \(R\) | \(P\) |
|---|---:|---:|
| \(q_{xx}-q_{yy}\) | \(+\) | \(-\) |
| \(N,\beta^z,q_{zz},q_{xx}+q_{yy},q_{xy}\) | \(+\) | \(+\) |
| \(\beta^x,\beta^y,q_{xz},q_{yz}\) | \(-\) | interchanges the two transverse components |

It follows by conjugating the actual response that the plus mode has zero mixed kernel with all six nontensor lapse/shift and spatial-vector directions, the scalar directions and the cross polarization. Spatial translations separate its Fourier momentum from all others. This proof never divides by a shift or lapse susceptibility. A singular multiplier block or a rank-deficient linear constraint in those sectors still cannot eliminate the plus mode.

With four orientations \((s_x,s_y,+1)\), the transverse point group is \(D_4\). The plus and cross shears transform in its distinct one-dimensional tensor representations. Neither representation occurs in the lapse, the shifts, spatial vector components, or the two metric traces. The restrictions therefore apply separately to \(\delta q_{xx}-\delta q_{yy}\) and \(\delta q_{xy}\). Their lattice coefficients may differ. Each obtains the same continuum sub-mass lower bound by angular integration; the two scalar vertices have numerators \((p_x^2-p_y^2)^2\) and \(4p_x^2p_y^2\) in the respective equal-strain normalizations.

## Real standing waves and the microscopic clock

Each polarization at a generic nonzero momentum has cosine and sine quadratures. Translation invariance alone permits an antisymmetric response in that plane. The actual fast system has time reversal at the zero-shift reference. On physical phase space let \(E={\rm diag}(1,-1)\) on coordinates and momenta. Let \(S\) assign parity to the signed-frequency factor rows. The scalar row parities are \((+,-,+)\). The Proca row parities are \((+,-,+,-)\) in the order mass, electric, magnetic, divergence. The real factors obey \(L(q,-\beta)=S L(q,\beta)E\). The guard \(W=(-L_1L_0^{-1},1)\) obeys \(W(q,-\beta)=S_1W(q,\beta)S\), with \(S_1\) its complementary row parity. Since \(EJE=-J\), this gives
\[
S\,\overline{h_{\rm F}(q,\beta)}\,S=h_{\rm F}(q,-\beta).
\]
Complex conjugation combined with \(S\) preserves the filled ground at zero shift. The physical boson has the corresponding canonical time reversal. Metric-force matrix elements summed at fixed excitation energy consequently have real symmetric spectral Gram matrices. These matrices and the instantaneous metric Hessian are invariant under lattice translations. A real symmetric two-by-two matrix commuting with the nontrivial sine/cosine rotation is a scalar multiple of the identity when \(ka\notin\pi\mathbb Z\). At a Nyquist wave number the sine mode is absent. Either real standing wave therefore satisfies the isolated-coordinate spectral formula after all other metric components are allowed to respond.

For \(r=2\) or \(4\) copies choose the same mass calibration in each with \(I_1=L_N/r\). Stationary energies and their derivatives add to the same desired Newton coefficient \(L_N\), without scaling the microscopic Hamiltonian by hand. At the lightest mass there are now \(3r\) conventional scalar fields. For fixed nonzero \(k\), first refine the spatial mesh for each \(X\). Their positive contribution to the inertia density obeys
\[
\liminf_{X\to\infty}\frac{I_{\rm TT}(k)}X
\ \ge\ \frac{r}{20\pi^2}\int_0^1
       \frac{u^6}{(1+u^2)^{5/2}}\,du>0 .
\]
The protected spatial stiffness tends to \(k^2/(4\pi G)\). In the passive completion with a single common spatial metric, nonnegative bare TT inertia, no independent velocity interaction and a gapped fast bath, the [monotone subthreshold pole equation](STATIONARY_TT_WAVE_TEST.md) thus gives \(\omega_*^2\le K_X/I_{\rm TT}\) and residue magnitude at most \(1/I_{\rm TT}\). The mode slows relative to the scalar carrier cone. A common uniform rescaling of time changes both sets of measured frequencies together. An additional independent tensor field, a velocity-dependent microscopic coupling, or a new constraint with tensor character would require a new calculation. This addresses the linear local wave experiment and does not assert a nonlinear constraint algebra for the microscopic Hamiltonian.

The [finite-regulator check](scripts/tensor_stationary_tt_symmetry.py) resolves the physical scalar two-particle response at zero, imaginary, and complex frequency on a \(3^3\) box. A single forward orientation has a shear/transverse-shift response \(0.00910781\) at the tested imaginary frequency. The upper errors for the protected two-copy and four-copy blocks are \(1.7\times10^{-17}\) and \(3.5\times10^{-17}\). The same code checks the actual filled-CAR antiunitary identity, including its guard at nonzero nonuniform shift. The general selection rule for all species follows from the transformation of the Hamiltonian.
