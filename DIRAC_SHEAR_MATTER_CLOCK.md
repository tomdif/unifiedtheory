# A mobile matter clock bounds the shear force and its propagation speed

The static shear force and the tensor wave speed are independently observable on the Dirac lattice. Their product obeys a bound even if the ultraviolet coframe coupling is changed on an increasing number of lattice sites. Its dimensionless form compares the physical range of that coupling with the Compton wavelength of a mobile matter clock.

## Calibration by a physical excitation

Use a positive-energy excitation of one of the massive Dirac species at zero density above its filled sea. Its gap \(E_c>0\) supplies a frequency \(E_c/\hbar\). Its dispersion measures \(c_m^2=\hbar^{-2}\partial E(p)^2/\partial |p|^2\) at the origin, with \(p\) a wave vector. In a homogeneous plus strain \(h\), choose axes so that the \(p_x^2,p_y^2\) coefficients shift by the relative fractions \(-2gh,+2gh\). This measures the coframe gain \(g\) independently of the vacuum energy. Normalize a pair of shear sources using this response of mobile matter. For a stable massless tensor with regular quadratic kernel \(K|k|^2+I\nu^2+\cdots\), \(K,I>0\), the static exchange per calibrated source product is \(g^2/(K|k|^2)\) and the squared propagation speed is \(K/I\). The two dimensionless observations can be written as
\[
 \alpha_{\rm stat}=\frac{E_c^2g^2}{\hbar c_m K},\qquad
 s=\frac{c_T^2}{c_m^2}=\frac{K}{I c_m^2}.
\]
The strain convention fixes any overall polarization factor. The static source can be implemented with slowly moving elastic particles carrying opposite transverse stresses. For the pole test the low-frequency and long-wavelength derivatives are extracted at fixed cutoff before continuum refinement. The same \(s\) follows from the ratio of Euclidean source exchange at \(\nu=c_m|k|\) to exchange at zero frequency, which tends to \(s/(1+s)\) under the stated regular expansion. [Microscopic elastic source construction](PHYSICAL_MATTER_EXCHANGE.md)

The product \(\alpha_{\rm stat}s=E_c^2g^2/(\hbar c_m^3 I)\) eliminates the spring constant. A common lapse change \(t'=bt\) takes \((E_c,K,I,c_m)\) to \((E_c/b,K/b,bI,c_m/b)\). Changing the normalization of \(h\) changes \(I\) and \(g^2\) by the same factor. Both measurements are invariant under either convention. Increasing \(K\) can increase the wave speed, at a corresponding cost in the calibrated static exchange.

## A bound for all finite-range changes of the shear vertex

Use \(\hbar=c_m=1\) temporarily. The flat bands have Hamiltonian \(a^{-1}\alpha\cdot\sin p + m\beta\), where \(p\in[-\pi,\pi]^3\) is now a lattice angle. Alter the spatial homogeneous shear insertion to \(a^{-1}\alpha\cdot v(p)\), a real vector trigonometric polynomial of degree at most \(R\ge1\) in each coordinate. This is the general symbol within this Clifford-vector coupling class, given translation invariance and hopping range \(R\). It preserves the measured low-momentum shear slope \(|\partial_x v_x(0)|=g\), with the odd, plus-symmetric vertex so that this slope is the physical strain response above. The same \(v\) couples to the mobile probe, at least one two-copy filled Dirac register, and its real oscillator partner with fixed kinetic mass. The partner may have a different positive mass. All masses in this bound lie in a fixed positive interval \([m_-,m_+]\). Additional independent passive sectors and any positive bare shear inertia increase the total. [Finite spectral response](WEYL_SEA_COFRAME_RESPONSE.md#what-the-statically-cancelling-vacuum-measures-in-time)

Write \(d=\sin p\), \(e_j^2=|d|^2+(am_j)^2\). Direct ground-state spectral weights give respectively the dimensionless temporal integrands
\[
 \frac{|v|^2-(v\cdot d)^2/e_F^2}{e_F^3},
 \qquad \frac{(v\cdot d)^2}{e_B^5}.
\]
The physical integral has prefactor \(a^{-2}\). Decompose \(v\) parallel and perpendicular to \(d\). The transverse component is fully measured by the fermions. The parallel squared coefficient is at least \(((am_-)^2+|d|^2)/e_+^5\), where \(e_+^2=|d|^2+(am_+)^2\). Hence, with \(c=(m_-/m_+)^2\),
\[
 I \ \ge\ \frac{c}{a^2}
 \int_{\mathrm{BZ}}\frac{|v(p)|^2}{(|\sin p|^2+(am_+)^2)^{3/2}}\,
 \frac{d^3p}{(2\pi)^3}.
\]

To bound this integral by the measured shear slope, choose a smooth Fourier cutoff on \(\mathbb R^3\) equal to one on the unit cube and zero outside twice this cube. Periodize its inverse transform at scale \(R\), with normalization for convolution on the torus. The resulting kernel \(J_R\) has multiplier one on every frequency of \(v\), so \(\partial_xv_x(0)=\int \partial_xJ_R(-p)v_x(p)\,d^3p/(2\pi)^3\). Summing the rapidly decreasing images gives \(|\partial_x J_R(p)|\le C_N R^4(1+R|p|)^{-N}\) on the centered zone. Since \(|\sin p|\le |p|\), integration after \(y=Rp\) yields
\[
 \int |\partial_xJ_R|^2(|\sin p|^2+(am_+)^2)^{3/2}
 \frac{d^3p}{(2\pi)^3}\le C R^2[1+(am_+R)^3] .
\]
Weighted Cauchy–Schwarz now proves a constant \(C_*>0\), independent of coefficients, spacing and range, such that
\[
 \frac{I}{g^2}\ge \frac{C_*}{(aR)^2[1+(m_+aR)^3]},
 \qquad
 \alpha_{\rm stat}s\le C_*^{-1}
 \left(\frac{aR}{\ell_c}\right)^2
 \left[1+\left(\frac{aR}{\ell_+}\right)^3\right].
\]
In the second formula units have been restored, with \(\ell_c=\hbar c_m/E_c\) and \(\ell_+=\hbar c_m/E_+\) for the heaviest mass in the bound. The constant can depend on the mass ratio. Thus even a cutoff-dependent shear calibration and a clock-dependent choice of time leave a vanishing product when the coupling range tends to zero compared with both matter lengths. At a finite physical cutoff this is a quantitative range constraint. Shrinking the Compton clock to the regulator scale changes that limit.

**Sharp range dependence.** For integer \(L\ge2\), take
\[
 W_L(p)=\prod_{j=1}^3
 \left[\frac{\sin(Lp_j)}{L\sin p_j}\right]^2,\qquad
 v(p)=W_L(p)(-\sin p_x,\sin p_y,0).
\]
The removable singularities are filled by continuity. This vertex has unit low-energy slope at the origin, unit window at every doubled cone, and range at most \(2L-1\). Divide the zone into cubes centered on the nodes. Within each cube, let \(\rho\) be the largest angular distance of a component to its node. Then \(|\sin p|\asymp\rho\), \(|v|\le C\rho\min(1,(L\rho)^{-2})\). In the equal-mass system the sum is \(|v|^2/e^3\). Radial integration is bounded by \(C\int \rho\min(1,(L\rho)^{-4})d\rho=O(L^{-2})\). The unequal-mass sum has the same upper order by separate bounds. With \(m_+aL\lesssim1\) the lower bound gives the matching order \(I/g^2\asymp(aL)^{-2}\). A fixed nonzero physical averaging length can consequently keep the inertia finite; then the matter shear form factor at finite physical momentum retains that length. Static stiffness and other couplings would also have to be recalculated for that modified Hamiltonian.

## Gapped clocks, relaxation and retardation

A physical internal clock can move when a uniform strain is applied. For real, time-reversal-even coordinates \(z=(h,y)\), suppose the low-frequency Hessian at fixed regulator is \(A+\nu^2 B+O(\nu^4)\), with \(A_{yy}>0\). Integrating out the relaxing coordinates gives the Schur complement. Its coefficient of \(\nu^2\) is exactly \(t^TBt\), where \(t=(1,-A_{yy}^{-1}A_{yh})\). This follows either by differentiating the inverse block or by stationarity of \(z^TAz\) on the static response \(z=th\). The microscopic strain seen by the mobile particle is now \(V_t=\sum_j t_jV_j\). If these couplings share the stated range and Clifford form across the probe and both vacuum sectors, the same inequality applies to \(V_t\) and its *relaxed* gain. A clock that cancels the induced strain of the fast sectors also loses that part of the physical stress response. The argument allows arbitrary static mixing and multiple gapped clocks at each regulator. It requires taking the frequency derivative before a possible collapse of a clock gap. [Adiabatic mass from the ground-state response](https://arxiv.org/abs/1309.6354)

The actual fermion and oscillator excitations considered here have gaps at least \(2m_-\) in clock units. At Euclidean frequency \(\nu\), each term in their homogeneous inertia is multiplied by \(\Delta^2/(\Delta^2+\nu^2)\ge [1+\nu^2/(2m_-)^2]^{-1}\). Their ordinary retardation preserves the bound at any fixed low frequency. The analysis assumes a common measurable strain, the specified oscillator kinetic term, passive vacuum sectors, and a regular single tensor pole for the speed interpretation. Independently varying microscopic vertices, couplings to the velocity of the external coframe, Berry terms in the constraint reduction, or extra gapless fields require their own dynamical tests.

The checker integrates the full lattice zone with the displayed finite-range window and equal masses, and separately eliminates four coupled gapped clock coordinates at nonzero frequency. For \(a=L^{-2}\) in unit clock lengths and \(L=16,64,128\), the scaled inertias \(L^2 a^2 I\) were \(0.187529,0.190427,0.190664\). The unit-clock static-strength and speed product fell from \(0.0208301\) to \(0.00032012\) over this interval. The directly relaxed inertia was \(16.24661320\), against \(16.24661332\) from the static tangent. The equal-mass check measures the kinetic bound. A positive spring must be supplied for a propagating pole, as in the unequal-flavor application. [Finite-range and physical-clock calculations](scripts/tensor_dirac_shear_clock_locality.py)
