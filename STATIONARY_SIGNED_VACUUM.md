# A stationary Einstein functional from local oscillator and fermion ground energies

A massive scalar and a massive Proca field have ordinary local positive Hamiltonians when the coordinate time vector is timelike. Their frequencies can also be realized as *occupied negative* levels of an additional local gapped fermion system. This permits a single microscopic Hamiltonian with a finite signed stationary energy while keeping its Hilbert space positive. A Fourier determinant calculation identifies its stationary curvature limit. The construction assumes a common prescribed geometry for these fields and an external physical time.

## Local realization for a stationary shift

Write the metric as \(ds_L^2=-N^2dt^2+q_{ij}(dx^i+\beta^i dt)(dx^j+\beta^jdt)\) with smooth time-independent \(N,q,\beta\), \(N>0\), and \(\sup|\beta|_q/N<1\). Use orthonormal site variables on a spatial cochain complex with exterior derivative \(d\), adjoint \(\delta\), and pointwise contraction \(I=\iota_\beta\) in the prescribed metric. Denote by \(I_1,I_2\) its action on one- and two-forms. The canonical real variables are ordered as coordinate, momentum. The doubled quadratic energy \(2H\) for the scalar is
\[
 (\pi,N\pi)+(d\phi,N\,d\phi)+m^2(\phi,N\phi)+2(\pi,I_1d\phi).
\]
For the vector it is
\[
 (\pi,N\pi)+(dA,N\,dA)+m^2(A,NA)+m^{-2}(\delta\pi,N\delta\pi)
 +2(\pi,I_2dA)+2(\delta\pi,I_1 A).
\]
In the continuum the last two terms give the spatial Lie derivative of a one-form by Cartan's formula. The longitudinal Proca polarization is retained. The finite regulator uses the same sums, with real local incidence and base-site contraction; no discrete product rule is required for the construction.

Each quadratic matrix \(\mathcal G=L^T L\) has real finite-range factors. For the vector stack the following four rows acting on \((A,\pi)\):
\[
 \begin{gathered}
 m(N-I_1^T N^{-1}I_1)^{1/2} A,\qquad
 N^{1/2}\pi+N^{-1/2}I_2dA,\\
 (N-I_2^T N^{-1}I_2)^{1/2}dA,\qquad
 m^{-1}N^{1/2}\delta\pi + m N^{-1/2}I_1 A .
 \end{gathered}
\]
The scalar uses \(mN^{1/2}\phi,\ N^{1/2}\pi+N^{-1/2}I_1d\phi,\ (N-I_1^TN^{-1}I_1)^{1/2}d\phi\). The square roots shown in these rows act at a single site. In both cases the first two rows make a block triangular matrix \(L_0\) with a finite-range inverse. If \(L_1\) comprises the other rows, \(W=(-L_1L_0^{-1},I)\) annihilates precisely the image of \(L\) in the sense \(\ker W=\operatorname{im}L\).

For the canonical symplectic matrix \(J\), the real oscillators give \(\sum_r\nu_r/2\), where the positive eigenvalues of \(i\mathcal G^{1/2}J\mathcal G^{1/2}\) are \(\nu_r\). Take a separate CAR system with one-particle Hamiltonian
\[
 h_{\rm F}=iLJL^T+\eta W^TW,\qquad \eta>0 .
\]
The polar isometry of \(L\) identifies the restriction to its image with \(i\mathcal G^{1/2}J\mathcal G^{1/2}\). Real antisymmetry supplies eigenvalue pairs \(\pm\nu_r\). In the orthogonal complement only the guard acts, with eigenvalues at least \(\eta\) because \(WW^T\ge I\). Filling every negative level gives \(-\sum_r\nu_r\) exactly. At fixed smooth positive lapse with timelike shift, \(\mathcal G_\beta\ge(1-\sup|\beta|_q/N)\mathcal G_0\). The active frequencies are bounded below by \((1-\sup|\beta|_q/N)m\min N\) by the inverse symplectic norm or the static gap. Locality, the inactive gap and the sign of the energy do not require negative-norm oscillators.

Use \(m_j^2=jM^2,\ c=(-1,3,-3,1)\). In units of individual real-boson zero-point energies, require multiplicity \(c_j\) for Proca and \(-3c_j\) for the scalar. To implement either integer \(w\), take \(r=\max(0,\lceil-w/2\rceil)\) filled CAR copies and \(w+2r\) real bosons. Their actual combined ground energy is \(w\sum_r\nu_r/2\). This is an engineered field content with no independent pure-geometry energy added. [Static factorization and independent finite tests](STATIC_PROCA_CLOCK_PORTS.md)

## Identifying the stationary determinant

On a positive Euclidean metric \(ds_E^2=N^2d\tau^2+q_{ij}(dx^i+b^id\tau)(dx^j+b^jd\tau)\) the norm of a form written \(d\tau\wedge e+B\) is the integral of \(N^{-1}|e-\iota_bB|_q^2+N|B|_q^2\). Use the Fourier symbol \(i\omega\) for \(\partial_\tau\). This formula also defines local cochain Gram matrices with a triangular shear of determinant one. Continue the real coefficients \(b\) to \(-i\beta\) *after* forming the real Euclidean quadratic form. Conjugating the continued shift a second time would give the wrong determinant.

For a scalar the Euclidean time derivative becomes \(\partial_\tau-\iota_b d\). For Proca, write the temporal component as \(a=\tilde a+\iota_b A\). The electric term then involves \((\partial_\tau-C_b)A-d\tilde a\), \(C_b=\iota_b d+d\iota_b\), and the temporal mass term involves \(m^2|\tilde a|^2/N\). Eliminating \(\tilde a\) by its positive static Schur complement gives time inertia \(K^{-1}\) with \(K=N+m^{-2}d N\delta\), independent of \(b\). On continuing \(b=-i\beta\), the resulting quadratic action is exactly the one obtained by Gaussian integration over the physical canonical momentum with Weyl ordering. Its frequency determinant, including the momentum factor, is \(\det(\mathcal G+\omega J)=\prod_r(\nu_r^2+\omega^2)\). The determinant with \(-\omega J\) is equal by transposition.

Alternatively the form complex satisfies \(d_1d_0=0\) at each frequency. Decomposing the nonminimal Euclidean Proca quadratic form \(\delta d+m^2\) into exact and orthogonal one-forms gives the log determinant of \(\Delta_{1,g}+m^2\) minus that of \(\Delta_{0,g}+m^2\), up to the longitudinal algebraic mass factors. The temporal Gaussian factor cancels those mass factors. The remaining local Gram factors are independent of \(m\) and of the triangular shift and disappear under \(\sum c_j=0\). This argument uses only matrix determinant identities on the lattice and continues analytically in \(b\); it also applies at zero temporal frequency with positive mass. [Finite cochain proof and harmonic modes](PROCA_STATIC_CANONICAL_DETERMINANT.md) · [Massive-vector determinant](https://arxiv.org/abs/1703.00526)

Consequently, after the common finite mass filter, the stationary energy is the per-unit-coordinate-time determinant
\[
 E_M=\frac{1}{2T}\sum_j c_j
 [\log\det(\Delta_{1,g}+jM^2)-4\log\det(\Delta_{0,g}+jM^2)]_{b=-i\beta}.
\]
Here \(1/T\) means heat-trace density on the infinite time cover or the zero-temperature limit, so no thermal time windings are added. The finite-frequency equality is exact on the specified cochains. On a skew \(3^3\) spatial metric with nonuniform lapse and shift the actual stationary signed energy was \(-0.0021254947\) at \(M=0.8\) in the test units. Full four-dimensional cochain and physical oscillator determinants at four frequencies, including zero, agreed after the mass filter within \(2.5\times10^{-13}\). [Executable nonstatic stationary check](scripts/tensor_stationary_signed_vacuum.py)

## Continuum limit and Einstein term

For smooth static backgrounds the weighted-complex convergence and integrable frequency bounds apply directly. For real Euclidean \(b\) the same arguments apply to the full positive Gram matrices above. Relative to flat cochains the norms are equivalent on compact positive families, and the differential has components \(i\omega,d_a\). Positive singular values are uniformly comparable with the corresponding flat ones. For fixed \(\omega\) the compact inverse on each exact or coexact part converges, and the mass-filtered logarithm has the integrable four-momentum bound \(C_M(1+|k|^2+\omega^2)^{-3}\). [Spatial lattice convergence](PROCA_STATIC_CANONICAL_DETERMINANT.md)

A controlled analytic neighborhood also includes real Lorentzian shifts near zero. One way to obtain it is to conjugate the operators at \(b=0\) to their ordinary fiber norms and use the sesquilinear form of \(\Delta_{p,b}+\mu\), \(\mu\ge M^2\), through the analytically continued Gram matrices. In fixed half-density variables their square roots and inverses are analytic near \(b=0\). At fixed \(\omega\), the first-order Hodge terms use spatial differences and \(i\omega\). The frozen positive symbol at \(b=0\) gives the graph estimate controlling the grid \(H^1\) norm and \(|\omega|\|v\|\) by \(\|D_0v\|+C\|v\|\), by the patch argument for the spatial cochains. On a compact smooth metric/lapse family the continued quadratic form differs from the zero-shift form by at most \(C_M\|b\|_{C^1}\) times the product of these form norms with mass included. This follows by moving one derivative to each side, using bounded sampled coefficients, their first differences and the first-order stencil. The constant is independent of mesh and frequency. Thus the resolvent for sufficiently small complex \(b\) factors as \((\Delta_0+\mu)^{-1/2}(I+A_b)^{-1}(\Delta_0+\mu)^{-1/2}\) with \(\|A_b\|<1\) (here \(\Delta_0\) denotes the zero-shift operator at the *same degree*). The third mass derivative of the log determinant is twice its cubed resolvent trace. The resulting six half-resolvent factors retain the integrable frequency bound. Analytic continuation of the finite-regulator convergence along \(b=z\beta\) follows by local boundedness and convergence on a real interval; the same reasoning in smooth analytic finite-parameter perturbations gives first variations. This proves the continuum identification in a neighborhood of each smooth static background. Extension with uniform bounds up to loss of timelikeness is not claimed. [Stationary Wick rotation and canonical mode sums](https://arxiv.org/abs/hep-th/0104027)

The four-dimensional Hodge rank terms now cancel **covariantly**. The Ricci endomorphism on four-dimensional one-forms gives \(-R_g\) in the first heat coefficient of the difference. The standard heat expansion on the smooth time cover per unit time gives, at zero shift and in the analytic stationary neighborhood,
\[
 E_M=-C M^2\int_\Sigma N\sqrt q\,[R_q+K_{ij}K^{ij}-K^2]\,d^3x+O_{q,N,\beta}(1),
 \quad C={9\log3-14\log2\over32\pi^2}>0,\quad
 K_{ij}=-{\nabla_i\beta_j+\nabla_j\beta_i\over2N}.
\]
The sign of \(K_{ij}\) may be reversed together with the normal convention. The compact spatial divergence integrates to zero. The heat expansion continues in the same neighborhood since the principal symbol remains uniformly sectorial and the coefficient formulas are local analytic expressions in the metric. The order of limits is continuum resolution at fixed \(M\), then large \(M\) on bounded smooth geometry. There is no volume term. The higher coefficients in *this stationary model* are four-dimensional scalar invariants; in particular two real Euclidean choices of Killing coordinate give the same local expansion on the same metric. Topology, time winding and the common volume normalization must match in comparing exact finite-volume determinants. [Spatial-forms model and two-slicing failure](HODGE_STATIC_CLOCK_LIFT.md)

Stationary variation allows independent spatial functions \(\delta N,\delta\beta^i,\delta q_{ij}\). They span all ten variations of the stationary metric wherever \(N>0\). Because its Einstein tensor is itself stationary, stationarity of the limiting effective action for all those variations is equivalent to all ten vacuum Einstein equations **on that stationary sector**. For a direct kinetic test, flat \(q\), \(N=1\) and \(\beta^y=b\sin(kx)\) give the energy density \(-CM^2 b^2k^2/4\) to leading order in the mass expansion. A longitudinal \(\beta^x=b\sin(kx)\) gives zero at the same order. This identifies the shift response of the vacuum without inserting an Einstein term in the microscopic energy. Newton normalization depends on the chosen masses and multiplicities.

## A direct test outside the stationary sector

The CAR construction reproduces signed *stationary frequencies*. A dynamical metric coupled through the instantaneous Hamiltonian alone has, at fixed finite regulator and in a gapped true vacuum, adiabatic inertia \(2\sum_{n>0}|\langle n|\partial_\sigma H|0\rangle|^2/(E_n-E_0)^3\ge0\) for the homogeneous scale \(q=e^{2\sigma}I\). The canonical oscillator sectors have genuine squeezed-vacuum transitions for this perturbation. In the fixed canonical description perpendicular motion into excitations has positive spectral weight for both occupied fermions and oscillators. The Lorentzian ADM action with the stationary coefficient above instead gives inertia per unit spatial volume \(-12 CM^2\) for the unrestricted scale coordinate at unit scale. Thus promoting the same passive geometry variables to unconstrained physical time dynamics fails already at two derivatives. Exact stationary spectra for every parameter also survive parameter-dependent local canonical squeezes, which in general change the dynamical inertia. [Spectral sign and homogeneous metric test](HODGE_LORENTZIAN_KINETIC.md)

The metric, the time prescription, the positive and negative frequency carriers, and their common mass assignments are inputs. The construction does not establish why the microscopic gravity variables would impose the Lorentzian Hamiltonian constraint or carry exactly two propagating massless polarizations. A covariant extrapolation of the literal finite-mass filtered determinant to all dynamical source histories also fails the previously calculated stress spectral test. [Timelike stress cut](HODGE_LORENTZIAN_STRESS_TEST.md)

A separate static measurement tests any proposed covariant dynamical completion at finite mass. Two separated spatial shear sources give a cross response with the wrong sign for a positive covariant stress spectral measure. This uses only the stationary predictions and is independent of local counterterms. [Separated-shear proof and numerical signal](STATIONARY_SHEAR_POSITIVITY.md)

## Independent shear measurement from the physical microscopic Hamiltonian

At \(q=I,N=1\), set \(\beta=b\cos(kx)e_y\) on an axial periodic grid. Put \(s_i(p)=(e^{iap_i}-1)/a\), \(\hat k=2\sin(ak/2)/a,\ p'=p+ke_x,\ \omega=\sqrt{m^2+|s(p)|^2}\), with primes denoting the shifted value. Direct second-order perturbation of the actual scalar and Proca oscillators gives, after the signed mass and field sum,
\[
 {E''(0)\over V}=-{\hat k^2\over4}\sum_j{c_j\over V}
 \sum_p {m_j^2+|s_z(p)|^2\over \omega_j\omega'_j(\omega_j+\omega'_j)}.
\]
For the same profile directed along \(e_x\), the Proca-minus-three-scalar response vanishes at each individual momentum and mass. To obtain these identities put \(K=I+ss^\dagger/m^2\) for the flat Proca momentum stiffness. The shift transfers momentum with matrix \(C=(e_y\cdot s)I+(s'-s)e_y^T\), or \(e_y\cdot s\) for a scalar. The vacuum transition that creates two oscillator quanta uses the symmetrized matrix \(T(p',p)+T(p,p')^\dagger\), where \(T(p',p)=\sqrt{\omega'/\omega}\,K(p')^{-1/2}C K(p)^{1/2}\). For the transverse shift, its squared norm minus three scalar squared norms is \(2\hat k^2(m^2+|s_z|^2)/(\omega\omega')\). The energy denominator and the two real cosine transfers give the displayed coefficient. The masses render the summed large-momentum tail integrable, using the three mass derivatives and the uniform lattice lower bound on \(|s|\).

For comparison in infinite volume, integration over a temporal momentum and then a Feynman parameter gives
\[
 {E''(0)\over V}=-{k^2\over4(4\pi)^2}
 \int_0^\infty {dt\over t^2}\,w_M(t)
 \left[(2+tk^2/2)F(tk^2)-1\right],\qquad
 F(x)=\int_0^1 e^{-xv(1-v)}dv.
\]
The integrand in square brackets is positive at every nonnegative argument: \(F(x)>2/(2+x)\) for \(x>0\), and \(F(0)=1\). Thus a transverse shift lowers the exact stationary vacuum energy to quadratic order even before the large-mass expansion. At \(M=k=1\), box length \(4\pi\), \(64^3,128^3,256^3\) lattices gave \(-0.000331372,-0.000322252,-0.000320160\), against the infinite-space prediction \(-0.000319500\). An independent nonzero-shift finite symplectic diagonalization checks the perturbation normalization. [Shift-response verification](scripts/tensor_stationary_shift_response.py)

This gives a test when the geometric source is promoted to an autonomous slow coordinate. Choose a sufficiently fine finite regulator and large box with the negative shear Hessian above, then give \(b\in[-b_0,b_0]\) the positive kinetic operator \(-\epsilon^2\partial_b^2/2\), without a separate geometry-only potential. Fix \(b_0>0\) sufficiently small that the gapped fast energy \(E(b)\) is strictly decreasing for \(0<b\le b_0\). The time-reversal symmetry of the physical *frequencies* makes \(E\) even. The true joint ground energy lies between \(E(b_0)\) and \(E(b_0)+O(\epsilon^{2/3})\): use a width-\(\epsilon^{2/3}\) trial packet near the endpoint and its fixed fast vacuum, for either hard-wall or reflecting boundary conditions. The fiber energy has a strict gap above \(E(b_0)\) on each smaller interval \(|b|\le(1-\delta)b_0\). Hence the ground-state probability there tends to zero and \(\langle b^2\rangle\to b_0^2\). The endpoint reflects the imposed chart; the sign of the instability already occurs locally at the flat configuration. This avoids confusing zero *mean* shift with selection of a flat Einstein vacuum. The stationary extremal field equations and unconstrained ground-state minimization of geometric registers are physically different tests.

A time-dependent test needs no curved spacetime: a uniform shift can be pulsed through a closed spatial translation in flat Minkowski space. The specified scalar CAR sector produces an active particle–hole pair even when the final coordinate transformation is the identity. The matrix element and a restricted transport correction can both be obtained explicitly. [Closed coordinate pulse and unitary evolution](STATIONARY_CLOCK_PULSE.md)

A second mass trajectory keeps the absolute Newton coefficient fixed while sending every carrier mass to infinity. On smooth stationary metrics its curvature-squared and higher corrections vanish. Even the sub-mass band of physical scalars retains a divergent positive inertia for an unconstrained time-varying volume. [Fixed Newton coupling and dynamical test](STATIONARY_FINITE_NEWTON_LIMIT.md)
