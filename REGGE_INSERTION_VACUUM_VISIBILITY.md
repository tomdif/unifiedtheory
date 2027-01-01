# Which vacuum preparations preserve a curved Regge boundary phase?

A flat insertion in the common nine-simplex refinement has four displacement directions. This gives a way to test a quantum preparation of the insertion. A fixed smooth preparation loses coherent return in a definite scaling limit. A preparation from the ground state of the finite-spin wave parent can preserve it, with a crossover set by the number of microscopic cells. The calculation specifies a map from four commuting spin observables to the position of the insertion and uses a supplied Regge phase for propagation. The spin Hamiltonian by itself does not establish either identification.

## A coherent amplitude across the flat configuration

Use the Euclidean-signature Regge star with positive triangle areas, squared circumradii \(1,2\), vanishing cosmological constant, and the sign \(+\sum A\delta\). Measure lengths in units of the first circumradius. The tested amplitude is oscillatory, \(e^{iS/\eta}\), where \(\eta\) is a dimensionless action scale in these units. Its definition here is a hypothesis about a local quantum kernel. Let \(u\) increase the nine squared cross-edge lengths together. Write \(x\) for the four Cartesian components of the insertion and \(v\) for the two remaining radial variables. Near the centered flat point the two-height Hessian \(K\) has one positive and one negative eigenvalue. Eliminating the two stationary heights \(v_*(u,x)\) gives the exact expansion
\[
 S_{\rm red}(u,x)=C_0+uC_1+u^2G(u,x),\qquad
 G_{xx}(0,0)=-D,\qquad D=\operatorname{diag}(81/98,81/98,324/98,324/98).
\]
At the symmetric boundary \(G_x(u,0)=0\) for all sufficiently small \(u\), by the independent triangle symmetries. The factors of two in \(D\) come from \(G(0,x)=\tfrac12\partial_u^2 S_{\rm red}(0,x)\). [Exact local existence and insertion curvature](REGGE_STATIONARY_INSERTION.md)

Let \(a(u,x,v)\) be a smooth nonnegative compactly supported amplitude on this chart, positive at the flat saddle on a nonempty open set. It includes the Jacobian if the initial measure is given in squared radial lengths. Write \(Z(u,\eta)=\int a e^{iS/\eta}\,dv\,dx\). Stationary phase in the two heights contributes \(2\pi\eta/\sqrt{|\det K|}\). Their signature is zero throughout the small chart. The smooth parameter-dependent expansion has error \(O(\eta^2)\) in absolute amplitude, uniform over \(x,u\) on the support. Hence at \(u\to0,\eta\to0,\ u^2/\eta\to\lambda\),
\[
 e^{-iuC_1/\eta}\frac{Z(u,\eta)}{Z(0,\eta)}
 \longrightarrow \int e^{i\lambda G(0,x)}d\mu(x),
 \qquad
 d\mu(x)=\frac{ a(0,x,v_*(0,x))\,|\det K(0,x)|^{-1/2}dx}
                 {\int a(0,z,v_*(0,z))\,|\det K(0,z)|^{-1/2}dz}.
\]
This limit measures coherent return after integrating the interior coordinates. Its modulus is strictly smaller than one for every \(\lambda\ne0\). Equality would force \(e^{i\lambda G(0,x)}\) constant almost surely. On an open set of positive density, continuity then makes \(G\) locally constant, contrary to its negative-definite Hessian throughout a sufficiently small chart. At small \(\lambda\), the squared modulus is \(1-\lambda^2\operatorname{Var}_\mu(G)+O(\lambda^4)\) by taking two independent draws. Multiplying the kernel by a boundary-only phase preserves the modulus. The amount of suppression depends on the preparation, and this matrix element alone has no implication of nonunitarity.

## A preparation selected by a microscopic spin Hamiltonian

Use four distinct blocks of the spin parent on a fixed finite graph with positive oscillator mass, under its symmetric-sector selection and occupation bounds. The simplest example has four blocks, \(U=r=1,\ g=0\), occupation coefficient at least \(7/2\), and the exchange and inactive-state penalties satisfying the parent's conditions. Here the exact microscopic ground state is the product of the active cell vacua, which saturates the lower energy bound in equation (8), with zero occupation. In each block choose an active transition \(b=|\Omega\rangle\langle\alpha|\) and define a commuting Cartesian readout
\[
 x_j=R^{-1}\sum_{k=1}^R(b_{jk}+b_{jk}^\dagger)
      =\sqrt{2/R}\,Q_j,\qquad j=1,\ldots,4.
\]
The four observables act on distinct blocks. The map from these readouts to the geometry is a choice of detector. In the product ground each cell returns \(+1,-1\) with equal probabilities because \(\Omega\) has equal squared overlap with the two eigenvectors of \(b+b^\dagger\) in the active two-state plane. Thus \(\sqrt R\,x\) has four independent standardized binomial components and converges to a standard normal vector. Its width is fixed by vacuum dynamics once this detector has been chosen. [Microscopic spin Hamiltonian, ground selection, and oscillator limit](SPIN_BLOCK_WAVE_PARENT.md)

The derivation also works on the coupled fixed finite graph covered by that result. Choose the same transition in the four distinct blocks. The limiting covariance of \(\xi=\sqrt R\,x\) is the corresponding principal submatrix of
\[
 C=\sqrt U\,(r\,\mathbf1+g L_\Gamma)^{-1/2}.
\]
In fact the vacuum vectors converge in the common occupation embedding, and the embedded collective coordinates converge on the finite-occupation core to the harmonic coordinates. For any real linear combination of the four observables, extend the finite matrices by zero on the orthogonal complement. Convergence on the core to the essentially self-adjoint harmonic field implies strong resolvent convergence. Applied to the convergent ground vectors, convergence of characteristic functions of every such linear combination yields joint weak convergence to the stated Gaussian. This uses a fixed graph and nonzero \(r\).

Insert the resulting spin probability for \(x\) in the amplitude above, keeping a fixed smooth height amplitude positive at \(x=v=0\). It may contain a cutoff to the stationary chart. Replacing \(dx\) by the discrete probability is exact for the vacuum expectation of this diagonal detector kernel. Stationary phase in the two continuous heights is uniform in \(x\) and incurs no error that grows with the number of spin outcomes. At \(u\to0,\eta\to0,R\to\infty\) with \(u^2/(\eta R)\to t\) finite, divide by the flat amplitude and remove the phase \((S_{\rm red}(u,0)-C_0)/\eta\). The limit is
\[
 \mathbb E\exp[-it\,\xi^TD\xi/2]
 =\det(\mathbf1+it\,C^{1/2}DC^{1/2})^{-1/2}
\]
with the square-root branch continuous from \(t=0\). To prove it, restrict first to \(|\sqrt R\,x|\le B\). On this set \(R[G(u,x)-G(u,0)]=-\tfrac12(\sqrt R\,x)^TD(\sqrt R\,x)+o(1)\) uniformly. The linear term vanishes by the triangle symmetries. The smooth amplitude and the height determinant tend to their values at the origin. The complement contributes arbitrarily little as \(B\to\infty\), by tightness. The formula follows by a Gaussian integral.

For the independent four blocks the visibility is
\[
 \big[(1+(81t/98)^2)(1+(324t/98)^2)\big]^{-1/2}.
\]
It tends to one if \(u^2/\eta=o(R)\) and is strictly less than one for \(0<|t|<\infty\). At \(t=1/4\) it equals \(0.7548474\). This fixes one observable for this specified vacuum, readout, and propagation rule. The continuous heights still use an independently prescribed oscillatory kernel. Deriving that conditional kernel and the map to physical edges from one Hamiltonian is an outstanding microscopic step.

The verifier computes three directional second derivatives of the full nine-simplex action at each insertion and eliminates the height block. It checks the two local curvatures, contracts the full resulting shape response over narrowing Gaussian samples, and separately evaluates the independent spin blocks' exact binomial expectation of the quadratic phase. The direct star quadrature at widths \(0.030,0.015,0.0075\) gave \(0.75818,0.75722,0.75696\). The Gaussian limit at the same quadrature points was \(0.75683\). Its difference from the analytic value reflects quadrature error. [Direct verifications](scripts/tensor_regge_insertion_visibility.py)

## A test for deriving the missing phase

At fixed flat tangential boundary data, any propagator whose phase is quadratic with field-independent coefficients in the squared edges and other Gaussian variables fails an explicit test. Allow arbitrary affine couplings to those extra variables and to the boundary, and eliminate any nonsingular Gaussian blocks. In the star section, write the six radial squared lengths as
\[
 s_i=|X_i|^2-2X_i\cdot x+|x|^2+v_{\sigma(i)},\qquad \sigma(i)\in\{A,B\}.
\]
The nonlinear \(|x|^2\) translates both free height variables and has unit Jacobian. After the translation all arguments of the phase are affine in \(u,x\) and the integration variables. Their Schur complement again has degree at most two in \(u,x\). In particular \(\partial_{x_i}\partial_{x_j}\partial_u^2 S_{\rm red}=0\). With the flat stationarity and boundary first-variation identities this quadratic reduced phase is independent of \(x\) for every \(u\). Smooth order-one amplitudes leave this conclusion about the leading stationary phase intact.

The corresponding microscopic target in orthonormal insertion coordinates is
\[
 \partial_{x_i}\partial_{x_j}\partial_u^2 S_{\rm red}
 =-\operatorname{diag}(81/49,81/49,324/49,324/49)_{ij}
\]
at the reference geometry. This is a connected nonlinear *phase* response. Reproducing Gaussian ground-state widths or the linear graviton spectrum supplies independent data. To use vacuum dynamics to generate the missing phase one must compute such a response from a coupling to the measured edges. A nonlinear map from microscopic variables into those edges, a geometry-dependent kinetic operator, or non-Gaussian interactions can contribute terms outside the stated quadratic class. The calculation here fixes the value any proposed map or dynamics must reproduce.

## Computing the fourth derivative directly in the spin vacuum

There is a direct independent microscopic calculation of this derivative for a candidate detector. Take **one** symmetric six-flavor block of the parent, \(U=r=1,\ g=0\), and occupation coefficient \(7/2\). Couple a vector \(j\) of classical probes linearly to its native coordinates through \(H(j)=H(0)-j\cdot Q\). This tests the vacuum energy response of one block. The commuting four-block position measurement above is a different experiment. In this block the underlying \(O(6)\) symmetry rotates any real \(j\) into a single flavor. Starting in the vacuum, only occupations \(n=0,\ldots,R\) of that flavor contribute. The exact zero-probe spectrum and neighboring matrix elements in this subspace are
\[
 E_n-E_0=n+\frac{5}{2R}n(n-1),\qquad
 |\langle n+1|Q|n\rangle|^2=\frac{n+1}{2}(1-n/R).
\]
These identities follow directly from the collective spin matrix elements. At fixed \(R\) the zero-source ground state is simple and remains analytic for sufficiently small sources. A fourth derivative needs only the vacuum, the one-quantum state, and the two-quantum state when present. Writing \(s=|j|\), \(\Delta_1=1,\ \Delta_2=2+5/R\), the \(s^4\) coefficient of its energy is \(q_0^4/\Delta_1^3-q_0^2q_1^2/(\Delta_1^2\Delta_2)\), where \(q_n^2=|\langle n+1|Q|n\rangle|^2\). The second term vanishes at \(R=1\). Consequently
\[
 E_R(j)-E_R(0)=-\tfrac12|j|^2+\frac{7}{4(2R+5)}|j|^4+O_R(|j|^6).
\]
For unit orthogonal probe channels \(j=(u,x_1,x_2,x_3,x_4,0)\), the dynamical phase action of the stationary ground \(S_{\rm spin}=-T E_R(j)\) has
\[
 \left.\partial_{x_i}\partial_{x_j}\partial_u^2 S_{\rm spin}\right|_0
 =-\frac{14T}{2R+5}\delta_{ij}.
\]
Independent diagonalization of the full occupation matrix gives \(1.27271,0.482757,0.138614\) for the positive energy derivatives at \(R=3,12,48\), respectively. [Spin matrix verification](scripts/tensor_spin_insertion_response.py)

This produces a nonlinear phase response of the required sign from a microscopic Hamiltonian. With equally normalized channels its four components are identical. For the orthogonal equilateral Regge family with \(a=R_A^2,b=R_B^2\), the two plane coefficients have ratio \(a^2:b^2\). A fixed, shape-independent linear source map and a scalar evolution time can produce only a fixed ratio as the boundary is varied. At fixed \(T\) the microscopic coefficient also vanishes as \(R\to\infty\). Scaling \(T\) with \(R\) can retain the fourth derivative, but does not produce the dependence on the two boundary areas. The bare energy depends on the insertion probes even at \(u=0\). A differential measurement can cancel this by subtracting \(E_R(0,x)\), but the geometric flat-insertion symmetry would have to arise in the dynamics. These are explicit limitations of this vacuum and probe assignment. Coupling the boundary geometry through a fluctuating background, oriented bonds, or different microscopic operators is outside the test.
