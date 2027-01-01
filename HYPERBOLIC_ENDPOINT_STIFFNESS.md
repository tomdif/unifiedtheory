# An all-coupling lower bound on the interacting two-shear vacuum stiffness

For a chain of \(N\ge2\) hyperbolic-distance bonds, the quantum ground energy required to separate the fixed endpoint shapes exceeds the exact classical strain energy. The excess has a strict size-independent lower bound when expressed as a fraction of the bare quadratic stiffness and the ratio of kinetic to bond coefficients is held fixed. This is a ground-state inequality for the original two-polarization Schrödinger Hamiltonian, valid at finite spatial cutoff. [Original interacting chain and its one-loop strain calculation](QUANTUM_TWO_POLARIZATION_CLOCKS.md)

Use \(N-1\) mobile marked shapes in \(\mathbb H^2\), with invariant measure, kinetic energy \(-A\sum_i\Delta_i\), and measured bond potential \(J\sum_i(\cosh d(q_i,q_{i+1})-1)\), \(A,J>0\). Pin both endpoints to a geodesic, with signed rapidity separation \(\chi\), and write \(H_\chi\) for this Hamiltonian and \(E(\chi)=\inf{\rm spec}(H_\chi)\). The endpoints fix the global noncompact shape. For finitely many sites the potential is confining: a vertex at distance \(R\) from the left endpoint requires some bond of length at least \(R/N\). The resulting exponential growth of the potential makes the heat trace finite at any positive inverse temperature. One way to bound the trace uses the bounded diagonal heat kernel of the free hyperbolic Laplacian and integration of \(e^{-\beta V}\) over the product space. Positivity improvement gives a simple ground. These boundary conditions differ from a ring without pinned endpoints.

## A bound on the full strain energy

In Fermi coordinates \(ds^2=dy^2+\cosh^2 y\,dx^2\), with the endpoints at \(y_0=y_N=0\), let
\[
 w_i=\cosh y_i\cosh y_{i+1},\quad
 C(y)=\left(\sum_{i=0}^{N-1} w_i^{-1}\right)^{-1},\quad D(y)=C(y)-1/N .
\]
Write \(E_0(B)=\inf{\rm spec}(B)\). Then for every real \(\chi\),
\[
 \boxed{\quad E(\chi)-E(0)\ \ge\
 JN[\cosh(\chi/N)-1]+
 E_0\!\left(H_0+\tfrac12J\chi^2D\right)-E(0).\quad}
\]
The first term is exactly the classical minimum, attained at equal geodesic increments. The diagonal addition \(D\ge0\) measures transverse fluctuations in the original unstrained geometry. In particular,
\[
 E''(0)\ \ge\ J\langle C\rangle_{\Omega_0}\ >\ J/N .
\]
The strict sign follows since the interacting ground has positive density and \(D>0\) whenever a mobile transverse coordinate is nonzero. Local analyticity near zero follows from the simple isolated ground and common form domain. The first two endpoint-potential derivatives are bounded in form by a constant times the original endpoint bond plus a constant. Likewise \(C\le\cosh y_1\) is controlled by the left endpoint bond at zero strain.

**Proof.** In these coordinates one bond is \(J[w_i\cosh(\Delta x_i)-\sinh y_i\sinh y_{i+1}-1]\). Condition the imaginary-time path measure on all transverse paths \(y_i(s)\). The longitudinal free paths have centered Gaussian increments with variance \(2A\int\operatorname{sech}^2 y_i(s)\,ds\) over each interval. For a heat trace their increments close periodically, with Lebesgue integration over the initial longitudinal positions. Radial measure and drift depend only on the transverse paths. Conditional on those paths, compare arbitrary longitudinal configurations carrying endpoint data \(\chi\) and \(-\chi\). Write \(\bar x\) for their midpoint and \(v\) for half their difference. At each time \(\sum_i\Delta v_i=\chi\). The mean of the two link potentials minus the midpoint potential is
\[
 J\sum_i w_i\cosh(\Delta\bar x_i)[\cosh(\Delta v_i)-1].
\]
Bound the quadratic part by weighted Cauchy–Schwarz, \(\sum w_i(\Delta v_i)^2\ge C(y)\chi^2\). For the remainder use \(w_i\cosh(\Delta\bar x_i)\ge1\) and convexity of \(u\mapsto\cosh u-1-u^2/2\). Jensen then bounds the last display below by \(JN[\cosh(\chi/N)-1]+J\chi^2D(y)/2\).

The Gaussian longitudinal kinetic factor is log-concave on each time discretization. The midpoint Prékopa–Leindler integral inequality converts the preceding pointwise estimate to an upper bound on the geometric mean of the two conditional heat integrals. The integrals for \(\chi\) and \(-\chi\) are equal by reflection \(x\mapsto-x\). Integrating over \(y\) consequently gives
\[
 {\rm Tr}\,e^{-\beta H_\chi}
 \le e^{-\beta JN[\cosh(\chi/N)-1]}
       {\rm Tr}\,e^{-\beta(H_0+J\chi^2D/2)}.
\]
For the continuous-time argument one may first impose symmetric Dirichlet coordinate boxes, apply the finite-dimensional inequality to the conditional Gaussian bridge at finitely many times with the nonnegative bond potential sampled there, and use Feynman–Kac convergence. Confinement of the longitudinal bridges to a box is a convex restriction and is obtained by refining the time sampling. Exhausting the boxes preserves the inequality. Taking \(-\beta^{-1}\log\) and then \(\beta\to\infty\) proves the assertion. No joint convexity in the transverse coordinates is required. [Prékopa's integral inequality](https://acta.bibl.u-szeged.hu/14411/)

## Strict improvement uniform in the number of bonds

Fix \(|\chi|/N\le s_*\) and any trial width \(w>0\). Define
\[
 K_*=\frac{1}{2w^2}+\frac12+
 \frac JA\left[2(e^{2w^2}-1)+s_*^2(e^{w^2}-1)\right],\quad
 \xi(K)=(\sqrt{1+K}+\sqrt K)^{-2},\quad
 \eta_*=\frac{1}{1-\xi(K_*)/2}-1 .
\]
For every \(N\ge2\) one has
\[
 E(\chi)-E(0)\ \ge\
 JN[\cosh(\chi/N)-1]+\eta_*\,\frac{J\chi^2}{2N},\qquad \eta_*>0.
\]
For differential stiffness take \(s_*=0\) in the constant by continuity at \(\chi=0\).

Here is the uncertainty estimate giving this uniformity. Let \(\Omega_\lambda\) be the ground of \(H_0+\lambda D\), \(\lambda=J\chi^2/2\). Flatten the measure by multiplying each-site wave functions by \(\sqrt{\cosh y}\). The kinetic energy divided by \(A\) becomes
\[
 -\partial_y^2-\operatorname{sech}^2y\,\partial_x^2+
                         (1+\operatorname{sech}^2y)/4 .
\]
Thus the mean \(u=(N-1)^{-1}\sum_i\langle-\partial_{y_i}^2\rangle_\lambda\) is at most \(E_0(H_0+\lambda D)/[A(N-1)]\). As a trial wave function take independent centered Gaussian densities of variance \(w^2\) in each flattened coordinate. Their kinetic energy per site is at most \(A[1/(2w^2)+1/2]\), and expected potential per bond is at most \(J(e^{2w^2}-1)\). The arithmetic-harmonic mean inequality gives \(C\le \sum_i w_i/N^2\) and hence \(\langle D\rangle_{\rm trial}\le(e^{w^2}-1)/N\). Using \(N/(N-1)\le2\) proves \(u\le K_*\).

Let \(x=(N-1)^{-1}\sum_i\langle\tanh^2 y_i\rangle_\lambda\). The commutator of \(-i\partial_y\) with \(\tanh y\) and Cauchy–Schwarz over sites give \(1-x\le2\sqrt{ux}\), so \(x\ge\xi(K_*)\). Sitewise \(2\operatorname{sech} y_i\operatorname{sech} y_{i+1}\le\operatorname{sech}^2y_i+\operatorname{sech}^2y_{i+1}\). Therefore \(\sum_i w_i^{-1}\le N-\sum_{i=1}^{N-1}\tanh^2 y_i\). Applying Jensen to the inverse,
\[
 N\langle C\rangle_\lambda\ge
 [1-(1-1/N)x]^{-1}\ge1+\eta_* .
\]
Finally \(E_0(H_0+\lambda D)-E(0)\ge\lambda\langle D\rangle_\lambda\) by the variational principle. This proves the finite-strain bound as stated.

At native fixed-inertia continuum scaling both \(A\) and \(J\) scale as \(1/a\), so \(J/A\) and the stated fractional lower bound stay fixed. The theorem permits further logarithmic or stronger growth. It gives no upper bound on the running stiffness, no continuum interacting vacuum, and no volume-uniform response for unpinned common motion.

## Independent numerical checks

With \(A=0.5,J=1.2\), \(w=0.5\), the analytic differential bound gives \(N E''(0)/J\ge1.0209078\) for every \(N\ge2\). At \(N=2\) the radial ground gives \(2E''(0)/J=\langle\cosh r\rangle=1.3242064\). This follows independently by combining the two endpoint vectors into their geodesic midpoint: the mobile potential is \(2J[\cosh(\chi/2)\cosh r-1]\).

For \(N=3\), the checker first resolves the full one-site kinetic and endpoint potential on a Dirichlet box, then diagonalizes the original coupled two-mobile-site potential in a truncated product basis. The ground-state Kubo curvature includes all excited states in that basis. Three increasing mesh and basis sizes gave normalized values \(1.4380,1.4345,1.4358\). On the finest discretization the transverse observable gives the lower bound \(1.2285\). At \(\chi=1.5\) direct rediagonalization gave cost \(0.65274\), the spectral lower bound gave \(0.55813\), and the classical cost was \(0.45945\). These numerical values are finite-box and basis approximations; the inequalities above are analytic on the full pinned hyperbolic chain. [Executable ground-state and finite-strain checks](scripts/tensor_hyperbolic_endpoint_stiffness.py)
