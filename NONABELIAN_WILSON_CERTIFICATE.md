# A computable Wilson loop error certificate for Yang–Mills heat flow

A smooth computed connection can certify a nearby continuum Yang–Mills heat
trajectory using its full equation residual, its curvature, and its initial-data
error. The comparison uses a gauge defined relative to the computed connection.
This removes the unknown reference-solution regularity constants from the earlier
convergence argument. A closed Wilson trace then has an explicit error bound.

For the nonconstant SU(2) example below, an exact-rational verifier and outward
interval calculation give

\[
  0.997601283943\ \leq\ \tfrac12\operatorname{tr}W_{B(0.1)}(\gamma)
  \ \leq\ 0.997789791662.
\]

Here B is the **classical continuum heat flow** of the specified finite-Fourier
initial connection, and gamma is the counterclockwise unit rectangle. This is a
deterministic observable of one classical solution, not a quantum expectation.
The continuum proof is analytic. Ten supporting algebraic/barrier lemmas are
checked in Lean; the PDE and Python verifier are not fully formalized.

The result is a candidate research contribution. Novelty and significance have
not been established by the preliminary literature comparison below.

## Setting and the computable condition

Work on a flat two-torus with a trivial SU(m) bundle. Connections are pairs of
smooth anti-Hermitian trace-free matrix fields. Write

\[
 D_i^V X=\partial_iX+[V_i,X],\quad
 F_V=\partial_1V_2-\partial_2V_1+[V_1,V_2],\quad
 G(V)=(-D_2^VF_V,D_1^VF_V).
\]

Use the invariant inner product
\(\langle X,Y\rangle=-\operatorname{Re}\operatorname{tr}(XY)/m\),
and the sum of squared component norms for connection pairs. Choose a bracket
constant kappa with \(|[X,Y]|\leq\kappa|X||Y|\). One may take
\(\kappa=2\sqrt m\). In imaginary-quaternion coordinates for SU(2),
\([u,v]=2u\times v\), both the Lie-algebra norm and the matrix operator norm
are Euclidean, and \(\kappa=2\).

Let V be the computed connection and Psi its chosen time component. Define the
**unprojected** residual

\[
 r=\partial_tV-G(V)-D_V\Psi.
\]

For a smooth exact initial connection A0, obtain certified nonnegative numbers

\[
 \delta\geq\|A_0-V(0)\|_\infty,\qquad
 M\geq\|F_V\|_{L^\infty([0,T]\times\mathbb T^2)},\qquad
 R\geq\|r\|_{L^\infty([0,T]\times\mathbb T^2)}.
\]

**Tube theorem.** If T is positive and a positive radius rho satisfies

\[
 \boxed{\quad
 \delta+TR+2\kappa MT\rho+\frac{5\kappa^2}{8}T\rho^3<\rho,
 \quad} \tag{1}
\]

then there is a solution A with initial value A0, in a gauge specified below,
such that \(\|A-V\|_{L^\infty([0,T]\times\mathbb T^2)}<\rho\).
Removing its time component gives the temporal-gauge solution B of
\(B_t=G(B)\), \(B(0)=A_0\). In particular, for every closed piecewise smooth
loop gamma of coordinate length
\(\ell_1(\gamma)=\int(|\dot\gamma^1|+|\dot\gamma^2|)\),

\[
 \left|\frac1m\operatorname{tr}W_{B(t)}(\gamma)
       -\frac1m\operatorname{tr}W_{V(t)}(\gamma)\right|
 \leq\sqrt m\,\ell_1(\gamma)\rho. \tag{2}
\]

For SU(2) replace the factor square root of m in (2) by 1. Its condition (1) is

\[
 \delta+TR+4MT\rho+\tfrac52T\rho^3<\rho. \tag{3}
\]

The result also holds for V continuous in time and smooth in space, with
piecewise C1 time dependence on a finite partition, provided all required
spatial derivatives extend continuously to the segment endpoints. Residual
bounds are required on every segment. This covers the implemented reconstruction.
It does not require that V solve a projected equation or that the candidate
generator be accurate: a bad candidate can simply fail (1).
Passing is sufficient; failure is inconclusive. Longer intervals can require
successive certified time blocks or a sharper scalar barrier than this simple test.

## Relative gauge and exact error identity

Set \(A=V+e\), and choose

\[
 q=\sum_jD_j^Ve_j,\qquad \Phi=\Psi+q,\qquad
 \partial_tA=G(A)+D_A\Phi.
\]

Thus e is the solution of a strictly parabolic initial-value problem with
initial value \(A_0-V(0)\). With
\(D_t^\Psi e=\partial_te+[\Psi,e]\), direct expansion gives

\[
 D_t^\Psi e_i=\sum_jD_j^VD_j^Ve_i
 +2\sum_j[e_j,F^V_{ji}]
 +\sum_j\bigl(2[e_j,D_j^Ve_i]-[e_j,D_i^Ve_j]
              +[e_j,[e_j,e_i]]\bigr)-r_i. \tag{4}
\]

To verify the expansion, first use
\(F^A_{ji}=F^V_{ji}+D_j^Ve_i-D_i^Ve_j+[e_j,e_i]\).
Commuting the mixed covariant derivatives contributes one
\([e_j,F^V_{ji}]\); expansion of \(D_j^A\) contributes the other.
The derivative of the commutator contributes \([q,e_i]\), which cancels
\([e_i,q]\) from \(D_Aq\). The remaining terms give (4).

Write \(u=|e_1|^2+|e_2|^2\), \(C=[e_1,e_2]\), and
\(d_{ij}=D_i^Ve_j\). Ad-invariance of the inner product gives the **exact**
pointwise identity

\[
\begin{aligned}
 (\partial_t-\Delta)u={}&-2|d_{11}|^2-2|d_{22}|^2
   -|d_{12}+d_{21}|^2-|d_{12}-d_{21}+3C|^2\\
 &+5|C|^2-8\langle F_V,C\rangle
   -2\sum_i\langle e_i,r_i\rangle. \tag{5}
\end{aligned}
\]

In detail, the derivative nonlinearities contribute
\(-6\langle C,d_{12}-d_{21}\rangle\); the cubic terms contribute
\(-4|C|^2\). Combining these with \(-2\sum_{ij}|d_{ij}|^2\)
completes the squares in (5). The curvature contribution is
\(-8\langle F_V,C\rangle\), and \([\Psi,e]\) is orthogonal to e.
The SU(2) reaction identity and square completion are checked by Lean.

Because \(|C|\leq\kappa u/2\), Cauchy–Schwarz gives

\[
 (\partial_t-\Delta)u
 \leq4\kappa Mu+\frac{5\kappa^2}{4}u^2+2R\sqrt u. \tag{6}
\]

No norm of the unknown exact connection appears on the right. In particular,
there is no cutoff inverse-inequality factor and no unknown derivative bound.

## Barrier and continuation proof

Let
\(S=2\kappa M\rho+(5\kappa^2/8)\rho^3+R\).
Condition (1) says \(\delta+TS<\rho\). Choose a sufficiently small positive
epsilon so that
\(\delta+\varepsilon+T(S+\varepsilon)<\rho\), and set

\[
 E(t)=\delta+\varepsilon+(S+\varepsilon)t.
\]

Initially \(u<E(0)^2\). At a hypothetical first contact with \(E(t)^2\),
at a spatial maximum, (6) and \(0<E(t)<\rho\) imply

\[
 (\partial_t-\Delta)u
 \leq2E\bigl(2\kappa ME+(5\kappa^2/8)E^3+R\bigr)
 \leq2ES<2EE'.
\]

This contradicts first contact. Hence \(|e|<E<\rho\) for as long as the
relative-gauge solution exists. Lean verifies the SU(2) scalar factorization,
monotonicity, strict contact inequality, and existence of the affine-barrier
slack. The spatial maximum principle itself is used analytically.

For completeness, the gauge comparison does not assume that a suitable gauge
exists for the entire interval. Expand the covariant Laplacian in (4). Its
principal part is the ordinary Laplacian. On a bounded e ball, the remaining
nonlinearity N satisfies

\[
 |N(t,x,e,\nabla e)|\leq K_0+K_1|\nabla e|,
\]

where the finite constants depend on rho and finitely many derivatives of
the prescribed smooth V, Psi and r. Heat-semigroup iteration gives a local
classical solution from smooth initial data. On a fixed finite interval, the
gradient of its mild equation satisfies, starting from any earlier smooth s,

\[
 \|\nabla e(t)\|_\infty\leq K_2+
 K_3\int_s^t(t-\tau)^{-1/2}\|\nabla e(\tau)\|_\infty\,d\tau.
\]

Here K2 also bounds the initial gradient and the integral of the bounded
reaction term. Iterating this inequality twice uses
\(\int_s^t(t-\tau)^{-1/2}(\tau-s)^{-1/2}d\tau=\pi\),
reducing it to an ordinary Gronwall inequality. The gradient therefore stays
bounded up to any finite endpoint inside the tube. Differentiating (4) and
repeating the argument bounds higher derivatives inductively: the highest
remaining derivative enters linearly with bounded coefficients, and lower
derivatives are already bounded. The local solution consequently continues
through T. For a finite time partition, apply this argument on each segment
and use the continuous endpoint as the next initial value. The same strict
barrier works across the partition; one-sided contact on a new segment gives
the same contradiction.

Finally solve the smooth pointwise matrix ODE \(h_t=h\Phi\), \(h(0)=I\).
It remains in SU(m). The gauge transform
\(B_i=hA_ih^{-1}-(\partial_ih)h^{-1}\) has zero time component and
satisfies \(B_t=G(B)\), \(B(0)=A_0\). This constructs the required exact
trajectory and proves the tube theorem. Standard smooth uniqueness identifies
it with the classical temporal-gauge flow. Existing smooth global theory is
also available in [Cao and Chatterjee, Theorem 3.14 and Appendix B](https://link.springer.com/article/10.1007/s00220-023-04870-y),
with the two-dimensional case obtained by imposing translation symmetry in
the third coordinate.

## Wilson traces and gauge covariance

Use head-to-tail transport \(U'=Ua\), where
\(a(s)=A_i(\gamma(s))\dot\gamma^i(s)\), and \(U(0)=I\).
Unitary variation of constants gives
\(\|U_A-U_V\|_{\mathrm{op}}\leq\int\|a-v\|_{\mathrm{op}}\).
The bound \(\|X\|_{\mathrm{op}}\leq\sqrt m|X|\) and the tube estimate
yield (2). For SU(2), \(\|X\|_{\mathrm{op}}=|X|\).
Normalized trace has absolute value at most the operator norm.

Under a common smooth spacetime gauge g,

\[
 V_i^g=gV_ig^{-1}-(\partial_ig)g^{-1},\qquad
 \Psi^g=g\Psi g^{-1}-g_tg^{-1},
\]

one has \(F_{V^g}=gF_Vg^{-1}\), \(r^g=grg^{-1}\), and
\(e^g=geg^{-1}\). Thus the intrinsic delta, M, R and the same scalar
certificate are unchanged. Closed transports transform by conjugation at
the base point, so the trace for A agrees with that for B. Open transport
matrices have separate endpoint gauge factors and are not asserted equal.

**Computational scope of invariance.** The implemented Fourier coefficient
sum gives upper bounds on intrinsic sup norms. That coefficient sum itself
is gauge dependent. A verified certificate can be transported through any
known exact smooth gauge change, retaining its constants and Wilson interval.
Recomputing Fourier bounds after a gauge change can produce looser numbers;
reprojecting the transformed connection changes the approximation and needs
new certification. No algorithm for an optimal certificate from arbitrary
gauge representatives is claimed.

Initial data are essential: a curvature bound alone cannot distinguish flat
connections with different noncontractible-loop holonomies. The theorem uses
the full connection mismatch delta, including any initial Fourier tail.

## Exact residual verification and interval transport

The example uses angular coordinates on \((\mathbb R/2\pi\mathbb Z)^2\).
Consequently \(\partial_1e^{ikx_1}=ik e^{ikx_1}\). This differs explicitly
from the unit-period convention in the earlier numerical audits. The exact
initial data, in the imaginary-quaternion basis E1, E2, E3, are

\[
 A_{0,1}=(1/5+(1/100)\cos x_1)E_1+(3/500)\sin x_1 E_3,\qquad
 A_{0,2}=(17/100)E_2+(1/200)\cos x_1 E_1.
\]

These are noncommuting, spatially nonconstant two-component fields. They lie
in the x2-independent invariant subspace of the two-dimensional equation.
The current verifier specializes to this subspace; the theorem does not.

The generator integrates \(\dot V_N=P_NG(V_N)\) by direct Fourier
convolution and a floating ODE solver. Stored coefficients are then rounded
to exact rational numbers with denominator dividing 10^12. Between nodes,
the candidate is **defined** by affine interpolation. Its first node equals
the exact finite-polynomial initial data, so the verified delta is zero.
The solver's internal accuracy estimate is not an input to certification.

For each time segment, the verifier constructs F and the full r exactly as
polynomials in the normalized time coordinate theta. F has time degree at
most 2; r has degree at most 3 and spatial support at most 3N. All convolutions
are unprojected. For a power polynomial \(\sum_{k=0}^da_k\theta^k\), its
Bernstein coefficients are

\[
 b_j=\sum_{k=0}^j\frac{\binom jk}{\binom dk}a_k.
\]

Since the Bernstein basis is a nonnegative partition of unity on [0,1],
the maximum absolute real coefficient and maximum absolute imaginary
coefficient bound the real and imaginary parts everywhere on the segment.
Summing these bounds over Fourier modes and Lie/pair components bounds the
pointwise Euclidean norm. This checks the entire time interval, not just
sampled times. Retained and omitted residual modes are reported separately;
their sum bounds the full residual. Radius search returns a result only
after the strict rational inequality (3) passes.

At final time, the loop is
\((0,0)\to(1,0)\to(1,1)\to(0,1)\to(0,0)\), with length 4.
The two horizontal sides use 256 midpoint exponentials each. Vertical
transport is a single exponential per side because the field is independent
of x2. If \(L\geq\|\partial_1V_1\|_\infty\), unitary transport and the
Lipschitz bound give total path quadrature error at most \(L/(2\cdot256)\).

Every scalar operation in the transport evaluation uses outward-rounded
dyadic intervals with denominator 2^100. Fourier sine/cosine values use
24-term Taylor expansions with Lagrange remainders. Quaternion exponentials
use 18th-order Taylor polynomials. With Q bounding the generator's quaternion
coefficient 1-norm, the exponential tail is bounded by

\[
 \frac{Q^{19}}{19!}\frac1{1-Q/20},\qquad Q<20.
\]

The quaternion 1-norm is submultiplicative, so this bounds every remainder
coordinate. Products are enclosed with directed integer rounding. The real
quaternion coordinate is the normalized fundamental trace. Enlarge its
interval by the path quadrature bound and 4 rho, then intersect with [-1,1].
The production verifier imports only Python standard-library modules.

## Results and reproducibility

All four certificates cover [0,1/10]. The table rounds radii upward and
Wilson endpoints outward; exact rational values are stored in the audit JSON.

| Cutoff N | Time segments | Field radius at most | Certified continuum Wilson trace |
|---|---:|---:|---|
| 1 | 8 | 0.000083714579 | [0.997330048609, 0.998061225495] |
| 1 | 32 | 0.000037076125 | [0.997516602424, 0.997874671680] |
| 2 | 8 | 0.000062864184 | [0.997413344632, 0.997977730973] |
| 2 | 32 | 0.000015879356 | [0.997601283943, 0.997789791662] |

For N=2 and 32 segments, the retained-mode residual is at most
0.000078762873 and the omitted-mode residual at most 0.000000633907.
The path allowance is at most 0.000030736435. Increasing the time segments
reduces the retained residual; increasing N reduces the omitted residual.
Thus the certificate indicates which refinement addresses the dominant error.
The interval excludes the identity trace 1, certifying a nonidentity holonomy
for this loop of the exact continuum trajectory.

Independent floating diagnostics integrate 2-by-2 matrix parallel transport
directly. They agree with the quaternion midpoint trace within approximately
1.18e-10, inside the certified path allowance. A cutoff-6 trajectory gives
0.9976955378127375, inside all four certified intervals. These floating
comparisons are diagnostics and supply no premise of the proof.

Reproduce the existing rational candidates without SciPy:

```sh
python3 scripts/verify_yang_mills_wilson_certificate.py
lake build UnifiedTheory.LayerA.NonabelianWilsonCertificate
lake env lean scripts/CheckNonabelianWilsonCertificate.lean
```

To regenerate the floating candidates or run the separate diagnostics:

```sh
python3 scripts/generate_yang_mills_certificate_candidate.py
python3 scripts/verify_yang_mills_wilson_certificate.py
python3 scripts/check_yang_mills_certificate_diagnostics.py
```

The source and result hashes, axiom audit, rejection checks and prior-stage
hash checks are recorded in `data/nonabelian_wilson_certificate_verification.json`.
Regeneration may change rounded candidates with different numerical libraries;
each resulting candidate must be certified again. The current certificate is
for the exact JSON identified by its hash.

## Literature comparison and remaining research question

The general ideas of gauge fixing, residual error estimates, validated PDE
integration, and numerical Wilson flow are established. The relevant comparison
is therefore the particular intrinsic relative-gauge estimate (5)–(6), its
computable radius condition, and its certified observable output.

| Prior work | Established overlap | Difference in the present construction |
|---|---|---|
| [Cao and Chatterjee, A State Space for 3D Euclidean Yang–Mills Theories](https://link.springer.com/article/10.1007/s00220-023-04870-y) | Smooth Yang–Mills heat theory and a gauge-orbit state-space framework. | The certificate concerns an explicitly reconstructed numerical trajectory and its full residual. |
| [Wandelt and Günther, Efficient Numerical Simulation of the Wilson Flow in Lattice QCD](https://imacm.uni-wuppertal.de/fileadmin/imacm/preprints/2014/imacm_14_18.pdf) | Lie-group integrators and adaptive step prediction for lattice Wilson flow. | Here the output is an enclosure for a continuum classical heat-flow observable with spatial truncation included. |
| [Berchenko-Kogan and Stern, Charge-conserving hybrid methods for the Yang–Mills equations](https://www.numdam.org/articles/10.5802/smai-jcm.73/) | Nonabelian numerical structure preservation, specifically local charge conservation. | The problem here is parabolic heat flow and residual-based observable certification. |
| [Akrivis and Larsson, A priori and a posteriori error estimates for discontinuous Galerkin time-discrete methods via maximal regularity](https://www.cs.uoi.gr/~akrivis/AL-dG.pdf) | Reconstruction and residual estimates for parabolic time discretization. | The relative-gauge curvature bound and closed-loop trace are additional geometric ingredients. |
| [Lessard and Takayasu, Rigorous integration of semilinear parabolic PDEs](https://arxiv.org/abs/2610.29871) | Validated Fourier trajectories, omitted-mode bounds and explicit enclosures; a 2026 preprint also treats nonlinear derivatives using smoothing. | The present scalar maximum-principle certificate specializes to Yang–Mills geometry and avoids computing a variational evolution operator. |

This is a scoped comparison, not an exhaustive priority determination. A useful
next research test is whether this curvature-based estimate gives substantially
better, gauge-stable certificates than direct DeTurck Fourier bounds on
connections related by rapidly varying smooth gauge transformations. That
comparison needs an actual competing implementation, a larger fully
two-dimensional benchmark, and independent review of the continuum proof.
No claim of a breakthrough, first result, or solution of a quantum Yang–Mills
problem follows from the present certificate.
