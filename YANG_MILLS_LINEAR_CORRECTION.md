# Verified linear correction for two-dimensional Yang–Mills heat flow

The linear correction proposed in `WILSON_OBSERVABLE_REFINEMENT.md` is now
implemented and verified on a connection with genuine dependence on both spatial
coordinates. The conditional adjoint certificate passes. A second application
of the original tube theorem, centered on the corrected trajectory with its
required time component, gives a substantially tighter certificate.

For the specified classical SU(2) initial-value problem and unit rectangular
loop at time 1/10, the finest result is

\[
 \boxed{0.997674962291\leq W\leq0.997674975014.}
\]

The new interval is over 6,087 times narrower than the uncorrected certificate
in this test. For the coarser reconstruction the factor exceeds 8,059. These
are reductions of certified uncertainty after adding a linear solve. They are
not claims of those factors in solver speed or actual numerical accuracy.
Using the disjoint certified intervals also proves that the corrected midpoint
output is at least 14 times more accurate than the uncorrected midpoint output
in the finer test.

The continuum theorems are analytic. Two new Lean theorems check the full jet
algebra of the linear operator; the existing supporting proofs remain intact.
The numerical certification uses exact rational residuals and outward interval
transport. A breakthrough or priority claim is not established by this benchmark.

## The two-dimensional test problem

Work on the angular torus \((\mathbb R/2\pi\mathbb Z)^2\), with the
imaginary-quaternion basis satisfying \([E_i,E_j]=2\epsilon_{ijk}E_k\).
The exact initial connection is

\[
\begin{aligned}
 A_{0,1}={}&(1/5+(1/100)\cos x_1)E_1
       +(1/125)\cos x_2 E_2+(3/500)\sin x_1 E_3,\\
 A_{0,2}={}&((1/200)\cos x_1+(1/250)\cos(x_1+x_2))E_1
       +(17/100)E_2+(7/1000)\sin x_2 E_3.
\end{aligned}
\]

The gauge-invariant scalar \(|F_{A_0}|^2\) has nonzero Fourier coefficients
at the noncollinear frequencies (-4,-2) and (-4,-1), checked exactly. Thus its
two-coordinate dependence cannot be removed by a gauge change or reduced to a
single linear spatial coordinate.

The base candidate V uses cutoff 1 in each spatial direction, so there are
nine Fourier labels per Lie-algebra component. Its stored rational nodes define
a piecewise affine trajectory on either 8 or 32 equal time segments of [0,1/10].
The first node equals A0 exactly. The negative Yang–Mills gradient is

\[
 G(V)=(-D_2^VF_V,D_1^VF_V),\qquad
 r=V_t-G(V).
\]

The candidate generator uses a floating solver for the projected gradient
equation. Its internal error estimate is not a certification premise.
Unprojected Fourier convolutions in the independent verifier include all
nonzero residual modes through cutoff 3, including those omitted by the
base solver. Bernstein coefficient bounds cover every time on each segment.

## The verified linear correction

The correction equation is

\[
 z_t=L_Vz-r,\quad z(0)=0,\qquad
 (L_Vz)_i=\sum_jD_j^VD_j^Vz_i+2\sum_j[z_j,F^V_{ji}].
\]

This operator is \(DG(V)z+D_V\operatorname{div}_Vz\). The additional
divergence term fixes the relative gauge and gives the covariant Laplacian
as principal part. Both component identities are checked in Lean over an
arbitrary associative ring, including all spatial first and second jets.
The Python audit independently checks the identity by exact Fourier expansion.

The computed z uses cutoff 3 in each direction, or 49 Fourier labels per
component. Rational endpoint values and endpoint slopes define a continuous
piecewise cubic Hermite reconstruction. The verifier checks its endpoint
values, one-sided slopes, reality, spatial support, time ordering, and exact
initial matching. It then bounds the full linear residual

\[
 s=z_t-L_Vz+r,\qquad\|s\|_\infty\leq S.
\]

Here s has time degree at most 5 and spatial support through cutoff 5. All
generated modes are retained by the verifier, including the modes beyond the
correction solver's cutoff 3. The values below are rounded upward.

| Time segments | Full base residual R at most | Full linear residual S at most | Initial tube radius at most |
|---:|---:|---:|---:|
| 8 | 0.001125244256 | 0.000000030449 | 0.000225048852 |
| 32 | 0.000707285170 | 0.000000008489 | 0.000141457034 |

For 32 segments, the retained part of S is at most 0.000000000720 and the
omitted part at most 0.000000007769. The spatial tail now dominates this
residual. The explicit adjoint estimate in equation (4) of the preceding note
therefore supplies a verified nonlinear remainder for the corrected observable.
Its constants use rational exponential and square-root upper bounds and the
classical inequalities \(3<\pi<22/7\).

## Certifying the corrected trajectory again

A stronger result in this benchmark comes from applying the original tube
theorem to the corrected connection

\[
 U=V+z,\qquad\Psi_U=\operatorname{div}_Vz.
\]

The time component matters: U is a connection in this specified gauge and is
not required to satisfy the temporal-gauge equation. Let

\[
 Q_i(z,D_Vz)=\sum_j\bigl(2[z_j,D_j^Vz_i]-[z_j,D_i^Vz_j]\bigr),\quad
 C_i(z)=\sum_j[z_j,[z_j,z_i]].
\]

Expansion of the Yang–Mills gradient gives the exact identity

\[
 U_t-G(U)-D_U\Psi_U=s-Q(z,D_Vz)-C(z). \tag{1}
\]

This follows from the relative-gauge expansion used by the first certificate.
The diagnostic script also checks (1) by an exact nonlinear Fourier calculation
with a nonzero divergence term. It is not inferred from floating agreement.

Let Z bound \(\|z\|_\infty\) over all time, let D bound
\(\|D_Vz\|_\infty\) with the Euclidean norm over all component/derivative
indices, and let K bound \(\|D_1^Vz_2-D_2^Vz_1\|_\infty\). Then

\[
 \boxed{R_U:=S+6ZD+4Z^3\ \geq\ \|U_t-G(U)-D_U\Psi_U\|_\infty,}
 \qquad M_U:=M+K+Z^2\geq\|F_U\|_\infty. \tag{2}
\]

The first bound uses \(|Q|\leq6|z||D_Vz|\), \(|C|\leq4|z|^3\);
the second uses
\(F_U=F_V+D_1^Vz_2-D_2^Vz_1+[z_1,z_2]\) and
\(|[z_1,z_2]|\leq|z|^2\). Exact rational Fourier/Bernstein bounds supply
Z, D and K. Formula (2) bounds the entire nonlinear residual, including all
its modes, without projecting it or explicitly expanding the cubic correction
into coefficients through cutoff 9.

Because U(0)=A0, the new initial error is zero. Every positive rho_U satisfying

\[
 TR_U+4M_UT\rho_U+\tfrac52T\rho_U^3<\rho_U \tag{3}
\]

gives a second continuum tube, with the same exact temporal-gauge initial-value
problem as target after removal of its time component. Smooth uniqueness and
gauge invariance of the closed trace identify the target observable in the
two applications. All inequalities are verified with rational arithmetic.

| Time segments | Z at most | D at most | New full residual R_U at most | New tube radius at most |
|---:|---:|---:|---:|---:|
| 8 | 0.000042408729 | 0.000121658056 | 0.000000061406 | 0.000000012282 |
| 32 | 0.000040600760 | 0.000119273958 | 0.000000037545 | 0.000000007509 |

This gives a constructive quadratic residual reduction whenever the verified
quantities satisfy \(Z,D=O(R)\) and \(S=O(R^2)\), on a fixed interval with
bounded curvature. The statement is conditional on those bounds; one experiment
does not establish an asymptotic rate for an entire refinement family. Unlike
the curve-current adjoint estimate, this second certificate also bounds the
corrected connection itself in a suitable relative gauge.

## A second-order path quadrature allowance

The loop is \((0,0)\to(1,0)\to(1,1)\to(0,1)\to(0,0)\).
Each side uses 256 midpoint exponentials. A first-order Lipschitz quadrature
allowance would obscure much of the gain from the correction, so the verifier
uses the following analytic bound.

On one interval of length h, let a be an anti-Hermitian generator, with midpoint
value a0, and bounds \(|a_0|_{\rm op}\leq A\),
\(|a'|_{\rm op}\leq D_1\), \(|a''|_{\rm op}\leq D_2\).
The exact transport differs from \(\exp(ha_0)\) in operator norm by at most

\[
 h^3(D_2/24+AD_1/6)+D_1^2h^4/32. \tag{4}
\]

To prove this, move to the interaction representation, centered at the midpoint.
Its generator is the unitary conjugate
\(B(s)=e^{sa_0}(a(s)-a_0)e^{-sa_0}\), for
\(-h/2\leq s\leq h/2\). Its integral differs from the integral of a(s)-a0
by at most \(2AD_1\int s^2ds=AD_1h^3/6\). The linear Taylor term in
a(s)-a0 integrates to zero, leaving at most \(D_2h^3/24\).
Also \(\int|B|\leq D_1h^2/4\). Unitary Duhamel iteration bounds the
remainder after the first integral by half the square of this last quantity,
which is \(D_1^2h^4/32\). Constant unitary conjugation used to center the
interaction representation preserves the norm.

Unitary telescoping sums the local errors. For two unit sides in each coordinate
direction and n intervals per side, the total allowance is

\[
 2\sum_{i=1}^2\left[
   \frac{D_{2,i}/24+A_iD_{1,i}/6}{n^2}
   +\frac{D_{1,i}^2}{32n^3}\right]. \tag{5}
\]

All derivative bounds in (5) come from exact Fourier coefficient sums at the
terminal time. The midpoint product itself uses outward 100-bit dyadic intervals
with bounded trigonometric and quaternion-exponential Taylor remainders.
The unit-quaternion trace estimate converts operator errors to trace errors.
Both the base and corrected certificates use this same path method.

## Certified intervals and accuracy comparison

Every endpoint in the table is rounded outward. The baseline already includes
the trace-sensitive improvement from the preceding work.

| Time segments | Uncorrected continuum interval | Linear correction with adjoint remainder | New tube about the correction |
|---:|---|---|---|
| 8 | [0.997613307288, 0.997736821691] | [0.997674332114, 0.997675605191] | [0.997674960990, 0.997674976315] |
| 32 | [0.997636339070, 0.997713789909] | [0.997674706707, 0.997675230597] | [0.997674962291, 0.997674975014] |

The adjoint method narrows the baseline uncertainty by at least 97.020503 and
147.838279, respectively. The new tube narrows it by at least 8059.946457 and
6087.644628. The latter result uses the same computed correction with additional
norm verification; it does not require a second linear solve.

An actual accuracy improvement can also be certified. Let I be the new interval
for the continuum value, B the interval enclosing the exact uncorrected midpoint
product trace, and C the corresponding corrected midpoint interval. Then

\[
 E_{\rm before}\geq\operatorname{dist}(B,I),\qquad
 E_{\rm after}\leq\max_{x\in I,y\in C}|x-y|.
\]

The ratio of this positive lower bound to the upper bound proves improvements
of at least 11.507689 and 14.065564 for the two reconstructions. This conclusion
uses certified intervals alone. It is separate from the much larger reduction
in uncertainty widths.

Independent floating diagnostics integrate the parallel-transport matrix ODE
directly and compare with finer projected trajectories at cutoffs 4 and 5. Their
continuum-proxy traces are approximately 0.9976749687338134 and
0.9976749687338311. They lie inside every relevant certified interval. These
floating values are diagnostics only and are not premises of the certificates.

The exact residual verification took approximately 89 and 347 seconds in this
run, and the additional norm checks approximately 20 and 105 seconds. These are
diagnostic wall times on a shared machine, not controlled performance benchmarks.
No superiority over a competing validated solver has been demonstrated.

## Gauge stress checks and verification scope

For the exact periodic transformations \(g_n(x)=\exp(nx_1E_3)\), with
n=4,16,64, the script recomputes curvature, full base residual, and full linear
residual at a reconstruction endpoint. It verifies their covariance exactly
as rational Fourier polynomials, including the large derivative cancellations.

| n | Potential coefficient bound | Curvature coefficient bound | Base residual coefficient bound |
|---:|---:|---:|---:|
| 4 | 4.805605489068 | 0.103604608795 | 0.001892394367 |
| 16 | 16.805605489068 | 0.103604608795 | 0.001892394367 |
| 64 | 64.805605489068 | 0.103604608795 | 0.001892394367 |

These are endpoint checks, not three additional complete time integrations.
The existing analytic gauge-covariance theorem transfers the full certificate
through a known exact gauge transformation. General Fourier coefficient-sum
bounds remain gauge dependent, and arbitrary reprojection requires new
certification. The experiment demonstrates cancellation and frequency stability
for this specified family; it does not establish an optimal estimator over all
gauge representatives.

The new Lean module checks two full noncommutative linearization identities.
The numerical checks also cover the nonlinear residual identity, zero-background
Laplacian, initial-data mismatch rejection, non-real-field rejection, time-grid
rejection, Hermite matching, and exact gauge covariance. The full continuum
existence/continuation theorem, path quadrature analysis, adjoint proof, and
Python arithmetic implementation remain outside Lean.

## Reproduction and research status

The stored candidates can be certified with the Python standard library:

```sh
python3 scripts/verify_yang_mills_linear_correction.py
python3 scripts/verify_yang_mills_recentered_correction.py
lake build UnifiedTheory.LayerA.YangMillsLinearCorrection
lake env lean scripts/CheckYangMillsLinearCorrection.lean
```

Floating candidate regeneration and independent diagnostics require NumPy and
SciPy:

```sh
python3 scripts/generate_yang_mills_linear_correction.py
python3 scripts/check_yang_mills_linear_correction.py
```

After regenerating candidates, rerun both verifiers before the diagnostics.
Source, candidate, audit and prior-stage hashes are recorded in
`data/yang_mills_linear_correction_verification.json`. The previous certified
artifacts have been preserved.

This completes the proposed implementation and a genuinely two-dimensional
test. Defect correction and validated parabolic integration are established
ideas; for relevant overlap see [Lessard and Takayasu](https://arxiv.org/abs/2610.29871)
and the goal-oriented error-estimation sources in the preceding note. The
specific relative-gauge formulation and the observed gains warrant independent
review. A stronger novelty claim requires a detailed comparison with existing
methods and broader benchmarks, including difficult data, longer times and
controlled computational costs.
