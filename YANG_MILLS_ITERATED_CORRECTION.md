# Repeated gauge correction: a resolution barrier and a fairer comparison

Research continuation, 9 November 2026. This is a reproducible numerical and
analytic investigation, not an established breakthrough. It follows
[the first correction study](YANG_MILLS_LINEAR_CORRECTION.md), whose files and
audit hashes remain unchanged.

## What the fairer baseline changes

The previous 6,000–8,000-fold enclosure improvements compared a corrected
trajectory with a low spatial cutoff and piecewise affine time reconstruction.
Those comparisons were valid for their stated baseline, but did not establish
superiority over a direct nonlinear solver.

Here the direct nonlinear solver also gets cubic Hermite time reconstruction.
Its full Fourier residual, including all omitted modes, is checked exactly with
the same continuum tube theorem. Both methods use the same initial data,
angular two-torus, final time 1/10, and unit rectangular Wilson loop.

| Method | Spatial cutoff | Time blocks | Certified continuum interval |
|---|---:|---:|---|
| Direct cubic | 1 | 8 | [0.997643921298, 0.997706207680] |
| Direct cubic | 2 | 8 | [0.997674818494, 0.997675118699] |
| Direct cubic | 3 | 8 | [0.997674963145, 0.997674974158] |
| Direct cubic | 3 | 32 | [0.997674963969, 0.997674973334] |
| Previous first correction | 1 plus correction at 3 | 8 | [0.997674960990, 0.997674976315] |
| Previous first correction | 1 plus correction at 3 | 32 | [0.997674962291, 0.997674975014] |

All displayed endpoints are rounded outward. At matching final spatial cutoff
and time-block count, the direct cubic baseline is slightly tighter. Thus the
earlier large factors should not be presented as evidence of a competitive
advantage. This is still an internal comparison, not a benchmark against a
published validated integrator. Recorded run times are diagnostics on a shared
machine, not controlled performance measurements.

## The exact identity needed to repeat the correction

Write the full defect of a candidate and its time component as

\[
r=U_t-G(U)-D_U\Psi,\qquad
L_Uw=\Delta_Uw+2\sum_j[w_j,F^U_{ji}].
\]

The next linear correction must solve

\[
 w_t=L_Uw-[\Psi,w]-r+s. \tag{1}
\]

The commutator with the time component is essential. Define

\[
 U^+=U+w,\qquad \Psi^+=\Psi+\operatorname{div}_U w.
\]

Expansion gives the exact, unprojected identity

\[
 r^+=s-Q_U(w,D_Uw)-C(w), \tag{2}
\]

where

\[
 Q_i=\sum_j\{2[w_j,D_j^Uw_i]-[w_j,D_i^Uw_j]\},\qquad
 C_i=\sum_j[w_j,[w_j,w_i]].
\]

For the SU(2) normalization used throughout this project, verified all-time
bounds \(Z\ge\|w\|_\infty\), \(D\ge\|D_Uw\|_\infty\),
\(K\ge\|D_1^Uw_2-D_2^Uw_1\|_\infty\), and
\(S\ge\|s\|_\infty\) imply

\[
 R^+\le S+6ZD+4Z^3,\qquad M^+\le M+K+Z^2. \tag{3}
\]

The new Lean module proves the two full nonlinear spatial-jet identities over
an arbitrary associative ring, with the time-component terms retained. It does
not formalize the PDE continuation theorem, numerical verifier, or transport
analysis. An independent exact Fourier test checks a case with nonzero
\([\Psi,w]\) and detects its omission.

Equation (3) gives a conditional quadratic statement. If, uniformly along an
iteration,

\[
 S_k\le cR_k^2,\quad Z_k\le aR_k,\quad D_k\le bR_k,\quad R_k\le\varepsilon,
\]

then

\[
 R_{k+1}\le C R_k^2,\qquad C=c+6ab+4a^3\varepsilon.
\]

If \(CR_0<1\), induction gives
\(R_k\le C^{-1}(CR_0)^{2^k}\), provided those hypotheses continue to hold.
The hypotheses include sufficiently accurate linear solves and adequate
resolution. They are not automatic consequences of (2). Continued validity of
the continuum tube also requires its curvature and smallness conditions.

## Why repeated correction on a fixed grid can stall

The implemented second correction starts from the previous eight-block
trajectory \(U=V+z\), with \(\Psi=\operatorname{div}_V z\).
Computing its full nonlinear defect directly gives an upper bound of about
\(2.34226\times10^{-8}\), sharper than the previous norm-only bound.

A second correction at spatial cutoff 5, still with cubic interpolation on
eight time blocks, only reduces the certified defect bound to approximately
\(1.56902\times10^{-8}\). Its nonlinear remainder in (3) is below
\(5.031\times10^{-18}\). The retained part of the linear defect is about
\(1.56901\times10^{-8}\), while its omitted spatial part is below
\(8.270\times10^{-14}\). This identifies time reconstruction as the main
obstruction in that experiment; the nonlinear remainder is already tiny.

There is also a general elementary obstruction to indefinitely reducing the
full residual in a fixed polynomial time space. It appears inside Yang–Mills
flow itself, in the commuting Fourier mode

\[
 A_1=0,\qquad A_2=v(t)\cos x_1\,E_1.
\]

Its equation is \(v'=-v\). Consider any polynomial \(p\) of degree at most d
with \(p(0)=1\), and put \(R=\|p'+p\|_{L^\infty[0,T]}\).
Variation of constants gives
\(\|p-e^{-t}\|_\infty\le TR\).
With \(h=T/(d+1)\), the (d+1)-st forward difference annihilates p, whereas

\[
 |\Delta_h^{d+1}e^{-t}|_{t=0}=(1-e^{-h})^{d+1}.
\]

The sum of the absolute binomial weights is \(2^{d+1}\), so

\[
 R\ge\frac{(1-e^{-h})^{d+1}}{2^{d+1}T}
 \ge \frac1T\left(\frac{T}{2(d+1+T)}\right)^{d+1}>0. \tag{4}
\]

The last inequality uses \(e^h\ge1+h\). On the first of eight equal blocks
over [0,1/10], a cubic reconstruction therefore has residual at least
\(80/642^4\) for this unit-amplitude mode, regardless of how many corrections
remain in that cubic space. The bound scales with the mode amplitude.
This is a counterexample to an unconditional fixed-resolution quadratic
convergence claim. It is an application of elementary approximation theory,
not a novelty claim. It is not a lower bound for the different noncommuting
benchmark used in the numerical table.

## Higher-order verification

The subsequent candidate uses spatial cutoff 7 and degree-10 time polynomials
on the same eight blocks. Each polynomial interpolates eleven rationally
rounded samples. The first corrected defect is formed exactly before being
passed to the floating generator, avoiding cancellation of large terms in its
small forcing. The generator is untrusted: the verifier reconstructs (1)
independently and checks the full polynomial residual, including omitted modes.

All eight blocks passed. The certified full defect bound decreases from
approximately \(2.34225933\times10^{-8}\) to
\(5.37281689\times10^{-15}\), a reduction of more than 4,359,462 in the
upper bound. The final continuum trace enclosure, with endpoints rounded
outward, is

\[
\boxed{[0.99767496873383130517,\;0.99767496873383189120]}. \tag{5}
\]

The retained linear residual is bounded by approximately
\(5.36678\times10^{-15}\), the omitted spatial part by
\(5.20332\times10^{-19}\), and the nonlinear remainder by
\(5.52024\times10^{-18}\). The retained reconstruction error again sets the
main residual bound, now at a much smaller scale.

The old radius search imposed an arbitrary lower floor of \(10^{-14}\).
A separate postprocessor removes that floor by checking the original strict
tube inequality directly with \(\rho=2TR\). It reuses the audited residual
and actual unitary-transport enclosures, and preserves the original audits.

There is also a certificate of actual observable accuracy, distinct from a
ratio of error bounds. Let I be (5) before decimal rounding, B the validated
trace interval for the first corrected connection, and C the corresponding
interval for the second corrected connection. Then

\[
 |J(U_1)-J(A)|\ge\operatorname{dist}(B,I)
 >4.84330\times10^{-13},\qquad
 |J(U_2)-J(A)|\le\max_{x\in C,y\in I}|x-y|
 <2.931\times10^{-16}.
\]

The exact rational ratio proves an improvement of at least 1652.515015 for
this observable on this initial-value problem. The much larger residual-bound
ratio should not be substituted for this actual-accuracy comparison.
These two correction stages, with different resolutions, do not establish
general asymptotic quadratic convergence.

The numerical results and exact comparison ratios are recorded in
[the continuation manifest](data/yang_mills_iterated_correction_verification.json).
The final higher-order candidate is not matched here against a direct nonlinear
solver at the same cutoff and polynomial degree. No performance advantage for
that candidate is claimed.

## Transport certification without a low-order quadrature floor

For a fixed connection along one edge, let \(U'=Ua\), and let
\(G_j\ge\sup\|a^{(j)}\|_{op}\). Unitarity and repeated differentiation give

\[
 B_0=1,\qquad B_{k+1}=\sum_{j=0}^k {k\choose j}B_{k-j}G_j,
 \qquad \sup\|U^{(k)}\|_{op}\le B_k.
\]

The degree-p Taylor factor for a step of length h has error at most
\(\epsilon=B_{p+1}h^{p+1}/(p+1)!\).
Its coefficients follow the exact quaternion recurrence
\(b_0=1\), \(b_{k+1}=(k+1)^{-1}\sum_{j=0}^k b_{k-j}a_j\).
They are evaluated with outward dyadic intervals.

Taylor factors need not be unitary. If E is the sum of their local operator
error bounds, telescoping and \(\|P_j\|\le1+\epsilon_j\) give a product error
bounded by \(\prod_j(1+\epsilon_j)-1\le E/(1-E)\), for E<1.
This allowance first encloses the trace of the actual unitary transport.
Only that enclosure is then used in the unitary sphere trace refinement for
the PDE error. Applying the sphere estimate directly to the nonunitary Taylor
product would be invalid.

Degree 10 with 16 substeps per side gives an enclosure width of approximately
\(1.54\times10^{-19}\) for the first corrected connection's trace. Checks
include an exact noncommuting constant-field trace, a variable commuting loop
with identity transport, and containment in the earlier rigorous path enclosure.

## Reproduction and scope

Exact verification uses the Python standard library. Floating generators use
NumPy and SciPy. Rational convolution is accelerated by common-denominator
integer arithmetic; coefficients, modes, and time powers are never truncated.

```sh
python3 scripts/yang_mills_direct_cubic_comparison.py verify
python3 scripts/yang_mills_second_correction.py verify
python3 scripts/yang_mills_second_correction.py verify --candidate data/yang_mills_spectral_second_candidates.json --output data/yang_mills_spectral_second_audit.json --path-order 10 --path-subdivisions 16
python3 scripts/sharpen_yang_mills_iterated_certificate.py
python3 scripts/check_yang_mills_iterated_correction.py
lake build UnifiedTheory.LayerA.YangMillsIteratedCorrection
lake env lean scripts/CheckYangMillsIteratedCorrection.lean
python3 scripts/summarize_yang_mills_iterated_correction.py
```

Candidate regeneration uses
`python3 scripts/yang_mills_direct_cubic_comparison.py generate`,
`python3 scripts/yang_mills_second_correction.py generate`, and
`python3 scripts/generate_yang_mills_spectral_second_correction.py`.
Regeneration replaces candidate files and therefore requires re-verification;
floating-library changes can change their rounded coefficients and hashes.

Newton-based rigorous integration of parabolic PDEs is established prior work;
see van den Berg, Breden and Sheombarsing,
[Validated integration of semilinear parabolic PDEs](https://arxiv.org/abs/2305.08221),
published in Numerische Mathematik in 2024, and Lessard and Takayasu's
[2026 preprint](https://arxiv.org/abs/2610.29871).
These references do not establish that this particular gauge certificate is
already published, but they rule out treating validated defect correction or
quadratic Newton improvement by themselves as a new mathematical principle.

The concrete progress is a reproducible repeated gauge correction, an explicit
resolution obstruction, and a fair comparison that weakens the earlier
performance interpretation. Independent mathematical review, broader test
problems, and comparison with existing validated solvers remain necessary
before any novelty or competitive claim.
