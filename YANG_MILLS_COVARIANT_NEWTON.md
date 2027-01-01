# Covariant derivative bounds and adaptive Yang Mills correction

The missing derivative estimate can be obtained from a cancellation in the
covariant heat operator. It yields an explicit local convergence theorem for
smooth SU(2) candidates on the two-torus, starting from checkable curvature and
residual bounds. Correction size and its covariant derivative no longer need
to be assumed small separately.

This is an analytic proof with supporting algebra checked in Lean. It uses
classical linear parabolic solvability and the continuum tube argument from
[the earlier certificate](NONABELIAN_WILSON_CERTIFICATE.md). The full analytic
argument and adaptive-search termination are not formalized. Novelty relative
to established covariant heat-flow and validated-Newton methods is unresolved;
the result should not yet be called a breakthrough.

## Setting and the cancellation

Work on the flat angular torus \((\mathbb R/2\pi\mathbb Z)^2\), with the
SU(2) normalization \([u,v]=2u\times v\). All norms below are pointwise
Euclidean norms on Lie-algebra components and Hilbert sums over spatial and
section indices, followed by a space-time supremum. For a smooth candidate U
and time component Ψ, write

\[
 D_i=\partial_i+[U_i,\cdot],\quad
 D_t=\partial_t+[\Psi,\cdot],\quad
 P=D_t-\sum_jD_jD_j,
\]
\[
 F_{ij}=[D_i,D_j]_{\rm Lie},\qquad
 r_i=\partial_tU_i-D_i\Psi-\sum_jD_jF_{ji}.
\]

The notation for F means \([D_i,D_j]v=[F_{ij},v]\).
The curvature norm uses the single independent component F₁₂, denoted F_U;
it does not count F₂₁ a second time.
The background satisfies the Yang–Mills equation precisely when r=0.
Direct commutation gives

\[
 \boxed{[P,D_k]v=[r_k,v]+2\sum_j[F_{kj},D_jv].} \tag{1}
\]

Indeed, \([D_t,D_k]v=[\partial_tU_k-D_k\Psi,v]\), while

\[
 [\Delta_U,D_k]v=\sum_j[D_jF_{jk},v]+2\sum_j[F_{jk},D_jv].
\]

The terms involving derivatives of curvature cancel on subtracting. This
identity holds for approximate backgrounds too: their full residual remains
as a zeroth-order coefficient. Two operator-ring identities in
`YangMillsCovariantNewton.lean` check this cancellation algebra.

## A derivative bound using curvature and residual

Assume \(\|F_{12}\|_\infty\le M\) and \(\|r\|_\infty\le R\).
Let \(S(t,s)\) be the propagator for \(Pv=0\); the same notation applies to
a finite tuple of adjoint-valued sections. Compatibility of the connection
with the inner product and the maximum principle imply

\[
 \|S(t,s)f\|_\infty\le\|f\|_\infty. \tag{2}
\]

Put \(z=|v|^2\), \(y=|D_Uv|^2\). Equation (1) and the bracket bound give

\[
 (\partial_t-\Delta)z=-2y,
\]
\[
 (\partial_t-\Delta)y
 \le -2|D_U^2v|^2+8My+4R\sqrt{yz}. \tag{3}
\]

For the curvature term, in two dimensions the sum of the two off-diagonal
terms is \(8\langle D_1v,[F_{12},D_2v]\rangle\), bounded above by
\(8M(|D_1v|^2+|D_2v|^2)\). For the residual term use Cauchy–Schwarz over
the spatial and section indices and \(|[a,b]|\le2|a||b|\).

Fix an interval of length h>0, put τ=t−s, and consider H=τy+z.
For 0≤τ≤h, Young's inequality gives

\[
 4R\tau\sqrt{yz}\le
 2R\sqrt h\,\tau y+\frac{2R\tau}{\sqrt h}z.
\]

Consequently
\((\partial_t-\Delta)H\le(8M+2R\sqrt h)H\).
Apply the scalar maximum principle, using H(s)=|f|², and set τ=h. This proves

\[
 \boxed{\|D_U(t)S(t,s)f\|_\infty
 \le\frac{\exp(4Mh+Rh^{3/2})}{\sqrt h}\|f\|_\infty,
 \quad h=t-s.} \tag{4}
\]

The bound contains neither the size of U in a chosen gauge nor derivatives of
F or r. All its input norms are gauge invariant. For smooth f the proof is
classical; approximation extends the propagator bound to bounded data in the
usual smoothing sense. Continuous candidates that are smooth on finitely many
time blocks are also allowed: the maximum-principle argument is applied on
each block, and H is continuous across the interfaces. Spatial derivatives of
the candidate must match there, as they do for continuous finite Fourier
reconstructions with matching endpoint coefficients.

## Bounds for the full correction equation

Define the curvature potential on a connection pair by

\[
 (\mathcal V_Uw)_i=2\sum_j[w_j,F_{ji}],\qquad
 \|\mathcal V_U\|_{op}\le4M.
\]

Consider a zero-initial-value correction

\[
 (P-\mathcal V_U)w=f,\qquad w(0)=0,\qquad \|f\|_\infty\le H_0.
\]

The scalar comparison principle yields

\[
 \|w(t)\|_\infty\le H_0\int_0^t e^{4M(t-s)}\,ds
 \le t e^{4Mt}H_0. \tag{5}
\]

In particular, \(4M\|w(s)\|_\infty+H_0\le e^{4Ms}H_0\), including
M=0 by continuity. Now use Duhamel with the rough propagator S, treating
\(\mathcal V_Uw+f\) as the forcing, and apply (4). The factors
\(e^{4M(t-s)}\) and \(e^{4Ms}\) combine, while
\((t-s)^{3/2}\le t^{3/2}\). Thus

\[
 \boxed{\|D_Uw(t)\|_\infty
 \le2\sqrt t\,e^{4Mt+Rt^{3/2}}H_0.} \tag{6}
\]

No derivative of the forcing is required. In particular, differentiating the
curvature potential directly, which would introduce D_UF, is unnecessary.

For a numerical correction with full linear residual

\[
 s=D_tw-\Delta_Uw-\mathcal V_Uw+r,
\]

we have f=−r+s, hence H₀≤R+S when \(\|s\|_\infty\le S\).
Equations (5) and (6) therefore provide the previously missing bounds for
both correction size and its covariant derivative.

## An explicit convergence region

Consider rational finite Fourier candidates in space and continuous piecewise
polynomials in time, with the same properties for Ψ. Assume the initial
candidate \((U^{(0)},\Psi^{(0)})\) on \([0,1/10]\) satisfies

\[
 \|F_{U^{(0)}}\|_\infty\le\frac{49}{500}=0.098,
 \qquad 0<R_0\le\frac1{800},
 \qquad \|r^{(0)}\|_\infty\le R_0. \tag{7}
\]

These are bounds on the entire approximate trajectory, not only its initial
slice. Initial data for the exact flow are \(A(0)=U^{(0)}(0)\). If the
initial residual is certified to be zero, correction is unnecessary.

At step k, construct a correction with w(0)=0 and certify its full linear
residual using the acceptance rule

\[
 \|s_k\|_\infty\le16R_k^2. \tag{8}
\]

Update

\[
 U^{(k+1)}=U^{(k)}+w_k,\qquad
 \Psi^{(k+1)}=\Psi^{(k)}+\operatorname{div}_{U^{(k)}}w_k.
\]

**Theorem.** Such accepted corrections satisfy, for every k,

\[
 \|F_{U^{(k)}}\|_\infty<\frac1{10},\qquad
 \|w_k\|_\infty\le\frac{11}{100}R_k,\qquad
 \|D_{U^{(k)}}w_k\|_\infty\le\frac7{10}R_k,
\]
\[
 \|r^{(k+1)}\|_\infty\le17R_k^2.
 \tag{9}
\]

One may use \(R_{k+1}=17R_k^2\), or any smaller positive independently
certified bound. With that choice,

\[
 \boxed{R_k\le\frac1{800}\left(\frac1{40}\right)^{2^k-1}.} \tag{10}
\]

**Proof.** Suppose the current curvature is at most 1/10 and R_k≤1/800.
The forcing bound is \(R_k+16R_k^2\le(51/50)R_k\).
Equations (5) and (6), with T=1/10, give

\[
 T e^{4(1/10)T}(51/50)<11/100,
\]
\[
 2\sqrt T\,e^{4(1/10)T+(1/800)T^{3/2}}(51/50)<7/10.
\]

The script checks these strict inequalities with rational upper bounds for
the square root and exponential. The exact recentering identity from
[the preceding study](YANG_MILLS_ITERATED_CORRECTION.md) gives

\[
 R_{k+1}\le16R_k^2+6\|w_k\|_\infty\|D_Uw_k\|_\infty
                 +4\|w_k\|_\infty^3
 \le17R_k^2\le R_k/40. \tag{11}
\]

To close the curvature assumption, expand the new curvature:

\[
 F_{U+w}=F_U+D_1w_2-D_2w_1+[w_1,w_2].
\]

The increment is at most
\(\sqrt2\|D_Uw\|_\infty+\|w\|_\infty^2\).
Since \(R_k\le R_0(1/40)^k\), the total increment over all iterations is
bounded by a convergent geometric sum. In fact,

\[
 \frac{49}{500}
 +\frac{(3/2)(7/10)(1/800)}{1-1/40}
 +\frac{(11/100)^2(1/800)^2}{1-(1/40)^2}
 <\frac1{10}. \tag{12}
\]

Here 3/2 bounds √2. Induction proves (9) without assuming bounds on
individual corrections. Induction in the quadratic recurrence gives (10).

For orientation, (10) guarantees residual bounds of 3.125×10⁻⁵ after one
accepted correction, 1.953125×10⁻⁸ after two, and less than 7.630×10⁻¹⁵
after three. These are worst-case theorem bounds, not three newly executed
numerical corrections. Both original benchmark reconstructions satisfy (7),
and the stored first and higher-order second corrections satisfy (8).

## Why an adaptive acceptance search terminates

Rule (8) alone would still be a conditional numerical requirement. For the
specified finite-representation class, there is a theoretically terminating
search for a correction satisfying it.

Fix one iteration. Its coefficients are smooth in space and piecewise smooth
in time, and its principal operator is the scalar Laplacian times the identity.
Classical linear parabolic theory supplies the zero-initial-value solution of
\((P-\mathcal V_U)w=-r\), smooth on each time block with matching values at
interfaces. For any fixed integer m, finite Fourier truncation and piecewise
polynomial approximation can approximate this solution arbitrarily well in
the norm controlling one time derivative and m+2 spatial derivatives on each
block. Endpoint values can be matched, w(0)=0 imposed exactly, and coefficients
rounded to conjugate-symmetric rationals while retaining arbitrary accuracy.

Choose m>2. The residual map is continuous in that norm. Fourier coefficient
decay then controls the sum over spatial modes of the supremum-in-time
absolute residual coefficients, so approximations exist whose full residual
coefficient sum is strictly less than 16R_k². This argument uses smooth
approximation in a sufficiently strong norm; a mere C⁰ approximation would
not establish convergence of this residual checker.

For each finite rational candidate, the full linear residual is another
finite rational Fourier/time polynomial. Bernstein bounds on each coefficient
are rational and become arbitrarily close to the needed absolute-value bounds
under subdivision of the time interval. It follows that some candidate and
finite verification subdivision pass the strict threshold.

A fair enumeration of rational candidates and verification subdivisions
therefore terminates at every iteration:

```text
Input: rational candidate (U, Psi), certified M0 and R0 satisfying (7).
Until the requested observable tolerance is certified:
    Enumerate finite rational Fourier and piecewise polynomial corrections,
    with w(0)=0 and matching spatial Fourier coefficients at time interfaces.
    Enumerate finite rational time subdivisions for residual verification.
    Accept the first pair whose full linear-residual bound is < 16 R^2.
    Set U := U+w and Psi := Psi+div_U w, using the old U in the divergence.
    Set R := 17 R^2, or a smaller independently verified residual upper bound.
```

“Fair” means enumerating finite descriptions by increasing total description
size, so every fixed rational candidate and verification partition is
eventually tested. Every individual test is finite. This is a termination
argument, not a useful complexity bound. The current implementation checks
proposed candidates and theorem membership; an efficient general adaptive
solver and the exhaustive fallback have not been implemented.

The theorem's constants are gauge invariant. A Fourier coefficient-sum bound
and the computational work needed to obtain it can still depend strongly on
the chosen representation; no gauge-independent runtime bound is asserted.

## Certified convergence of Wilson observables

Use the previously established continuum tube with M=1/10, T=1/10,
zero initial mismatch, and \(\rho_k=2TR_k=R_k/5\). Its sufficient inequality
is strict for \(0<R_k\le1/800\), as checked in Lean. Consequently, for a
closed loop of length L and normalized SU(2) trace J,

\[
 |J(U^{(k)}(T))-J(A(T))|\le\frac L5 R_k. \tag{13}
\]

Each iterate may use a different relative gauge; closed traces are unchanged
by those gauges. All iterates start from the same initial connection and
therefore refer to the same smooth two-dimensional Yang–Mills flow. Exact
flow existence and the tube's gauge comparison are analytic dependencies.

A validated transport calculation can independently reduce path integration
error below any positive requested tolerance for each finite candidate.
This theoretical claim allows both path resolution and interval arithmetic
precision to increase; the stored transport implementation's fixed 100-bit
precision alone cannot deliver arbitrary accuracy.
Combining it with (10) and (13) proves that the adaptive procedure can certify
any requested positive accuracy for a finite collection of closed loops.
This conclusion concerns observables. No claim that the representatives
\(U^{(k)},\Psi^{(k)}\) converge to a smooth connection in every derivative
is needed or made here.

## A counterexample shows why the residual term matters

A bound like (4) depending only on spatial curvature cannot hold for arbitrary
time-dependent backgrounds. On [0,1], take spatially constant fields

\[
 U_1(t)=N t^{N^4}E_3,\quad U_2=0,\quad\Psi=0,
 \qquad N\ge2.
\]

Then F₁₂=0 but \(\|r\|_\infty=N^5\). The rough heat solution with
initial value E₁ is

\[
 v(t)=\exp\!\left(-\frac{4N^2t^{2N^4+1}}{2N^4+1}\right)E_1.
\]

At t=1,

\[
 |D_Uv(1)|=2N\exp\!\left(-\frac{4N^2}{2N^4+1}\right)\ge N.
\]

The last inequality follows from \(4N^2/(2N^4+1)\le1/2\) and
\(e^{-x}\ge1-x\). Thus fixed zero spatial curvature and unit initial
section norm permit arbitrarily large final covariant gradients when the
background residual is uncontrolled. Including that residual is essential.

## Relation to existing work and verification scope

Covariant heat-flow estimates and the special role of Yang–Mills evolution
have substantial prior literature. Arnaudon, Bauer and Thalmaier show that a
drift term in differentiated stochastic parallel transport vanishes precisely
for Yang–Mills heat evolution in
[A probabilistic approach to the Yang–Mills heat equation](https://math.uni.lu/thalmaier/PAPERS/ymspt.pdf).
This is a close structural predecessor to the cancellation used here, although
the argument above is a direct deterministic calculation with a nonzero
background residual.

Oh and Tataru develop covariant parabolic estimates and control of linearized
Yang–Mills heat flow in a substantially more demanding four-dimensional
setting; see sections 4 and 5 of
[The Yang–Mills heat flow and the caloric gauge](https://arxiv.org/abs/1709.08599).
Rigorous Newton-based integration and full-tail validation are also established
in [van den Berg, Breden and Sheombarsing](https://arxiv.org/abs/2305.08221).
The present smooth short-time theorem does not supersede their regularity or
global-flow results. The possible contribution is the explicit residual-aware
estimate and its use in a computable correction criterion; whether this exact
combination is new requires a closer literature review and independent review
of the proof.

The verification covers two operator commutator identities, the Bernstein
absorption algebra, a quadratic remainder estimate, contraction and sequence
bounds, and explicit curvature/tube inequalities: nine Lean theorems in total.
The Python audit additionally performs 204 exact operator and rational
Bochner checks, verifies the exponential majorants, checks the counterexample
constants, and confirms that the preserved benchmarks satisfy the theorem's
thresholds. These checks support the analytic proof rather than replacing it.

```sh
python3 scripts/verify_yang_mills_covariant_newton.py
lake build UnifiedTheory.LayerA.YangMillsCovariantNewton
lake env lean scripts/CheckYangMillsCovariantNewton.lean
python3 scripts/summarize_yang_mills_covariant_newton.py
```
