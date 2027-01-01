# A proposed bound on the cost of a local color charge

29 December 2026 · Research draft for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Prior rotation problem](WILSON_ROTATION_CURRENTS.md#3-a-sufficient-estimate-permitting-all-pairs-of-links)

For four-dimensional $SU(2)$ Wilson theory in a periodic Gibbs state on $\mathbb Z^4$, let $c$ be a bounded color triple at the origin, with the interior gauge covariance in [the precise statement](WILSON_STRETCHED_COLOR_CHARGE.md#1-statement). Set $t_B=b^{1/200000}$ and $S=e^{t_B}$. On a cube $F$ of side comparable to $S^{4/3}$ centered there, let $Q_k$ be the residual after one conditional link average and $w_k$ be one plus squared distance from the marked midpoint. The proposed estimate is
$$
       \sum_{k\in F} w_k\|Q_k c\|_2^2
          \ge \left(\frac{2}{3\pi^2}-o(1)\right)\frac{t_B}{b}\|c\|_2^2
                    -e^{-t_B^3/100}\|c\|_\infty^2 .
$$
The factor $t_B$ grows faster than the $\log b$ accessible by [pointwise least-squares gauge velocities](WILSON_SHARP_GAUGE_CAPACITY.md). It is obtained here using cancellation under the Wilson integral. The leading factor is a lower bound, with no assertion of optimality.

## Mechanism and scope

1. [Differentiate tests involving earlier times](WILSON_PAST_DERIVATIVE_TRANSPORT.md). An initial one-form is transported with the derivative of the running force. The alternating contraction removes the variations of the transport itself.
2. [Factor the compact shells](WILSON_COMPACT_SHELL_COLUMNS.md). Rotate their columns with a spatially varying angle, so the antisymmetric part is still exactly skew. The remaining difference can be integrated by parts on a single column at the latest time.
3. [Use the integrated rotation](WILSON_LOCAL_ROTATION_IDENTITY.md) and [bound the two surviving terms](WILSON_TRANSPORTED_ROTATION_BOUNDS.md). The first involves only an exterior derivative of the initial form. For the second, subtract a constant rotation before taking absolute values and use its exact cancellation by color equivariance.
4. [Apply this to the adjoint one-form](WILSON_STRETCHED_COLOR_CHARGE.md#3-the-gauge-identity-and-its-two-parts). Its exterior derivative uses only first derivatives of the smoothed color. A weighted comparison with two Bochner bounds gives the link estimate. For the large weights the exceptional contribution is paid using a fourth-moment gradient estimate and the [chart tail](WILSON_STRETCHED_WILSON_CHARTS.md).

The right side has a vanishing rate, and its additive error can dominate the norm for an exponentially rare reading. The [critical response argument](WILSON_CRITICAL_MODE_EXCLUSION.md) would need a uniform rate on the relevant finite tori with sufficiently smaller error, in addition to its other open hypotheses. This calculation gives no continuum mass lower bound.

## Verification

|Finite checks|Selected Lean deductions|
|---|---|
|[Earlier derivatives and graded transport](scripts/wilson_past_transport_checks.py)|[Parity and skew contractions](UnifiedTheory/Audit/WilsonPastTransportBounds.lean)|
|[Shell columns and score identities](scripts/wilson_shell_column_checks.py)|[Local variance and inverse bounds](UnifiedTheory/Audit/WilsonShellColumnBounds.lean)|
|[Rotation against a quadratic interaction and margins](scripts/wilson_rotation_transport_checks.py)|[Weighted estimates](UnifiedTheory/Audit/WilsonRotationTransportBounds.lean)|

The combined runner is `python3 -B scripts/check_wilson_invariant_return.py`. These finite results cover pieces of the calculation. The uniformity in the increasing degree, the chart estimates, and the complete analytic proof require independent review.

