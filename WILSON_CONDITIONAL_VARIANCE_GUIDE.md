# Guide to conditional variance at weak bare coupling

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Review of scope](WILSON_CONDITIONAL_VARIANCE_AUDIT.md)

## 1. Result

For $B=\sqrt b$, $B\le m\le B^{1+1/2000}$ and all periods greater than $400m$, free all links with an endpoint in an $m^4$ vertex cube. On the original four-dimensional $SU(2)$ Wilson law the [variance argument](WILSON_CONDITIONAL_WILSON_VARIANCE.md) gives, for readings bounded by one and invariant under gauges at the interior sites,
$$
        \mathbb E\operatorname{Var}(f\mid F^c)
              \le (1+C B^{-1/1000})\frac{m^2}{3\pi^2 b}
                       \mathbb E|\nabla_F f|^2+O(B^{-\infty}).
$$
The expectations average the actual exterior data. The error is bounded by every fixed inverse power with power-dependent constants and thresholds. The [conditional heat result](WILSON_CONDITIONAL_WILSON_MIXING.md) excludes appreciable weight down to arbitrarily small positive rates below $(3\pi^2-\eta)b/m^2$ for any fixed $0<\eta<3\pi^2$, for bounded tests. This addresses the residual left by [the earlier band estimate](WILSON_CONDITIONAL_SPECTRAL_BAND.md#4-the-residual-question).

## 2. Proof sequence

1. [Exterior-compatible Coulomb section](WILSON_RELATIVE_COULOMB_GUIDE.md). Control straight segments, the gauge Jacobian and the domain after a Gaussian observation. Keep track of the unconditional exceptional probabilities.
2. [Convex quadratic tests](WILSON_CONVEX_QUADRATIC_SCORES.md) and [posterior moment estimates](WILSON_PINNED_WILSON_MOMENTS.md). Use a parameter interpolation on the fixed convex section to control its boundary terms.
3. [Smoothed Hessian](WILSON_SMOOTHED_WILSON_HESSIAN.md), [cubic bounds](WILSON_RELATIVE_CUBIC_BOUNDS.md) and [variance correction](WILSON_RELATIVE_VARIANCE_CORRECTION.md). The nonlinear score costs half a trace at leading order.
4. [Finite trace approximation](WILSON_ONE_LOOP_BOX_TRACE.md) and [flat determinant calculation](WILSON_FLAT_LOOP_DETERMINANT.md). The leading traces cancel in the full four-dimensional integral. [Convexity](WILSON_SMOOTHED_WILSON_CONVEXITY.md) then holds on the required region of observations.
5. [Combine the conditional and smoothed variances](WILSON_CONDITIONAL_WILSON_VARIANCE.md#2-proof) and return to the actual Wilson law. No bound on the global configuration-space gap is used.

## 3. Checks and scope

The [determinant script](scripts/wilson_flat_determinant_tests.py) and [record](data/wilson_flat_determinant_tests.json) use actual quaternion face words, channel determinants and analytic second derivatives. The [trace script](scripts/wilson_relative_trace_tests.py) and [record](data/wilson_relative_trace_tests.json) check finite projected polynomials, cyclic volume traces and exponent budgets. The [convex test](scripts/wilson_convex_score_tests.py) and [record](data/wilson_convex_score_tests.json) compare the quadratic inequality by quadrature and the two variance contributions in Gaussian cases. [Lean deductions](UnifiedTheory/Audit/WilsonSmoothedVarianceChecks.lean) and [queries](scripts/CheckWilsonSmoothedVarianceChecks.lean) cover 15 algebraic statements. [The internal review](WILSON_CONDITIONAL_VARIANCE_AUDIT.md) describes the inputs and limitations, including the separate 14 algebraic checks for the section.

The estimates are in configuration diffusion units on polynomially growing bare boxes. Extending to physical lengths, controlling observables along renormalization and obtaining physical time decay remain open. There is no continuum mass-gap claim.

