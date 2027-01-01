# Guide to low conditional Wilson dynamics

28 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Static modes](WILSON_LOG_PROJECTION_GUIDE.md)

## 1. Main conclusions

Use ordinary four-dimensional $SU(2)$ Wilson, $B=\sqrt b$, $B\le m\le B^{1+1/2000}$, all periods greater than $400m$. Hold fixed the exterior of the free links touching an $m^4$ vertex cube. With time in units of $m^2/b$ of the **conditional configuration diffusion**, a lowest mode has rate $3\pi^2+o(1)$.

* [Sharp rate](WILSON_SHARP_CONDITIONAL_RATE.md). The sign of a lowest mode places at least $2/\pi-o(1)$ spectral weight within $o(1)$ of that rate. Combined with [the lower estimate for bounded tests](WILSON_CONDITIONAL_WILSON_MIXING.md), this identifies the first rate carrying appreciable bounded-test weight. It also gives optimality of the leading coefficient of the weak variance bound.
* [Gaussian dynamics](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md). For finitely many fixed relative modes, transition expectations on smooth readings agree up to $O(B^{-1/1000})$ in stationary $L^1$ with independent Ornstein–Uhlenbeck evolutions at their corresponding rates, uniformly in time.
* [Path-space limit](WILSON_CONDITIONAL_DYNAMIC_LIMIT.md). After subtracting the conditional means and identifying the box with the unit four-cube, the full potential and curvature converge in the indicated series spaces on bounded diffusion-time intervals to a free Maxwell potential and its curl.

## 2. Proof and checks

[The low-mode coordinate differential](WILSON_RELATIVE_GAUGE_RESPONSE.md) controls the gradients of [smooth readings](WILSON_CONDITIONAL_SLOW_READINGS.md). [The unsmoothed integration identity](WILSON_CONDITIONAL_STEIN_IDENTITY.md) uses both levels of the earlier Gaussian observation and gives [weak generator equations](WILSON_MODE_GENERATOR_RESIDUAL.md). These equations give the semigroup comparison. [Path bounds](WILSON_CONDITIONAL_PATH_BOUNDS.md) and [the nonlinear remainder estimate](WILSON_CURVATURE_PATH_LIMIT.md) justify convergence on continuous paths.

The [finite script](scripts/wilson_relative_response_tests.py) and [output](data/wilson_relative_response_tests.json) check the gauge differential and dual system, the two linear factors for integration by parts, window bounds and time exponents. [Lean algebra](UnifiedTheory/Audit/WilsonConditionalDynamicChecks.lean) and [queries](scripts/CheckWilsonConditionalDynamicChecks.lean) cover 14 elementary deductions. The analytic proofs remain outside these checks.

These results concern fixed exterior data in a typical set and dynamics on a polynomially growing bare box. The process time is an additional parameter. Its first rate does not imply a mass gap in any of the four spacetime directions of a continuum theory.

