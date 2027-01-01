# A compact Gaussian interpolation for Wilson energy beyond the square-root scale

29 December 2026 · Proposed argument for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Gauge and row inputs](WILSON_SUPERLINEAR_CURVATURE.md)

## 1. Result and limits

For the four-dimensional isotropic $SU(2)$ Wilson law set $B=\sqrt b$, $g=1/B$, $S=B^{51/50}=b^{51/100}$ and $X_f=b(1-\operatorname{Re}U_f)$ with half trace. Use a periodic Gibbs state on the infinite lattice or even periods at least $C_* S\log(2b)$. For information exterior to a sufficiently large fixed multiple of the side $S$ about $f$, the argument gives
$$
 \left\|\mathbb E[X_f\mid\mathcal E]
      -\left(\tfrac34+c_2/b+c_4/b^2\right)\right\|_p
                   \le C_p b^{-51/25}
$$
in any fixed moment. It also gives a centered replacement by a square of a smoothed curl. At distances $m$ within a box of diameter $S/8$ the proposed two-face formula is
$$
   \operatorname{Cov}(X_f,X_h)=\tfrac32\Pi_{fh}^2
      +O\!\left(m^{-8}((m/S)^2+B^{-4/5})\right),
$$
where $m=1+\operatorname{dist}_\infty(f,h)$ and $\Pi$ is the free curl projection. The [product version](WILSON_BEYOND_ROOT_PRODUCTS.md#3-product-result) applies to any fixed number of energies.

These conclusions would extend the [sublinear calculation](WILSON_SUBLINEAR_WINDOW.md) across $D=\sqrt b$. For the symmetric scalar on the infinite lattice the proposed upper bound for the positive spectral edge in lattice units is $O(b^{-51/100})$. At distances $1\ll D=o(S)$ its rescaled positive mass measure is the free quadratic one. Neither a strictly positive lower edge in physical units nor the construction of a nontrivial interacting theory there follows. The distinction is important when comparing these results to the Yang–Mills mass gap problem.

## 2. Steps

1. [Positive compact covariance increments](WILSON_SMOOTH_LINK_SHELLS.md) allow insertion of divergence-free velocities with finite support. A Gaussian bridge adds just enough noise to the filtered links that varying an earlier time does not differentiate later tests in expectation.
2. [The transverse log density](WILSON_TRANSVERSE_WILSON_SCORE.md) gives the exact internal score with both the exponential volume and gauge determinant. [Shortening the cyclic products](WILSON_SHORT_GHOST_CYCLES.md) makes its expansion through order four local to a fixed multiple of the terminal radius.
3. [The interpolation identity](WILSON_FUTURE_TEST_IDENTITY.md) propagates the error in weak tests. [Finite polynomial equations](WILSON_RUNNING_POLYNOMIALS.md) specify the approximations. No convergence of an infinite perturbation series is required.
4. [A flat-field momentum shift](WILSON_FLAT_SHIFT_CANCELLATION.md) removes the zero-momentum part of two potentially large quadratic coefficients. It uses the full lattice symbol and the two Jacobians, and gives separate estimates for a single marked orientation.
5. [The force bounds](WILSON_RUNNING_FORCE_BOUNDS.md) use inversion to remove the linear spatial Taylor term as well. [The price bounds](WILSON_RUNNING_PRICE_BOUNDS.md) use the curl on the marked row. [Six successive integrations](WILSON_FUTURE_ERROR_ESTIMATE.md) control the residual with a fixed number of smaller-scale tests.
6. [A conditional energy prediction](WILSON_BEYOND_ROOT_PRICE.md) and comparison of two scale choices identify the next constant in the ordinary mean. [Changing the smoothed curl between gauges](WILSON_SMOOTH_CURL_COMPARISON.md) permits [separated products](WILSON_BEYOND_ROOT_PRODUCTS.md), with no loss from differentiating the relative rotations. [Spectrum and pressure](WILSON_BEYOND_ROOT_SPECTRUM.md) record consequences.

For the law of the local gauges we use the sup bounds in the [large cube](WILSON_SUPERLINEAR_LOG_ROWS.md#2-reusing-the-improved-scale-in-the-chart) only to control the probability of the corresponding chart domains. Each smaller rooted chart is a function of that cube's own links by uniqueness. It never conditions the outside on the event that the larger cube is in its small gauge. All probabilistic errors of conditional expectations use norms in the original law, and the auxiliary Gaussian fields are integrated out.

## 3. Tests

|Finite computations|Selected Lean identities and implications|
|---|---|
|[Positive filters and bridge matrices](scripts/wilson_smooth_shell_checks.py)|[Filter algebra](UnifiedTheory/Audit/WilsonSmoothShellBounds.lean)|
|[Rooted Jacobian and inverse expansion](scripts/wilson_transverse_score_checks.py)|[Transverse slots](UnifiedTheory/Audit/WilsonTransverseScoreBounds.lean)|
|[Exact non-Gaussian moments with two later tests](scripts/wilson_future_test_checks.py)|[Weak error recurrence](UnifiedTheory/Audit/WilsonFutureTestBounds.lean)|
|[Charged modes and individual orientations](scripts/wilson_flat_shift_checks.py)|[Determinant and quotient coefficients](UnifiedTheory/Audit/WilsonFlatShiftBounds.lean)|
|[Rational estimates and stencil comparison](scripts/wilson_running_power_checks.py)|[Power budgets](UnifiedTheory/Audit/WilsonRunningPowerBounds.lean)|
|[Exact formal Gaussian contraction in two coordinates](scripts/wilson_polynomial_flow_checks.py)|[Polynomial identities](UnifiedTheory/Audit/WilsonPolynomialFlowBounds.lean)|

Use `python3 -B scripts/check_wilson_invariant_return.py` for the combined replay. These checks cover algebra, models and scalar estimates. The density calculation with cutoffs, the probabilistic input estimates, the uniformity of the iteration and the spectral deductions require analytic review.

