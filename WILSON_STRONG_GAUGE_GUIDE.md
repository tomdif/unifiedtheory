# Guide to the strong Wilson estimates on polynomial boxes

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Integrated bounds](WILSON_BOCHNER_GUIDE.md)

## 1. What is gained

The [empirical estimates](WILSON_STRONG_GAUGE_LAW.md) hold with failure probability smaller than any fixed inverse power of $B=\sqrt b$ in the specified range. On a cube of side $L\sqrt b$ this permits [polynomial concentration of the normalized squared norm](WILSON_POLYNOMIAL_BOCHNER_ESTIMATE.md) in the local integrated lower bound. The powers are chosen for a qualitative separation of the scales. Their numerical thresholds could be extremely large.

1. [Uniform path control](WILSON_UNIFORM_PATH_GAUGE.md) propagates estimates for each path length through overlapping frames. [A finite-range gauge change](WILSON_LOCAL_TRANSVERSE_GAUGE.md) uses the one-axis lazy walk to approximate the transverse potential at every retained site.
2. [The conditional comparison](WILSON_INTERIOR_DENSITY_COMPARISON.md) upper bounds probabilities in a large chart by an affine Gaussian integral. [The harmonic drift calculation](WILSON_HARMONIC_DRIFT.md) uses the original Wilson line tests as well as the conditional covariance to show the Gaussian shifts are small on the sampled exteriors.
3. [Polynomial tile estimates](WILSON_POLYNOMIAL_TILE_LAW.md) compare products of up to 64 entries, at each of the specified subcubes. [The common gauge result](WILSON_STRONG_GAUGE_LAW.md) transfers those tests by a common rotation per subcube and bounds the error in each transfer.
4. [The integrated application](WILSON_POLYNOMIAL_BOCHNER_ESTIMATE.md) keeps the integration by parts in the original law before weighting any quadratic expressions by the sample norm.

## 2. Checks

* [Path tests](scripts/wilson_path_gauge_tests.py) and [output](data/wilson_path_gauge_tests.json) include rational lazy mixtures, filter decompositions and nonlinear gauge changes.
* [Interior tests](scripts/wilson_interior_density_tests.py) and [output](data/wilson_interior_density_tests.json) use three different forests on each of three finite four-dimensional boxes, checking covariance and harmonic mean independence, the discrete harmonic equations and lower approximations.
* [Polynomial tests](scripts/wilson_polynomial_tile_tests.py) and [output](data/wilson_polynomial_tile_tests.json) check rational exponent budgets and compare empirical polynomial derivatives with directional differences.
* [Lean algebra](UnifiedTheory/Audit/WilsonStrongGaugeChecks.lean) and [queries](scripts/CheckWilsonStrongGaugeChecks.lean) check 14 component deductions, including the rational power comparisons.

The tests are finite diagnostics. The probability bounds and measure comparisons are in the proofs above. These length scales are still polynomial in the inverse bare coupling and the conclusions leave the physical gap open.
