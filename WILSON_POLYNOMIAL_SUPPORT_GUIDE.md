# Guide to the estimate at increasing support radius

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Common gauge input](WILSON_STRONG_GAUGE_GUIDE.md)

## 1. Conclusion and proof

Put $B=\sqrt b$. Under the support, period and relative norm conditions of [the local application](WILSON_POLYNOMIAL_SUPPORT_GAP.md), the integrated curvature plus field derivative cost per unit squared norm is at least
$$
                   4\pi^2 b/m^2-C B^{-1/4000000}.
$$
In particular the leading lower bound applies if $B\le m=o(B^{1+1/8000000})$. This increases the admissible support radius by a small power. The corresponding fixed-multiple result retains the Stokes constant. All statements are asymptotic with no assertion on numerical thresholds.

1. [Quantitative control](WILSON_QUANTITATIVE_SPIN_CONTROL.md) uses block means in place of continuum compactness, keeping all regular bounds uniform in the larger side length.
2. [Finite spin projection](WILSON_FINITE_SPIN_PROJECTION.md) retains a low-frequency residual with explicit norm cost. [Derivative costs](WILSON_FINITE_DERIVATIVE_COSTS.md) track the configuration calculus at increasing filter order.
3. [Corrected spatial energy](WILSON_SPATIAL_CORRECTED_ENERGY.md) writes the surviving energy as the ordinary difference energy of a nearby list plus an additive allowance in the lower bound.
4. [Local quotient bound](WILSON_POLYNOMIAL_SUPPORT_GAP.md) uses its actual support and the discrete sine spectrum. It states the meaning of the quotient for functions of links.

## 2. Checks

[The finite script](scripts/wilson_finite_spin_tests.py) and [output](data/wilson_finite_spin_tests.json) cover nonzero divergence errors, the corrected spatial list, the exponent budgets and the zero-extension sine comparison. [The Lean algebra module](UnifiedTheory/Audit/WilsonQuantitativeBochnerChecks.lean) and [queries](scripts/CheckWilsonQuantitativeBochnerChecks.lean) cover 12 deductions. These finite tests leave the analytic and probabilistic proof steps in the notes.

The generator acts in configuration space. The support refers to the actual gradient list, and spatial truncation of a list can break gauge orthogonality. The resulting bound still leaves open a physical time-transfer gap.
