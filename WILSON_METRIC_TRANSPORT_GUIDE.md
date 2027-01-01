# Which constants are uniform in the number of observations?

27 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md)

Use the normalized 79-path rule with flat precision 12, $c=1/401$. The following statements are proofs for review. They use different input estimates at the classical and sampled stages.

| Comparison | Depth dependence | Restriction |
| --- | --- | --- |
| [Changing flat action](WILSON_SUCCESSIVE_TANGENT_METRICS.md) | Exact factor 4 per step in the squared tangent norm, with one common metric at each shared level | Quadratic model |
| [Stationary history](WILSON_STATIONARY_METRIC_TRANSPORT.md) | Exact identity with positive difference terms at all depths | Small maximum output curvature, no integrated fluctuations |
| [Global metrics and inverse](WILSON_METRIC_EXTENSION.md) | Uniform positive, upper and locality bounds, with a local estimate for failure of the identity | Metrics on all fields |
| [True conditional expectations](WILSON_SUCCESSIVE_GRADIENT_COSTS.md) | Squared gradient amplification bounded by $4^{s-i}+P/b$ plus a residual $e^{-b/P}$ times a higher gradient norm or final volume times oscillation squared | $P=C(2^s)^a$, $b\ge P$, input at any actual level $i<s$ |

A gain on top of the leading coefficient acts on the covariant differences of the gradient after applying the inverse metric. The gain can vanish at zero momentum. For a passage between any two levels the comparison of weighted and round norms costs one bounded factor at the ends, even for the longest classical histories. The quantum proof still uses the conditional center, velocity and moment estimates of the full prefix. That is where its depth restriction enters.

## Checks

The [Python test](scripts/wilson_tangent_metric_tests.py) and [saved record](data/wilson_tangent_metric_tests.json) compare two calculations of the flat precision. The first propagates all transverse covectors back to the original Wilson input, retaining every intervening pin noise. The second starts with each of the resulting input precisions at the sixteen one-step aliases, builds the cell matrix, and eliminates 49 free links per color. They agreed in 169 momentum and depth cases at input levels 0 through 3. Of these, 95 explicitly differ from using the Wilson precision again. The test also checks preservation of the quadratic cost by the gauge change and the constant-field equality. It uses inversion averaging and $\kappa=8$ as a finite diagnostic. The analytic proof averages over the whole signed permutation group and chooses the constants by inequalities. The test supplies no certified uniform value for $\kappa$.

Separate algebra checks on noncommuting matrices use lengths 1, 2, 4, 16 and 64 for the normalized correction and metric recursions. These tests use artificial matrices. The script also verifies 4,480 directed interval images for the reflection extension. To replay without writing, use Python 3 with NumPy and assertions enabled.

~~~sh
python3 -B scripts/wilson_tangent_metric_tests.py
~~~

The [Lean file](UnifiedTheory/Audit/WilsonMetricResponseChecks.lean) and [axiom queries](scripts/CheckWilsonMetricResponseChecks.lean) cover 14 finite deductions including the gain from adding precision, telescoping over arbitrary finite lengths, geometric summation and the last dual estimate. They compiled without warnings under Lean 4.28.0 with only subsets of propext, Classical.choice and Quot.sound. The analytic inputs, group geometry and continuum problem are outside this formalization.
