# Finite checks on prediction and agreement

27 December 2026 (New York) · [Threshold examples](WILSON_PREDICTION_THRESHOLD.md) · [Four-record test](WILSON_SECOND_READING.md) · [Binary test](WILSON_PREDICTION_DYNAMICS.md) · [Two forecasts](WILSON_PREDICTION_LOOPS.md)

The [exact script](scripts/wilson_prediction_checks.py) checks [the recorded counts](data/wilson_prediction_checks.json) with FLINT rational arithmetic. Only the quadratic-root check also uses interval arithmetic at 160 and 240 bits.

| Check | Cases |
|---|---:|
| Positive-transfer reflection comparisons | 72 |
| Martingale windows | 324 |
| Strict Cauchy–Schwarz cases | 288 |
| Positive deficits kept in the recurrence | 108 |
| Pin decision pairs | 4,608 |
| Variance comparisons after the binary test | 2,304 |
| Two-state conditional laws | 720 |
| Product coefficients in both linear tests | 186 |

The transfer tests use two to four states on rings of length 36. They include oriented two-step readings and nearly deterministic kernels. With the anchor kept at tick 18, the projection from the cut at tick $-1$ had strictly smaller squared norm than its shifted reflection bound in all 72 cases. This checks the direction of the comparison in [the reflection argument](WILSON_PINNED_PREDICTION.md#3-why-this-controls-energy-differences). The recurrence is checked with the smallest nonnegative deficit for each tested predictor, including strict failures of the target fraction.

The [Lean file](UnifiedTheory/Audit/WilsonPredictionChecks.lean) checks 17 finite statements including the harmonic bound, one-step iteration with errors, the window comparison, and the coarea and majority constants. [Axiom queries](scripts/CheckWilsonPredictionChecks.lean) report only the standard logical dependencies. Neither the script nor these Lean deductions verify the uniform Wilson inequalities, the continuum construction or the passage to the spectrum.

~~~sh
python3 -B scripts/wilson_prediction_checks.py
~~~

