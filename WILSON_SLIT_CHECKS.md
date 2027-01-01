# Finite comparisons for the shorter cut separation

27 December 2026 (New York) · [Short-cut sign test](WILSON_SHORT_CUT_SIGNS.md) · [One pair of arcs](WILSON_TWO_CUT_PAIRS.md) · [Script](scripts/wilson_slit_checks.py) · [Record](data/wilson_slit_checks.json)

The script uses nine symmetric, positive definite stochastic transfers of sizes 2, 3 and 4. It tests times 16 and 32 with two separations per time, two ticks and one quarter of the time. It evaluates each pair covariance after grouping the states of the two observations into unordered pairs. The symmetric event table has one entry per unordered pair. The calculation takes every binary assignment to this table. The positive form in the proof explains why these decisions also bound general real readings.

* The 36 sign tests include 336 individual sign vectors and 36 Gaussian averages. The latter use interval arithmetic at 400 bits, including the comparison with the square root of the trace decrement.
* There are 19,728 symmetric event calculations, counting repeated shorter lags in the direct comparisons. All 18 comparisons with a strictly longer arc strictly increase the supremum in this sample. Event probabilities and comparisons use rational arithmetic.
* The constants in the physical implication are checked at 128, 256 and 384 bits. The [17 Lean deductions](UnifiedTheory/Audit/WilsonSlitChecks.lean) cover the scalar implications for moments, constants and probabilities. In the final entropy calculation the numerical upper endpoint is inserted after monotonicity on the small interval. [Axiom queries](scripts/CheckWilsonSlitChecks.lean) cover the whole module.

The script contains no gauge-field simulation and supplies no upper bound on a covariance in the refining Wilson family.

~~~sh
python3 -B scripts/wilson_slit_checks.py
~~~
