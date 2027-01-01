# Checks on the one-endpoint comparison and the time intervals

27 December 2026 (New York) · [Single reversal](WILSON_CENTERED_ARC_MOTION.md) · [Local curvature](WILSON_CLOCK_FEEDBACK.md) · [One spatial size](WILSON_ONE_SPATIAL_BOX.md) · [Script](scripts/wilson_feedback_checks.py) · [Record](data/wilson_feedback_checks.json)

The finite calculation takes nine symmetric stochastic transfers on two through four states with periods 128 and 256. At each of three lags it takes a sign attaining the change in the two-cut law over one step. These signs use exact rational matrix powers. The other quantities use 384-bit ball arithmetic, with equalities checking inclusion of zero and absolute error below $10^{-50}$.

The 324 reversals cover 10,692 triples. They compare the swapped law with the corrected longer ring, check the antisymmetric difference bound and verify the martingale decomposition using the changed bridge normalization. The shorter ring is used twice with its exact half-path likelihood. There are 18 second moment checks and 54 centered entropy sums. The remaining calculations test the time intervals and numerical thresholds at 128, 256 and 384 bits, including 1,818 individual interval updates.

The [18 Lean deductions](UnifiedTheory/Audit/WilsonFeedbackChecks.lean) include exact cancellation of the affine term, the variance constants, the geometric comparison of the quartic cost and iteration for an arbitrary finite number of steps. The [axiom queries](scripts/CheckWilsonFeedbackChecks.lean) cover the module. The mesh limit, operator, field and reconstruction arguments are not formalized. None of the checks establishes a small Wilson covariance.

~~~sh
python3 -B scripts/wilson_feedback_checks.py
~~~
