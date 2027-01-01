# Finite checks of the four-dimensional cube thresholds

27 December 2026 (New York) · [Statement](WILSON_LOCAL_CUBE_CRITERION.md) · [Propagation](WILSON_BOX_PROPAGATION.md) · [Proof of the multipliers](WILSON_BOX_MULTIPLIERS.md) · [Replay](scripts/wilson_cube_threshold_checks.py) · [Exact record](data/wilson_cube_threshold_checks.json)

The replay uses rational arithmetic for all ten window sizes. It starts from the integer weight lists and frequency cosines in the source, solves a five-variable system for each row, and checks all signs, 1,260 reduced displacements and the remaining infinite tails by the monotone one-dimensional bound. It compares the ten zero-tilt and ten positive-tilt thresholds by exact fractions. No floating-point optimization is needed for verification. The initial lists were chosen with the aid of numerical searches.

The [ten Lean results](UnifiedTheory/Audit/WilsonCubeThresholdChecks.lean) include the finite Gram comparison for arbitrary Hilbert vectors, the positivity of a two-square correction, the time-pair estimate, and the passage from conditional variance to dissipation. See [the axiom queries](scripts/CheckWilsonCubeThresholdChecks.lean). The disintegration over a true Wilson shell, positive-definite representation, analytic propagation, fixed-box hypotheses and reconstruction remain mathematical arguments for review. The local Wilson dissipation inequality is open.

~~~sh
python3 -B scripts/wilson_cube_threshold_checks.py
~~~
