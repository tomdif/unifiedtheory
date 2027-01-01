# Checks of raw pins, reverse sampling and box comparison

27 December 2026 (New York) · [Raw groups](WILSON_PINNED_WHITENING.md) · [Recovery](WILSON_REVERSIBLE_POSTERIOR_MAP.md) · [Increasing boxes](WILSON_INCREASING_BOXES.md) · [Patch test](WILSON_PADDED_CUBE_CRITERION.md) · [Replay](scripts/wilson_raw_pin_checks.py) · [Record](data/wilson_raw_pin_checks.json)

The exact arithmetic script checks 1,503 principal-block quadratic substitutions with input sizes two through eight, including the shift, residual precision and clipping correction. In 1,332 of the tests the last correction in the difference of two energies is nonzero. It recovers the full joint laws for 320 finite triangular samplers including all 20,480 input atoms.

On finite correlated probability spaces the remaining checks include 972 nested pairs of projections, 84 decompositions after adding independent signs, and 252 two-way predictor tests. The two-way example uses an invertible map with one-site read radius, with the image law computed explicitly. It checks the direction of both buffer changes and the squared error identity. The rational replay also tests the ordering of the first 5,000 padded radii.

[Eleven Lean theorems](UnifiedTheory/Audit/WilsonRawPinChecks.lean) cover Hilbert projection identities, the heat comparison's quadratic bound, the scalar pin correction and the ordering of the radii for all nonnegative indices. See the [axiom queries](scripts/CheckWilsonRawPinChecks.lean). The Wilson expansion with raw pins, multiscale sampling and continuum arguments remain analytic proofs for review. The local coefficient test has not been verified for the Wilson system.

~~~sh
python3 -B scripts/wilson_raw_pin_checks.py
~~~
