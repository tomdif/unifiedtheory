# Checks for the tilted time interval

27 December 2026 (New York) · [Bridge implication](WILSON_BIASED_BRIDGE.md) · [Tilted calculation](WILSON_TILTED_DISSIPATION.md) · [Sharpness](WILSON_BRIDGE_THRESHOLDS.md) · [Script](scripts/wilson_bridge_weight_checks.py) · [Record](data/wilson_bridge_weight_checks.json)

The rational replay uses $r=e^\theta$, $x=e^s$. In 755 coefficient tests with 11,899 lags it checks the recurrence, monotonicity of the autocorrelations, the identity for the decay factor and its sign, including both endpoints and $s>\theta$. There are also 104 direct expansions of the translated quadratic forms at finitely supported vectors whose pairings at distances at least two are nonnegative. This includes negative adjacent pairings.

For $2\le n\le5$, both choices of each pin and three target masses, the script builds the full matrices by conditioning the original binary transfer factors. Let $M$ be the diagonal matrix of unnormalized pinned probabilities. Rational elimination verifies that $M(K^2-K)$ is positive semidefinite with nullity two at the 48 matching targets and nullity one for the 48 faster chains. The centered linear witness gives a strictly negative quadratic form for all 48 slower chains. Subtracting its conditional mean is optional in this computation because constants are killed exactly.

The [14 Lean theorems](UnifiedTheory/Audit/WilsonBridgeWeightChecks.lean) include the scalar recurrence, decay factor, coercivity calculation after grouping the nonneighbor terms, equal-rate optimization and negative witness sign. The [axiom checks](scripts/CheckWilsonBridgeWeightChecks.lean) cover the entire module. These tests do not certify the analytic history estimates, translation of the interval inequalities, field-reconstruction assumptions or the open Wilson estimate.

~~~sh
python3 -B scripts/wilson_bridge_weight_checks.py
~~~
