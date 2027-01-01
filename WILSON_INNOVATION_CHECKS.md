# Checks on localization and prediction from a moving cut

27 December 2026 (New York) · [Localization](WILSON_RESIDUAL_LOCALIZATION.md) · [The two fractions](WILSON_TWO_PREDICTION_FRACTIONS.md) · [Prescribed location](WILSON_MOVING_ANCHOR.md) · [Script](scripts/wilson_innovation_checks.py) · [Record](data/wilson_innovation_checks.json)

The finite tests enumerate paths on a periodic transfer chain, with all probabilities and conditional moments in rational arithmetic. For a binary symmetric chain of persistence $t$, the first angle bound is $t/(1+t^2)$. The second fraction used in the checks is $1/(1+t^2+t^4)$, as in [the binary calculation](WILSON_PREDICTION_THRESHOLD.md).

* At five persistences between $1/8$ and $99/100$, stop a single update at two different sites of a seven-site grid. The 210 comparisons verify support, projection error and geometric bounds at each of seven times.
* For 60 functions omitting a pair, compute the three reveal errors exactly. All 60 have nonzero first gain. Check both the two-term and the moving-cut inequality.
* Compare prediction at different positions of a remote cut in 546 instances, including symmetric positive definite transfers with nonconstant row sums. All comparisons here are strict. Only weak monotonicity is used in the proof.
* Check the two strict threshold formulas at 999 rational decay factors, including the example $r=1/2$.

The [14 Lean theorems](UnifiedTheory/Audit/WilsonInnovationChecks.lean) include the innovation inequality, positive root, finite iteration and infinite sequence vanishing arguments. The [axiom queries](scripts/CheckWilsonInnovationChecks.lean) cover the module. The conditional projections on Wilson configurations and the analytic passage to the limit are outside the formalization. The tests provide no estimates of the two Wilson suprema.

~~~sh
python3 -B scripts/wilson_innovation_checks.py
~~~
