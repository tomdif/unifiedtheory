# Checks of the two-round decision bounds

27 December 2026 (New York) · [Wilson application](WILSON_TWO_RESAMPLINGS.md) · [Operator proof](WILSON_DECISION_SPECTRUM.md) · [Constants](WILSON_DECISION_BOUNDS.md) · [Script](scripts/wilson_decision_checks.py) · [Record](data/wilson_decision_checks.json)

The [13 Lean theorems](UnifiedTheory/Audit/WilsonDecisionChecks.lean) include the two Hilbert-space projection identities and the inference from the two lags to the gradient estimate. The remaining checks cover scalar parts of the coarea and iteration arguments. The [axiom queries](scripts/CheckWilsonDecisionChecks.lean) cover the module.

The script checks the numeric threshold table at 144, 256 and 384 bits with interval arithmetic, including the inverse cosines for the Gaussian decision. At 384 bits it tests 25 weakly dependent finite joint laws with two through six possible values for the first reader, exhausting 5,445 three-valued readings. The probabilities, transition powers and disagreement differences use rational arithmetic. For the 570 nonconstant bits it verifies the weighted coarea inequality using the explicit antiderivative, including 13,340 comparisons of slopes, and checks 5,130 sums of losses. Separately it tests the pinned binary-transfer identity for 4,000 bridge laws by rational arithmetic.

These checks do not establish any bound for the thermodynamic Wilson decision supremum. The support arguments for sequences of Markov operators and the continuum field passage are analytic.

~~~sh
python3 -B scripts/wilson_decision_checks.py
~~~
