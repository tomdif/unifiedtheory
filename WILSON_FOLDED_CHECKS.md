# Checks on clipped likelihoods and folded rings

27 December 2026 (New York) · [Reversible transition](WILSON_REVERSIBLE_LIKELIHOODS.md) · [Four-cut comparison](WILSON_FOLDED_PREDICTIONS.md) · [Script](scripts/wilson_folded_checks.py) · [Record](data/wilson_folded_checks.json)

The script checks 24 reversible chains obtained by normalizing symmetric Gram matrices with a positive diagonal added. In addition it folds 24 periodic rings built from symmetric stochastic transfers of sizes 2, 3 and 4. The periods are 16 and 32. Some transitions have an extremely small probability of moving. The test enumerates 9,776 sign decisions across the 48 chains. It uses rational arithmetic for joint and composed probabilities and the finite covariance suprema. It uses 384-bit balls for clipped logs, root distances and affinities. Equalities in ball arithmetic check enclosure of zero with absolute error below $10^{-55}$.

Checks include the likelihood swap on 13,076 ordered triples, the conditional independence identity for three folded states, the difference between one and two transitions, and the descent to unordered pairs. The affine error in the ring tests is bounded using the constant affine function at the earlier endpoint. The examples do not estimate the optimum constant.

The [17 Lean results](UnifiedTheory/Audit/WilsonFoldedChecks.lean) include the expression for a finite involution of weighted observations, the exponential lower bound required for the clipped logarithm and the finite inequality for the squared change of this logarithm under the swap. Other results are scalar implications. See the [axiom queries](scripts/CheckWilsonFoldedChecks.lean). The Gaussian process, operator identities for continuous kernels and Wilson applications remain analytic arguments.

~~~sh
python3 -B scripts/wilson_folded_checks.py
~~~
