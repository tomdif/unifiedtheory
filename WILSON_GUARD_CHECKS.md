# Finite checks for the separating band and the disagreement test

27 December 2026 (New York) · [Exact script](scripts/wilson_guard_checks.py) · [Record](data/wilson_guard_checks.json) · [Lean deductions](UnifiedTheory/Audit/WilsonGuardChecks.lean) · [Axiom report command](scripts/CheckWilsonGuardChecks.lean)

## 1. Hidden rings

Take a binary circular chain $X$ of length $k$ with weight $s$ for each equal bond and weight 1 for each different bond, and a conditionally independent output $Y$ with relative weight $t$ for each matching bit. Use $(k,s,t)$ equal to $(4,2,5),(6,7,3),(6,9,20),(8,5,4),(8,12,35)$. Sum over all hidden and visible configurations with integer weights.

Retain the hidden and visible values at two opposite sites as the exact separator. Take just the two visible bits as the base observation. For each further pin set leaving at least one unobserved output on each side, the script checks exact conditional independence with the hidden bits retained and the [TV comparison without them](WILSON_GUARD_RECOVERY.md#4-conditional-data-processing). The largest ratio in 117 splits of conditional TV between sides to the mean posterior TV of hidden bits from the base observation is between $.53$ and $.54$. This is a test with actual additional pins.

For the first three rings enumerate every pair of event subsets on the two parity records with mean mass between $1/32$ and $1/2$. The minima of $q/(2m)$ over **71,211** pairs across the three rings, reported separately by ring, are
$$
        103/246,\quad 2971/9650,\quad 184447968611/3382787344482 .
$$
For small relative disagreement the script checks the minority mass and conditional repeat bounds of [the agreement proof](WILSON_GUARD_AGREEMENT.md). It also computes the largest averaged error over the admissible conditioning sublists in the five rings. On 50 seeded sign vectors it checks the variance defect, 600 nonneighbor inner products and the exact weighted derivative identity from [the propagation proof](WILSON_GUARD_PROPAGATION.md), using quadratic distance weights in the identity. Two hundred sets of rational clocks check the choice of the exponential-weight parameters.

## 2. The example

The [auxiliary gauge law](WILSON_GUARD_COUNTEREXAMPLE.md) uses character contractions on a periodic sheet and a [contour argument](WILSON_GUARD_CONTOURS.md). The script checks the rational bounds for bad sites and the flip price, the geometric series in the row estimate and conservative upper bounds at side 16. Separately, on a $3\times3$ periodic square grid, it enumerates all $2^{18}$ edge sets. Of these, 1,024 have even dual degrees, 256 in each winding class. The ones of zero class agree exactly with the cuts obtained by enumerating all $2^9$ spin fields. This last graph calculation is a check of the winding step alone.

~~~sh
python3 -B scripts/wilson_guard_checks.py
~~~

Lean 4.28.0 checked 22 statements with the reported dependency set contained in `[propext, Classical.choice, Quot.sound]`. They include the scalar inequalities in the median integration, the transition from two functions to one conditional variance bound, time parameters and numerical costs. Neither the finite script nor the Lean file formalizes the Wilson history estimates, Haar contractions, entropy argument or continuum reconstruction.
