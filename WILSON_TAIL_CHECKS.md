# Checks of the path inverse and the prediction cost

27 December 2026 (New York) · [Rate proof](WILSON_SHARP_TIME_RATE.md) · [Weighted estimate](WILSON_INTERIOR_PRESSURE.md) · [Bridge script](scripts/wilson_bridge_replay.py) · [Results](data/wilson_bridge_replay.json)

For the two-state test chains with step parameter $1/10$, $1/2$, or $31/32$, the conditional variance comparison is an equality at $\rho=t/(1+t^2)$. The script also uses a three-state positive matrix at the bound $\rho=2/5$. For each choice of endpoints and both orientations it forms the matrix of the variance inequality and checks **all** principal minors by rational arithmetic. It then enumerates interval paths conditional on their endpoint pins, builds the single-site projections and checks the gradient and covariance bounds directly. The tested lengths in steps are 3, 5 and, for binary states, 8.

| Check | Cases |
|---|---:|
| Conditional variance matrices | 42 |
| Principal minors | 198 |
| Bridge laws | 54 |
| Neighboring projection estimates | 936 |
| Commuting updates | 1,458 |
| Site pairs including diagonal | 1,008 |
| Binary angle and energy formulas | 30 |
| Sign entropy and conditional coupling | 12 |

For the last row an unobserved binary variable controls the means of many conditionally independent signs. The computation compares the entropy cost with the full sum of squared conditional predictions, sums the Walsh coefficients and checks the conditional entropy correction. It uses interval logarithms at 220 bits. The energy formula uses 200 bits.

The [Lean deductions](UnifiedTheory/Audit/WilsonTailChecks.lean) include the norm estimates for neighboring updates, a bound summed over update times, the path Green function identities, binary rate comparison, entropy absorption and cell exponents. [Axiom queries](scripts/CheckWilsonTailChecks.lean) cover all 17 statements. The analytic cell estimates, the physical limit and the two additional Wilson estimates in the rate proof are outside those formal checks.

~~~sh
python3 -B scripts/wilson_bridge_replay.py
~~~

