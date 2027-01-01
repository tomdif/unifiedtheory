# Replay for the improved four-cut estimate

27 December 2026 (New York) · [Claim and hypotheses](WILSON_FOUR_CUT_ALLOWANCE.md) · [Finite checks](scripts/wilson_absolute_update_checks.py) · [Counts](data/wilson_absolute_update_checks.json)

## Calculations

The [arc derivative identity](WILSON_ARC_SCORE.md#3-the-cross-term-is-a-trace) is tested on two-state transfers with eigenvalues $1,t$, using $t=1/3,7/8,9999999/10000000$. The [weighted motion calculation](WILSON_RARE_CUT_VELOCITY.md#3-the-weighted-entropy-telescopes-on-the-same-path) is tested with arbitrary positive matrices of sizes two and three from the script, including one almost reducible matrix, on rings with 22 steps. The tests use both dispersed and single-event weights on the three observed cuts. The correction $\mathbb E_\beta V-\mathbb E_\alpha V$ is **nonzero in every case tested**. The check calculates it again after integrating out the extra variable. The entropy defects and successive conditional square roots use Arb at 240 bits. We make no claim about obtaining uniform asymptotic constants by these finite checks.

For the [absolute update estimate](WILSON_ABSOLUTE_UPDATES.md) we use 18 reversible transition and time choices with nonuniform stationary laws, including examples with two or three almost separated classes. For a given $T$ we calculate the maximum of $\mathcal E(P^T g)$ over sign vectors. This is the supremum over the cube by convexity. We then test the dual energy inequality, the commutator estimate, and the absolute difference bound using exact rational arithmetic. The prefix calculation uses 2, 7 and 17 bits.

| Calculation | Cases |
|---|---:|
| Arc score pairs | 123 |
| Weighted reversals | 30 |
| Weighted sums | 6 |
| Dual energy tests | 528 |
| Commutator bounds | 2,112 |
| Binary index comparisons | 2,196 |
| Absolute transition bounds | 108 |

## Formal scope

The [15 Lean deductions](UnifiedTheory/Audit/WilsonAbsoluteUpdateChecks.lean) include a derivation of the commutator bound for an abstract reversible transition. The type $A$ represents real tests with unit sup bound, with a product and transition powers closed on that type. The one-step estimates assumed for the pairing are Schwarz on the two increments and Schwarz after multiplying their product by a unit-bounded test. The latter is the field `mixed` in the structure. The proof uses smoothing for every such test. [Axiom queries](scripts/CheckWilsonAbsoluteUpdateChecks.lean) cover all statements. The formal part does not construct the Wilson measure, check all prefix decisions, take the continuum limits or prove the required four-cut bound.

~~~sh
python3 -B scripts/wilson_absolute_update_checks.py
~~~
