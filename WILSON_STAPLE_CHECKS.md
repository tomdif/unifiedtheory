# Checks of the paired-staple bounds

27 December 2026 (New York) · [Products](WILSON_STAPLE_PAIRS.md) · [Paths](WILSON_STAPLE_PATHS.md) · [Independent derivatives](scripts/wilson_staple_checks.py) · [Counts](data/wilson_staple_checks.json) · [Scalar Lean checks](UnifiedTheory/Audit/WilsonStapleChecks.lean) · [Axiom queries](scripts/CheckWilsonStapleChecks.lean)

## 1. Direct link differentiation

Take $m=2,3,4,6,8$ and factor counts $L=2,3,4,5,8$. Form the matrix on the elementary links by inserting the generators immediately before those links in the path product. For two distinct moving links of one path insert both generators in order to get the mixed product derivative. For links in different paths differentiate each product once. Apply the scalar second derivative of the squared dot product and leave every diagonal block zero. This construction does not use a cross-product acceleration formula.

Across 175 configurations it evaluates 51,506 mixed blocks. All 175 eigenvalue checks satisfy (1) in [the path proof](WILSON_STAPLE_PATHS.md), including 25 lower equality examples and 20 upper equality examples. On 525 further tangent samples compare the matrix quadratic form directly with (2) of that proof, check the acceleration splitting, the compensated determinant and the two-form remainder. The geometry checks use double precision with tolerances in the script. Seven polynomial identities use exact arithmetic.

Lean 4.28.0 checked 17 statements with dependencies contained in `[propext, Classical.choice, Quot.sound]`. They include the pair identities, square completion, the $\Phi_L$ polynomial certificate and scalar comparisons at the two edges. They do not formalize the differential geometry, the exterior algebra argument as a whole or the transfer gap.

## 2. Substitution in Route B

[Replay](scripts/wilson_staple_replay.py) · [Data](data/wilson_staple_replay.json) · [Route B MH2S](mass_gap_swarm_20261221/route_b_affinity/MECHANISM_HUNT2S_CUT397_HK0650_WILSON_AND_EXPFULLLG_CLOVER.md) · [Source of interval function](mass_gap_swarm_20261221/route_b_affinity/verify_mechanism_hunt2s.py)

The replay checks the source versions and substitutes $6m-2$ for $10(m-1)$ in the heat-kernel calculation in memory. Its other scalar formulas are unchanged. The two-sided bound justifies the estimate with the absolute coefficient used by the verifier. The disjoint three-link staples are those around a single eliminated link on the indicated even tori. Fixed substitutions of inverses and changes of link frames preserve the deleted blocks and the norm.

At both 200 and 256 bits the rounded lower bounds for the **remainder** gap in that calculation agree, with the following minima on the indicated interval lists. The JSON uses units $10^{-5}$ for the endpoints.

| Dimension | $m$ | Old and new curvature costs | Heat-kernel interval | Cells | Smallest lower bound |
|---|---:|---:|---:|---:|---:|
| 4 | 6 | $50\to34$ | $(0,0.65107]$ | 15 | 0.0001107 |
| 3 | 4 | $30\to22$ | $(0,0.80136]$ | 16 | 0.0001793 |

~~~sh
python3 -B scripts/wilson_staple_checks.py
python3 -B scripts/wilson_staple_replay.py
~~~

These interval consequences rely on the other estimates in that route, including the comparison of a remainder estimate with a full lattice gap on the specified tori. They are not a new audit of those estimates. Both endpoints are for the heat-kernel model at finite lattice coupling. In particular the last column has no interpretation as a lower bound for a continuum Wilson mass.
