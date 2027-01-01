# Checks for the anchored reversal and single-shape implication

27 December 2026 (New York) · [Exact and interval checks](scripts/wilson_single_shape_tests.py) · [Record](data/wilson_single_shape_tests.json) · [Lean](UnifiedTheory/Audit/WilsonSingleShapeTests.lean) · [Axiom check](scripts/CheckWilsonSingleShapeTests.lean)

## Coverage

* [One-anchor comparison](WILSON_ANCHORED_REVERSAL.md). For 12 positive circulant rings with 64 to 256 time steps, the check sums the coefficients of the integer logarithms over the full ranges of 360 entropy costs. It compares these with the two remaining endpoints and the normalizer at four extra ticks. On 90 test and anchor combinations it verifies the two shortened-ring identities, both tilt bounds, the centered martingale discrepancies, the orthogonal decomposition, and the sum of martingale costs. These checks use exact integer powers and rational arithmetic.
* [Short-side theorem](WILSON_CURVATURE_BARRIER.md). The old rectangle at index $j-4$ has coefficient $0.0524288$ in the recursion. The arithmetic verifies the scalar induction and the direct purity test. The negative-log threshold $-\log(.9369)$ exceeds $.064$ by more than $.0011787$.
* [Finite clocks](WILSON_FINITE_CLOCKS.md). Three **hypothetical** initial bounds illustrate the size of the stopping rule. For instance $A=100$ and $j_0=20$ give first allowed $J=194212976$. This is a doubling index. It does not give a practical lattice size. The checker tests the exact integer inequality after raising to the sixteenth power and verifies failure at the preceding index. These starting bounds are examples and are not derived for a Wilson extraction.
* [Two parity lists](WILSON_PARITY_SLABS.md). On 55 positive three-by-three joint tables, the script enumerates all 3,520 event pairs and 40,095 pairs of ternary-valued functions. It uses the measured event deficit if positive and checks both the covariance and conditional variance inequalities. Of those tables, 49 meet the event hypothesis without error. The two numerical bounds on the final covariance, including their allowances, are below $4.04\cdot10^{-21}$ and $1.81\cdot10^{-21}$ respectively.

The Arb comparisons at 160 and 256 bits agree on the recorded floors. A suffix `_e9` or `_e29` means the displayed quantity is multiplied by $10^9$ or $10^{29}$ before truncation toward zero.

## Replay

From the project root run

```sh
python3 -B scripts/wilson_longer_ring.py
python3 -B scripts/wilson_single_shape_tests.py
```

Lean 4.28.0 checked 28 theorems with no warnings. The axiom reports use only the usual subset of propositional extensionality, classical choice and the quotient axiom. The Lean file proves finite algebra, including a telescoping identity and an iteration with an additive error. It does not formalize the Wilson law, the limiting thermodynamic comparisons, the analytic entropy and interpolation arguments or the physical field construction. The main disagreement or covariance bound on the actual laws remains open.
