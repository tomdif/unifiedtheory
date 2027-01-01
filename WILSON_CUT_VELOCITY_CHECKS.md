# Checks of the moving cut and the two inactive ends

27 December 2026 (New York) · [Cut motion](WILSON_CUT_VELOCITY.md) · [Translation](WILSON_CLOCK_TRANSPORT.md) · [Physical implication](WILSON_CONSECUTIVE_CUTS.md) · [Script](scripts/wilson_cut_velocity_checks.py) · [Counts](data/wilson_cut_velocity_checks.json)

The motion calculation uses three positive definite transfer matrices, including two with unequal row sums. The symmetric two-state example has eigenvalue ratio $50000/50001$. Each test reads four variables, the two outer cuts, an intermediate cut on the complementary arc and the moving cut. Both orientations of the reveal are tested. The arc lengths in the replay are chosen for testing the exact identities. We do not evaluate asymptotic constants at these short lengths.

| Calculation | Cases |
|---|---:|
| Convexity of arc means | 108 |
| Nonzero signed one-tick changes | 12 |
| Reversed steps including longer-ring relative entropy | 108 |
| Paired insertions recovering the original difference | 54 |
| Sums of squared martingale increments | 36 |
| Interior gradient steps | 270 |
| Endpoint steps with no updates there | 108 |
| Common subtractions canceling in two laws | 378 |
| Comparisons at a stopped time | 54 |

The script checks the two orientations against each other, with the two independently chosen reveal depths exchanged. It computes the conditional mean correction and the martingale increment separately and checks exact orthogonality. The entropy calculation uses the **unnormalized** positive matrix and trace at each length. The longer-ring term then includes the scalar Perron growth as required by the cancellation. The stopped paths use a complementary arc of five steps and binary eigenvalue ratios up to $9999/10000$. Matrix entries, expectations and the inverse on the path use exact rational arithmetic. Square roots and logarithms use Arb at 256 bits. In the common subtraction check a distance may decrease to zero, which still preserves the marginal on the remaining sites.

The [Lean file](UnifiedTheory/Audit/WilsonCutVelocityChecks.lean) contains 18 scalar and finite sum deductions including the antisymmetric comparison, inactive endpoint accumulation and spectral band inequality. [Query list](scripts/CheckWilsonCutVelocityChecks.lean). Neither the script nor these formal deductions check the continuum assumptions or supply the open four-cut estimate.

~~~sh
python3 -B scripts/wilson_cut_velocity_checks.py
~~~
