# Checking time windows, interpolation weights and the midpoint argument

27 December 2026 (New York) · [Code](scripts/wilson_thermal_shape_tests.py) · [Record](data/wilson_thermal_shape_tests.json) · [Algebra in Lean](UnifiedTheory/Audit/WilsonSixShapesChecks.lean)

Use the project root to run

```sh
python3 -B scripts/wilson_thermal_shape_tests.py
```

The replay checks the stored record. The time and interpolation arithmetic uses rational numbers. The other tests use FLINT Arb at both 160 and 256 bits. Fields ending in `_e9` truncate a ratio multiplied by $10^9$.

## Spatial interpolation

For every ordered triple in $\{1/5,1,5\}^3$, divide by its minimum to find the appropriate spatial row at the neighboring scale. All 27 triples fit the [six rows](WILSON_SIX_SHAPES.md#1-statement), including the enlargement of times for the [variance test](WILSON_CLOCK_VARIANCE.md). The three rows with 25 are used when a short and a long side occur simultaneously. Without them the given argument would lack control of some mixed terms.

The script checks all 16 separately affine monomials at all 16 corners of the smaller grid. It verifies the interpolation norm and the factor of $5^r$ in degree $r$. It independently evaluates (5) of the rectangular argument on all five elementary symmetric polynomials, with excesses of $1/40$ and $1/10$ on the left in degrees one and two respectively.

## The two conditional predictions

For 48 strictly positive symmetric integer transfers with constant row sum, in dimensions 2, 3 and 4, the script uses periods 16 and 32. It evaluates the [cosine inequality](WILSON_CUT_COSINES.md) and conditional predictions in [the posterior comparison](WILSON_POSTERIOR_AFFINITY.md). In particular it computes $J$ directly from the conditional laws on the four cuts and checks the signed combination of four lag expectations against it. All residual intervals contain zero and have absolute upper bound below $2^{-110}$. The pair supremum is obtained by exhaustive enumeration of symmetric signs.

The largest observed ratio of $1-e^{-Y(s)/2}$ to $J+\pi D$ was below 0.159. The largest expected squared distance of the two root densities divided by $J$ was below 0.593. These are checks on finite examples. No sampling estimate on the nonlinear Wilson measure is used.

The Lean module checks 23 algebraic deductions including the time margins, pressure rows, one extrapolation inequality, posterior covariance and affine cancellation. It does not formalize the pressure extraction, conditional measures or the analytic proof of the mass criterion.
