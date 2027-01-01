# From separated records to the zero-momentum tests

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Precise hypotheses and conclusion](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md)

The [single-closing argument](WILSON_SINGLE_CLOSING_GUIDE.md) asked for a quantitative lower bound on a reflected partition. Here is a way to supply it from ordinary rectangular trace bounds and the specified single-cube estimates. It does not establish those estimates on a common physical sequence or prove the remaining infrared tests.

| Step | Input | Output |
|---|---|---|
| [Intervals](WILSON_SEPARATED_RING_INFORMATION.md) | Positive Wilson transfer | Joint law bounded by a product measure times ordinary thermal traces |
| [Match most of two bands](WILSON_BULK_REFLECTION_COUPLING.md) | Ordinary traces and Wilson factorization at fixed walls | A pair agreeing away from the walls, with a reflection at only one end |
| [Compare with independent cubes](WILSON_INDEPENDENT_CUBE_COMPARISON.md) | Three simultaneous shortenings | Two likelihood cutoffs at small discarded mass |
| [Keep the collar](WILSON_COLLAR_DECORATION.md) | Local plaquette law | Return to the rectangle without changing its exterior |
| [Repair a color](WILSON_SIMULTANEOUS_CUBE_REPAIR.md) | The stated multiscale estimates on a periodic cube, including the actual sampled-law hypotheses | Exact new agreements under marginal domination |
| [Complete both cuts](WILSON_REFLECTION_STRIP_REPAIR.md) | At most 128 colors in all | Reflected partition divided by ordinary partition at least $\exp[-o(QB)]$ |
| [Change tick counts and return](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md) | The short trace bound and both zero-momentum gap tests | Conditional uniform neutral gap on large even cubes |

All costs are estimates on the original fine probability measures. There is no limit taken inside an event of agreement on infinitely many links. The exponent of the large polynomial in the choice of $B$ allows the losses to be compared without optimizing any constants. This suffices for a theorem at sufficiently large parameters and gives no practical simulation size.

The outstanding spectral estimates are a strong lower bound in the fully invariant sector on a grid and one extra long shape, and an inverse-power lower bound in the whole zero-momentum neutral sector at one aspect. A fixed-spacing mass measurement, a finite set of low trial energies, and tests on a truncated character basis do not give these lower bounds on the full limiting spaces.

## Checks

* [Separated rings](scripts/wilson_separated_ring_checks.py) with [record](data/wilson_separated_ring_checks.json) tests 120 finite positive transfers, including 31,060 pointwise product estimates and 120 simultaneous shortening inequalities by integer arithmetic. The mutual informations are checked numerically.
* [The collar experiment](scripts/wilson_collar_decoration_checks.py) with [record](data/wilson_collar_decoration_checks.json) checks exact finite Gibbs examples, including 11,326 passive lifts and 2,605 return bounds. It includes instances where using the upper cutoff alone fails and examples where integrating out the extra variable loses domination.
* [Calendar](scripts/wilson_reflection_calendar_checks.py) with [record](data/wilson_reflection_calendar_checks.json) checks 24 periodic configurations, 62,064 points near the strips, 159,120 bulk points and 101 rational exponent choices.

The [ring](UnifiedTheory/Audit/WilsonSeparatedRingInformation.lean), [collar](UnifiedTheory/Audit/WilsonCollarDecoration.lean) and [scale](UnifiedTheory/Audit/WilsonPolynomialReflection.lean) Lean files check 29 scalar or finite-sum statements. They leave the field-theoretic steps, the multiscale estimates and the limiting arguments to the written proofs and their hypotheses. Run the Python scripts without options for comparison with the records.

