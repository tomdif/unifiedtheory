# Checks of the two first-step probes

27 December 2026 · [Uniform flux](WILSON_FIRST_STEP_FLUX.md) · [Alternating field](WILSON_ALTERNATING_CURVATURE.md) · [Lean source](UnifiedTheory/Audit/WilsonFirstStepBounds.lean) · [Axiom replay](scripts/CheckWilsonFirstStepBounds.lean)

The two probes compare the fresh action $L_0$ with the leading stationary action $A_1$ in the **same** one-step transition. The decrement intervals are $(0.829013,0.829035)$ and $(0.780747,0.780752)$. The estimates are on the cover. The first comparison tests [the proposed per-step interval](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4T_MULTISTEP_AXIAL49_INDUCTION_GV_CRUSH_AND_BALABAN_GLUING.md). Together they show that retaining the full one-loop term in the [regular recursion](WILSON_ISOTROPIC_COEFFICIENTS.md) matters even when the marginal shift has already been calibrated.

[The finite formal file](UnifiedTheory/Audit/WilsonFirstStepBounds.lean) verifies the following parts.

* A bilinear form with zero row and column sums converts the squared-difference moment into the product moment. Polarization and equal shifts of a phase give the stated moment identities.
* The left residual identity works without a commutative multiplication law. Cyclicity gives the trace formula for the product of opposite power series at second order.
* The stationary linear force gives the alternating classical stiffness. The conversion at the second precision includes the rational constant term from the reciprocal.
* Given the integer totals in the [uniform](data/wilson_first_step_quadrature.json) and [alternating](data/wilson_alternating_quadrature.json) records, the two grid intervals follow. Given the strip modulus bounds, the scalar trapezoid errors pass. The two enclosures imply a lower bound on the error of any scalar shift.

There are thirteen theorems. The [axiom queries](scripts/CheckWilsonFirstStepBounds.lean) use only the usual subset of propositional extensionality, classical choice and quotient soundness. The construction of the coefficient tables, matrix estimates, analytic continuation and Wilson interpretation are in the [first](WILSON_FIRST_STEP_QUADRATURE.md) and [second](WILSON_ALTERNATING_QUADRATURE.md) proofs, outside this formalization.

**Correction during verification.** In an initial calculation at the second precision, I used $641600(r_*-1)/641601$ for $1/r_*-1$ and missed $-1/641601$. The missing term affected the alternating probe only. The final implementation checks both coefficients in the basis $1,r_*$ entry by entry, for $r_*=\sqrt{641601/641600}$. I reran the second quadrature. The corrected sum in that case is $4125614580491121$ before division by $22^4 2^{26}$ and the radial and stiffness factors. Both reported intervals hold after correction.

The next unresolved analytic step on this route is a uniform estimate on the **exact** interacting recursion with these finite-order functions, including the law outside the regular branch. A nonzero high-momentum correction is not a long-distance mass measurement.
