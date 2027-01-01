# The negative index in gauge-orthogonal directions

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Spin coefficients](WILSON_SPIN_CALCULATION_GUIDE.md)

## 1. Main conclusion

Consider the actual four-dimensional Wilson measure with $b\to\infty$ and all four periods large compared with $\sqrt b$. Take the intrinsic Hessian of the action in the product of the unit $SU(2)$ spheres and restrict it to directions perpendicular to the gauge orbit. The [index calculation](WILSON_HORIZONTAL_INDEX.md) gives the limiting count below each fixed level, including zero. With $M$ sites the negative index divided by $M/b^2$ tends in mean absolute error to $9(36G_4-3/2)^2/(32\pi^2)$. There is also a spatial version on one slice. This establishes an obstruction to positivity of the sampled Hessian on this subspace. It does not preclude an integrated inequality using derivatives in configuration space.

1. [Finite penalty form](WILSON_CORRECTOR_FORM_LIMIT.md) proves compactness and recovery at fixed divergence penalty and constructs approximately horizontal tests.
2. [Divergence correction](WILSON_DIVERGENCE_CORRECTOR.md) uses an ordinary bounded right inverse and the fact that applying its random error twice gives an operator tending to zero in norm.
3. [Exact recovery](WILSON_HORIZONTAL_RECOVERY.md) imposes the remaining three equations by restricting the trial span. [The box theorem](WILSON_HORIZONTAL_SPECTRUM.md) includes an explicit test with at least 15 directions in four dimensions on a cube of side asymptotic to $32\sqrt b$. The corresponding spatial dimension bound is six.
4. [The count on tori](WILSON_HORIZONTAL_INDEX.md) uses separated internal trials for the lower bound, localization at fixed finite penalty for the upper bound, and a final penalty limit. No independence of the boxes or exchange of a hard constraint with the small mesh limit is assumed.

## 2. Checks

* [Correction script](scripts/wilson_divergence_corrector_tests.py) and [output](data/wilson_divergence_corrector_tests.json) include exact-constraint tests up to numerical precision on 108 directions and 400 completed square checks.
* [Spectral script](scripts/wilson_horizontal_spectrum_tests.py) and [output](data/wilson_horizontal_spectrum_tests.json) assemble the tangent matrix separately from the product differentiator. They test 5,520 finite min-max comparisons and the localization identity.
* [Lean component proofs](UnifiedTheory/Audit/WilsonHorizontalChecks.lean) and [queries](scripts/CheckWilsonHorizontalChecks.lean) check 15 algebraic deductions. The rest of the arguments, including the limiting spectral assertions, are in the notes.

These calculations concern the energy curvature at a field. The physical Hamiltonian acts on gauge-invariant states. Its mass gap is still open.
