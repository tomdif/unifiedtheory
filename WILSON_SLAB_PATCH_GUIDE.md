# Status of the single-resolution patch route

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Criterion and assumptions](WILSON_SLAB_PATCH_CRITERION.md) · [Finite data](WILSON_SLAB_PATCH_DISCRETIZATION.md)

## What the argument would require

There is a conditional route through **a single sufficiently large physical four-cube**, with its actual reference bare coefficient, a fixed intermediate resolution and a collection of translates of a bounded patch. For example one may try the $66^4$ updates of the [local test (1)](WILSON_SLAB_PATCH_CRITERION.md#1-the-remaining-test) with coefficient $1/40$. The variables held fixed inside the patch are prescribed by revealing one slab in a chosen order. The test averages over their actual values. The allowed error is strictly positive and very small. Bounds uniform over fine refinements and the requisite reference volumes are essential.

Here is the chain of implications for review.

1. [Whole-torus variance](WILSON_TORUS_RESAMPLING.md) extends the regional argument by coupling along periodic interfaces. The logarithm of the cost can be taken of order $(P^3+t)^{1+\epsilon}$ for absolute tolerance $e^{-t}$.
2. [The comparison with earlier links held fixed](WILSON_TORUS_SLAB_PINS.md) uses only the last independent noise likelihood for the change of law. It removes a potential residual at arbitrarily small update rates.
3. [The extra layer of boxes](WILSON_TORUS_PATCH_TRANSPORT.md) allows both directions of the posterior comparison at one resolution, and [the periodic Fourier estimate](WILSON_TORUS_BOX_DISSIPATION.md) turns the resulting variance estimate into dissipation.
4. [Heat evolution](WILSON_SLAB_PATCH_CRITERION.md#2-removing-the-nearly-stationary-part-of-the-heat-evolution) separates a single new link density from its remote conditional predictor. Summing these comparisons controls mutual information on two slabs and gives the opposite-cut bound for the original Wilson transfer. Under the [single-cube physical assumptions](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion) the selected mass would be at least $1/(60P)$.
5. [Rounding](WILSON_SLAB_PATCH_DISCRETIZATION.md) allows a finite input vector of probabilities at this fixed period under the stated uniform approximation conditions. This is an existence statement about the number of measurements. The size of the corresponding calculation may be prohibitive.

The [earlier patch criterion](WILSON_PADDED_CUBE_CRITERION.md) uses unbounded resolutions and the unpinned link marginal. It allows a vanishing error with no prescribed rate. The new criterion uses the lower history and the pin sublists, a strictly specified tolerance and the same-coefficient auxiliary family. The needed estimate of the true patch law is open in both arguments. The additional analytic and reconstruction inputs have the scope specified in the linked proofs.

## Checks

The [standalone program](scripts/wilson_slab_patch_checks.py) rechecks 504 rational Fourier identities or inequalities in four rows of the [earlier record](data/wilson_cube_threshold_checks.json), the four new threshold and rate bounds, and periodic seam and interface geometry. Binary models test the pinned projection decomposition, changes of measure and identities for the one-link predictor. [Exact counts](data/wilson_slab_patch_checks.json).

The [Lean file](UnifiedTheory/Audit/WilsonSlabPatchFinite.lean) gives 17 finite algebra and inner-product statements, including the variance on one cell, comparison of prediction costs, the factor four in TV, the independent extension inequality, a cut correction estimate and the weighted residual square. [Axiom check](scripts/CheckWilsonSlabPatchFinite.lean). These checks do not certify the underlying Wilson-law input, the analytic comparisons or the mass gap.

~~~sh
python3 -B scripts/wilson_slab_patch_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonSlabPatchFinite.olean UnifiedTheory/Audit/WilsonSlabPatchFinite.lean
lake env lean scripts/CheckWilsonSlabPatchFinite.lean
~~~
