# Guide to the Maxwell action of bare Wilson updates

28 December 2026 (New York) · Proof chain for review · [Previous bounds](WILSON_BARE_OVERLAP_GUIDE.md) · [Main index](WILSON_MASS_GAP_PROGRESS.md)

Use the four-dimensional $SU(2)$ Wilson law on large periodic lattices, restricting to boxes from $B$ through $B^{1+1/2000}$ lattice spacings, $B=\sqrt b$. This calculation identifies the conditional resampling of subcubes on the Gaussian readings of the outer cube.

1. [Nested relative modes](WILSON_NESTED_RELATIVE_MODES.md) align frames by a path outside the smaller cube. This gives the conditional residuals of outer linear modes as an expansion in the inner modes, without a formula for the exterior-dependent means.
2. For a lowest mode the [cost series](WILSON_BARE_BLOCK_RESOLVENT.md) involves a three-dimensional Dirichlet inverse Laplacian. The [first two eigenvalues](WILSON_ALL_OVERLAP_BOUNDS.md) exclude meeting the specific sufficient thresholds on the ten tabulated bare windows at every allowed overlap width. At the usual ratio $3/2$ the upper bound for $n=32$ improves to $0.006334$.
3. [Orthogonal projection onto curls](WILSON_MAXWELL_BLOCK_PROJECTION.md) identifies the limiting operators in one outer Gaussian space. [Repeated updates](WILSON_BLOCK_HEAT_CHAOS.md) converge for arbitrary fixed finite words on readings represented by that space, also for the resampling semigroup at fixed times.

These conclusions concern conditional fluctuations on the specified bare boxes. Each block projection is an expectation in the true law, with its exterior held fixed. A local test on fixed **physical** boxes along an exponentially refining trajectory is still open. Repeated-update convergence on the selected readings by itself does not control all varying bounded inputs.

## Checks

The [rational replay](scripts/wilson_sine_block_checks.py) with [record](data/wilson_sine_block_checks.json) compares all ten thresholds, encloses the series with cutoff 40, and separately tests the coefficients against numerical quadrature. Positive sums use outward integer rounding. The trigonometric arguments are smaller than one in these evaluations. The rational alternating series bounds use the [earlier Machin calculation](scripts/wilson_conditional_rate_tests.py) for $\pi$.

The [Lean replay](scripts/CheckWilsonNestedModeChecks.lean) covers [finite algebraic steps](UnifiedTheory/Audit/WilsonNestedModeChecks.lean). The conditional distributions, spectral identification and limiting arguments are analytical proofs for review.

