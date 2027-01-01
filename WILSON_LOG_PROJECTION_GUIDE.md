# Guide to the conditional free-field comparison

28 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Conditional variance input](WILSON_CONDITIONAL_VARIANCE_GUIDE.md)

## 1. Results

Write $B=\sqrt b$ for the ordinary four-dimensional $SU(2)$ Wilson law, $B\le m\le B^{1+1/2000}$ with all periods greater than $400m$. Use scaled logs $X$ on the [relative Coulomb section](WILSON_RELATIVE_COULOMB_GUIDE.md) in the $m^4$ interior, with the true exterior held fixed. For a set of exteriors of probability $1-O(B^{-\infty})$ the following estimates hold.

* [The conditional projection law](WILSON_LOG_PROJECTION_LAW.md) gives covariance within $O(B^{-1/1000})$ of identity in operator norm for $\Delta^{1/2}(X-\mathbb E_F X)$. The total variation error on any $k$ orthonormal rows against a standard normal is $O(\sqrt k B^{-1/1000})$.
* [Relative modes](WILSON_CONDITIONAL_MAXWELL_MODES.md) give the explicit normalizations and [the curvature estimate](WILSON_RELATIVE_CURVATURE_FLUCTUATIONS.md) controls the centered plaquettes in these frames.
* [The joint limit](WILSON_CONDITIONAL_MAXWELL_LIMIT.md) is a transverse free field in three colors with its exterior derivative on a unit four-cube in the stated series norms. It concerns the interior fluctuations around **conditional** means.

The comparison uses a [reverse quadratic estimate](WILSON_REVERSE_QUADRATIC_SCORE.md) to obtain [two-sided curvature with frequency dependence](WILSON_TWO_SIDED_SMOOTHED_HESSIAN.md). This gives a [small derivative of the nonlinear part of the posterior mean](WILSON_POSTERIOR_MEAN_RESPONSE.md). [Gaussian replacement on a chosen subspace](WILSON_PROJECTED_NORMAL_REPLACEMENT.md) applies twice before removing the auxiliary observation.

The normalization of the cube to unit side keeps distances of order $m$ lattice steps. The result leaves open both the dependence on distant exteriors and the behavior at fixed physical lengths with exponentially small mesh.

## 2. Checks

[Response checks](scripts/wilson_log_projection_tests.py) and [record](data/wilson_log_projection_tests.json) compare the centered quadratic identities by finite quadrature and test the factored derivative and joint orthogonal splitting in Gaussian examples. [Relative mode checks](scripts/wilson_relative_mode_tests.py) and [record](data/wilson_relative_mode_tests.json) test the complete bases, curls and divergence-free directions, including modes with zero frequency in one direction. [The Lean file](UnifiedTheory/Audit/WilsonProjectionResponseChecks.lean) and [queries](scripts/CheckWilsonProjectionResponseChecks.lean) cover 13 algebraic deductions. The probability and limit arguments in the notes are for review, beyond the scope of those checks.

