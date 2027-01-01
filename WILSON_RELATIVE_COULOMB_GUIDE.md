# Guide to the growing relative Coulomb section

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Conditional variance](WILSON_CONDITIONAL_WILSON_VARIANCE.md)

## 1. Geometry and measure

On the four-dimensional $SU(2)$ Wilson torus set $B=\sqrt b$, $B\le m\le B^{1+1/2000}$, all periods greater than $400m$. Free the links with an endpoint in the interior $m^4$ cube. Fix the tangential boundary and every other exterior link. Use scaled logs $\exp(X/\sqrt b)$ and a linear divergence constraint at the interior vertices only.

1. [Relative linear operators](WILSON_RELATIVE_COULOMB_OPERATORS.md) treat the different normal and transverse boundary conditions, with a segment norm defined using logarithmic sums on straight intervals.
2. [Matching exterior frames](WILSON_COMPATIBLE_WILSON_FRAMES.md) uses [the Wilson path estimate](WILSON_UNIFORM_PATH_GAUGE.md) and a fixed point to place the actual configuration in this section except for probability $O(B^{-\infty})$ over all links. The selected boundary frames depend only on the exterior.
3. [Injectivity on a convex region](WILSON_RELATIVE_COULOMB_SLICE.md) follows by writing the potential as a small smoothed part plus an adjoint curl and using both derivatives on the gauge test. [The volume formula](WILSON_RELATIVE_GAUGE_JACOBIAN.md) keeps the chart and gauge determinants.
4. [An auxiliary observation](WILSON_MASSIVE_CONDITIONAL_CENTER.md) regularizes the section by Gaussian convolution. The fixed boundary supplies both parallel and normal sources. [The convex domain](WILSON_SMOOTHED_WILSON_DOMAIN.md) contains the observation except for another error of order $O(B^{-\infty})$ and gives the precise conditional variance decomposition.

The exception notation means that for every fixed power the probability is bounded by a constant times that inverse power. The bounds are uniform in the permitted volumes. They provide an estimate using the actual exteriors, and no claim about every fixed boundary.

## 2. Checks

[Finite relative calculations](scripts/wilson_relative_coulomb_tests.py) and [output](data/wilson_relative_coulomb_tests.json) compare the boundary source with the curl incidence matrix, including both endpoint contributions, and compare the logarithmic gauge differential and determinant to the full free-link Jacobian. They also test the relative Hodge identity and lowest flat eigenvalues. [The Lean module](UnifiedTheory/Audit/WilsonCompatibleFrameChecks.lean) and [queries](scripts/CheckWilsonCompatibleFrameChecks.lean) cover 14 algebraic steps. All analytic bounds are arguments in the notes for mathematical review.

