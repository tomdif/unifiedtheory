# Guide to the starting-site rate at polynomial bare scales

28 December 2026 (New York) · Proof chain for review · [Main index](WILSON_MASS_GAP_PROGRESS.md) · [Physical criterion](WILSON_LOCAL_CUBE_CRITERION.md)

The starting-site convention in the local mass criterion releases some of the tangential boundary links of a slightly smaller touching-site cube. The following argument shows that this change gives the same optimal weak rate at the bare sizes under consideration.

1. [Layer geometry](WILSON_STARTING_LINK_SHELL.md) gives a fixed exterior plaquette pin to every extra link, and boundary frames chosen without looking at the released coordinates.
2. [The observation law](WILSON_STARTING_LINK_OBSERVATION.md) convolves only the inner relative coordinates. Its [joint curvature bound](WILSON_SHELL_SCHUR_BOUND.md) compares the full Hessian with the exact Schur complement of a pinned quadratic. The new mixed Hessian cost is small by the strip estimate.
3. [Variance and compactness](WILSON_STARTING_LINK_COMPACTNESS.md) use a second observation to approximate finite-energy readings by finitely many outer modes with variable exterior coefficients. [The inverse operator ordering](WILSON_STARTING_HEAT_LIMIT.md) then identifies the limiting conditional heat and all visible finite rates.
4. [The starting-site rate theorem](WILSON_STARTING_BLOCK_RATE.md) applies the localization and trace argument on the correct link and vertex sets. The optimal weak dissipation coefficient on the original collar equals the [deterministic Gaussian rate](WILSON_GAUSSIAN_OVERLAP_RATE.md).

Use the original four-dimensional $SU(2)$ Wilson law at $b=B^2$, with $B\le w-1$, $m=(n-1)L+w\le B^{1+1/2000}$, $w/L\to c\in(1,2]$, $n\ge2$ fixed and periods greater than $400m$. At these bare lengths the rate is strictly smaller than the particular sufficient constants of the [physical comparison](WILSON_BOX_MULTIPLIERS.md) in each of its ten rows by [the all-width bound](WILSON_ALL_OVERLAP_BOUNDS.md). Fixed nonzero physical separations on a trajectory of exponential refinement still require a different estimate.

## Checks

The [finite replay](scripts/wilson_starting_link_tests.py) and [counts](data/wilson_starting_link_tests.json) enumerate the incident faces and pins on five example cube sizes with integer coordinates. They also test the Schur comparison, stationary quadratic shift and resolvent bounds on finite real matrices using floating point. The [Lean algebra](UnifiedTheory/Audit/WilsonStartingLinkChecks.lean) and [axiom replay](scripts/CheckWilsonStartingLinkChecks.lean) cover the stated inequalities and exponents. The analytical arguments are for review.

