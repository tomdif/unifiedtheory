# Curvature and link estimates on Wilson cubes beyond the square root of $b$

29 December 2026 · Proof for review · [Progress index](WILSON_MASS_GAP_PROGRESS.md) · [Gauge construction](WILSON_JOINED_COULOMB_CHART.md)

## 1. Proposed estimates

Use the four-dimensional isotropic $SU(2)$ Wilson law at half-trace coefficient $b=B^2$, either in a periodic Gibbs state on the whole lattice or with even periods at least $C_* L\log(2b)$, with the constant allowing fixed enlargements. Use the [rooted Coulomb section](WILSON_CHART_ASSEMBLY.md) on a cube of side $L$ vertices. In its frame write $a_e=B\log U^C_e$ for link logs and $F_i=B\operatorname{Im}U_i^C$ for faces, with the small-chart cutoff convention. Fix
$$
          s=\lfloor B^{99/100}\rfloor,\qquad
                   13s\le L\le C B^{51/50}=C b^{51/100}.
$$
For any $1\le r\le C L$, any test of a fixed cell type with deterministic entries of magnitude at most $C r^{-4}$ supported in a box of radius $C r$, and any fixed $1\le p<\infty$, we obtain
$$
       \boxed{\displaystyle
       \left\|\sum_i w_i F_i\right\|_p\le C_p/r^2,\qquad
       \left\|\sum_e w'_e a_e\right\|_p\le C_p/r.}
$$
Both estimates hold to the walls. The link conclusion gives a bound logarithmic in $B$ in fixed moments for individual entries of the two-form primitive $T^*a$. Another use of the gauge construction gives charts through any power below $b^{19/25}$. The two test estimates above are used through $b^{51/100}$.

## 2. Where the gains come from

* [Local adjoint](WILSON_INNER_FORCE_IN_LARGE_CHART.md). The velocity correcting the curvature at a face uses stencils of size $O(s)$ in the large frame. This keeps $g s$ small for $g=B^{-1}$ even when $gL$ grows.
* [Shared paths](WILSON_SHARED_PATH_LOADS.md) and [partner derivative](WILSON_LONG_PARTNER_DERIVATIVE.md). A derivative on the tested rotations produces two sums along paths. The reciprocal products are controlled by the sum of squares of individual rows. This permits a long common prefix.
* [Derivative at the same face](WILSON_SHORT_SUFFIX_EXPANSION.md). The leading generator annihilates its own color. The next term is a local linear expression up to a tail. Deterministic signed log tests of that expression supply a power gain which a pointwise bound would lose.
* [Curvature](WILSON_LARGE_FRAME_TRANSFER.md). Apply the two derivative estimates to remove paths in the transported concentration estimate and to change between sections.
* [Log velocity](WILSON_LONG_LOG_VELOCITY.md). The velocity can pass outside the wall of the measured section. Its leading contraction with a second log there is still scalar in color, with the derivative projected on the smaller cube.
* [Quadratic tests](WILSON_LONG_QUADRATIC_TESTS.md). Insert this velocity on the first log and sum with the signed second log before taking norms. The surviving derivative costs are reduced by local linear tests, the remaining errors by a split into short displacements and a term slowly varying from one link to the next.
* [Link tests](WILSON_SUPERLINEAR_LOG_ROWS.md). Apply the inverse curl to the face expansion and use the quadratic and cubic estimates on its large annuli.

## 3. Verification and scope

|Finite model or exponent test|Selected Lean calculations|
|---|---|
|[Weighted paths sharing a link](scripts/wilson_shared_path_checks.py)|[Reciprocal load bound](UnifiedTheory/Audit/WilsonSharedPathBounds.lean)|
|[Noncommuting mixed derivatives](scripts/wilson_suffix_expansion_checks.py)|[Order of factors](UnifiedTheory/Audit/WilsonSuffixExpansionBounds.lean)|
|[Rational powers](scripts/wilson_superlinear_power_checks.py)|[Margins](UnifiedTheory/Audit/WilsonSuperlinearPowerBounds.lean)|
|[Restriction and projection](scripts/wilson_long_log_checks.py)|[Reordering and estimates](UnifiedTheory/Audit/WilsonLongLogBounds.lean)|

Replay with `python3 -B scripts/check_wilson_invariant_return.py`. These tests do not certify the analytic arguments. For example, the restricted velocity test uses the open inverse curl on the enlarged grid and synthetic frame rotations. It checks the leading derivative computation even when restriction destroys zero divergence.

A moment upper bound for a smoothed curvature gives no lower bound on the bottom of the positive spectrum. Extending the [energy and spectral calculation](WILSON_SUBLINEAR_WINDOW.md) to these distances would require control of the nonterminal part of the curvature adjoint and of its conditional contractions at the new scale.

