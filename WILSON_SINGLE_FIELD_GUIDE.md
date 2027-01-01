# One unpinned patch and four complete cuts

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Exact local hypothesis](WILSON_SINGLE_FIELD_PATCH.md) · [Earlier test with slab prefixes](WILSON_SLAB_PATCH_GUIDE.md)

## Result for review

Under the stated single-family analytic, common-coefficient and reconstruction inputs, it would suffice to establish **one quantitative variance inequality for the marginal of an unpinned intermediate field** on one patch of one sufficiently large physical cube. For example the patch of side $37L$ uses $34^4$ overlapping updates with coefficient $1/10$. The fixed allowable error and the required uniformity in the fine meshes of the same reference family are given in [the local statement](WILSON_SINGLE_FIELD_PATCH.md#1-local-test). The input still concerns physical distances and is open. No result at one fixed bare coupling establishes it.

Here is the specific role of time refinement and the small regions.

1. [The patch argument](WILSON_SINGLE_FIELD_PATCH.md#2-proof-of-the-reduction) would give a weak variance estimate on the full fine torus with a coefficient independent of side and an absolute error exponentially small in the physical side. The first part of [the four-cut proof](WILSON_FOUR_CUT_COERCIVITY.md) then gives exponentially small bounded covariances at quarter-period gaps.
2. [Thermal concentration and subdivision](WILSON_SMALL_ARC_INFORMATION.md) give a different estimate, on the conditional mutual information of a pair of cuts when their two nearby companions are held fixed. The physical separation within each companion pair can be very small, fixed after the covariance constant. Small scalar covariances on a single discrete ring would not by themselves suffice, as shown by [a finite counterexample](WILSON_RANK_STEP_GUIDE.md).
3. [A redrawing order comparison](WILSON_CUT_UPDATE_SWAPS.md) uses those four mixed conditional informations. After reordering, the initial value on the right and the terminal value on the left have precisely the simultaneous law.
4. [A weak variance bound controls loss of information](WILSON_INFORMATION_BY_VARIANCE.md) using square roots of conditional densities. The additive error in the inequality is paid once. A [first prescribed refresh](WILSON_FIRST_CUT_REFRESH.md) and posterior comparison give a polynomial starting information budget even at unbounded refinement. Combined, these results allow time for the four-coordinate chain to mix while its order can still be changed at small TV cost.
5. [The conclusion](WILSON_FOUR_CUT_COERCIVITY.md#3-moving-to-the-smaller-updates-with-a-weaker-accuracy) is small total variation between the opposite-cut law and its product of marginals. The transfer trace bound then gives the [conditional physical conclusion](WILSON_ONE_CUBE_SEED.md) with $m_{\rm selected}\ge1/(60P)$.

## Verification

The [finite replay](scripts/wilson_single_field_checks.py) uses 22 small rings with strictly positive symmetric transfers. It checks 612 pointwise conditional likelihood identities, 88 averaged swap bounds and the reordering identity for 1,218 words with rational arithmetic. It also compares the entropy difference and conditional information and tests the one-step square-root dissipation bound in 66 steps with 220-bit Arb. [Results](data/wilson_single_field_checks.json).

The [16 Lean statements](UnifiedTheory/Audit/WilsonSingleFieldFinite.lean) include the cross ratio, an equality for the loss of one resampled row, a finite information chain bound obtained by summing all times, and the square-root to TV inequality. [Axiom checks](scripts/CheckWilsonSingleFieldFinite.lean). These are finite parts of the proof. They do not certify the analytic hypotheses or the open physical variance estimate.

~~~sh
python3 -B scripts/wilson_single_field_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonSingleFieldFinite.olean UnifiedTheory/Audit/WilsonSingleFieldFinite.lean
lake env lean scripts/CheckWilsonSingleFieldFinite.lean
~~~
