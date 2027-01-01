# Information on a wall at a shorter lag

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Local criterion](WILSON_LOCAL_WALL_CRITERION.md) · [Alternative with cubic inputs](WILSON_POLYNOMIAL_REFLECTION_GUIDE.md)

The [stationary calculation](WILSON_FINITE_WALL_INFORMATION.md) bounds a later reflected trace from below by $e^{-2D_l}$ using the information between the nonwall parts of two cuts given the two wall histories only between them. The [chain identity](WILSON_LOCAL_WALL_INFORMATION.md) bounds any increase of information by a sum over patches. Each term is a conditional mutual information between a patch and a surrounding shell, given specific interior data. In [the Wilson geometry](WILSON_FIXED_WALL_PATCHES.md) these records have bounded physical diameter even on a long rectangle.

A polynomial upper bound in the threshold parameter on the average of those conditional informations would suffice in the [zero-momentum argument](WILSON_LOCAL_WALL_CRITERION.md). That estimate is open. A counterexample at the end of the chain identity explains why an unconditional bound on the same patch and shell is insufficient. The subsequent [strip repair](WILSON_REFLECTION_STRIP_REPAIR.md) uses a different arrangement with gaps left at the walls and a separate hypothesis on ordinary cubes.

The [finite tests](scripts/wilson_local_wall_checks.py) compare with [the saved record](data/wilson_local_wall_checks.json). They include 360 entropy increments, 120 padding comparisons, five examples of the conditioning obstruction, 5,472 geometric separations and 60 exponent comparisons. Entropies are checked numerically on finite laws. [Lean arithmetic](UnifiedTheory/Audit/WilsonLocalWallInformation.lean) checks selected identities and implications. These checks make no estimate on the actual Wilson conditional information.

