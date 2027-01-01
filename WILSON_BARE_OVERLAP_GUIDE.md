# Guide to the bare overlapping updates

28 December 2026 (New York) · Proof chain for review · [Main index](WILSON_MASS_GAP_PROGRESS.md)

The question is whether the fixed-window estimate of [the physical cube criterion](WILSON_LOCAL_CUBE_CRITERION.md) can already hold with its sufficient constants at the much shorter lengths covered by [the conditional variance theorem](WILSON_CONDITIONAL_WILSON_VARIANCE.md). Take homogeneous four-dimensional $SU(2)$ Wilson laws, $B=\sqrt b$, $n^4$ updates of width $w$ spaced by $L$, $B\le w-1$, $m=(n-1)L+w\le B^{1+1/2000}$ and periods greater than $400m$. Here all lengths count fine spacings.

1. [A splitting identity](WILSON_RELATIVE_BLOCK_IDENTITY.md) expresses a configuration heat generator as a sum of block residuals. A gauge divergence square recovers the relative scalar link Laplacian at identity.
2. [A variance comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md) uses a partition with an additional coordinate and integrates conditional heat to obtain $V_F(g)\le(1+(2/3+o(1))m^2/d_*^2)\sum_i V_{F_i}(g)+O(B^{-\infty})$ for $|g|\le1$. Here $F_i$ are links touching a box and $d_*=\min(w-L+1,L)$. For starting-site updates the conclusion used is the corresponding estimate on the inner cube.
3. [A slow reading](WILSON_BARE_OVERLAP_TEST.md) from the lowest relative mode retains its conditional fluctuations on that inner cube. Its cost under all the updates has an explicit upper bound.
4. [The dissipation obstruction](WILSON_BARE_PROJECTION_OBSTRUCTION.md) uses both results. A weak lower bound on dissipation may miss nearly stationary components. The inner variance estimate controls their overlap with the test, allowing a genuine upper bound on the proposed rate.

For $n=32$, $w/L\to1.5$, the necessary upper bound is less than $0.010618$, whereas the specific [Fourier correction](WILSON_BOX_MULTIPLIERS.md) requires a rate greater than $0.062415$. For touching-site updates the comparison also supplies a positive limiting lower coefficient $1/(1+(2/3)\cdot65^2)$. The estimates allow a large interval between the lower and upper bounds. The physical scale question and the mass gap remain open.

## Checks

The [replay](scripts/wilson_conditional_rate_tests.py) reconstructs the ten rational thresholds from the recorded coefficients, brackets the sine integral by rational series and checks the flat relative link matrix on cubes of sides 1 through 5 using integer arithmetic. Its partition tests are floating point diagnostics. See [counts](data/wilson_conditional_rate_tests.json).

The [Lean file](UnifiedTheory/Audit/WilsonOverlapRateChecks.lean) with [axiom replay](scripts/CheckWilsonOverlapRateChecks.lean) treats the finite identities and inequalities indicated by the theorem statements. The estimates on Wilson measures, differential operators and limits are mathematical arguments in the linked notes and require independent review.

