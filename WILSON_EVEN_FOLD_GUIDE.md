# What is left by the even power of a reflected trace?

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Odd-power comparison](WILSON_ODD_FOLD_GUIDE.md)

## Inputs and consequences

On a spatial rectangle of scaled lengths $(1,1,s)$ reflect the long axis. For low energies the neutral zero-momentum gap leaves at most one term per transverse momentum in the reflected trace with longitudinal momentum zero. [Squaring before integration](WILSON_EVEN_FOLD_DEFECT.md) and subtracting the same trace with twice the time period leaves twice the partition of the **negative** parity states up to a controlled error. Thus at the two endpoints it suffices to bound moving levels of that parity. The comparison needs no direct estimate on moving positive-parity levels.

There is an alternative on the ordinary three-dimensional cut. [Splitting each time step](WILSON_REFLECTION_MATRICES.md) at two spatial walls gives a sum of real matrix congruences. For an odd state the two natural moduli both have small Dirichlet energy. A [three-point inequality](WILSON_SKEW_TRIANGLE.md) quantifies their incompatibility with the same positive vacuum. The resulting [ground-state test](WILSON_ODD_REFLECTION_COST.md) uses only the **longitudinal** moving line and a ratio of singular values in the Perron vector. In this argument replacing the longitudinal line by a single zero momentum is unjustified, since spatial translations can move the reflection cut.

The ratio can deteriorate as the lattice is refined. A [family of circle kernels and finite matrices](WILSON_SKEW_POWER_KERNEL.md) rules out a proposed dimension-independent shortcut, including for positive Gram kernels. Whether the actual Wilson eigenvectors satisfy a useful lower bound is open. These are sufficient conditions and finite inequalities. The zero-momentum tests, the common continuum inputs and the physical field construction are separate.

## Scope of the checks

[Exact calculations](scripts/wilson_even_fold_checks.py) check the parity defect in 11,110 power sums with 60 negative controls, 1,800 integrated midpoint inequalities and 3,993 weighted triangle inequalities. They also check 1,500 steps of the coefficient inequalities in the circle example. [Record](data/wilson_even_fold_checks.json).

[Matrix calculations](scripts/wilson_reflection_matrix_checks.py) include 630 complex skew pairs, 162 positive transfers on matrix fields and ten Fourier checks of the counterexample. These are numerical diagnostics. [Record](data/wilson_reflection_matrix_checks.json).

[Skew triangle](UnifiedTheory/Audit/WilsonSkewTriangle.lean) and [even defect](UnifiedTheory/Audit/WilsonEvenFoldDefect.lean) check 29 identities and implications in Lean 4.28. The [triangle](scripts/CheckWilsonSkewTriangle.lean) and [defect](scripts/CheckWilsonEvenFoldDefect.lean) axiom lists use only standard axioms. These include the Hilbert-space triangle deficit and a finite sum of midpoint squares. They do not formalize the full transfer identities or a gap on the physical law.

~~~sh
python3 -B scripts/wilson_even_fold_checks.py
python3 -B scripts/wilson_reflection_matrix_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonSkewTriangle.olean UnifiedTheory/Audit/WilsonSkewTriangle.lean
lake env lean scripts/CheckWilsonSkewTriangle.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonEvenFoldDefect.olean UnifiedTheory/Audit/WilsonEvenFoldDefect.lean
lake env lean scripts/CheckWilsonEvenFoldDefect.lean
~~~
