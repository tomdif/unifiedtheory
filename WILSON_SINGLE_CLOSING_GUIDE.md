# Guide to the single reflected test

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Criterion](WILSON_SINGLE_KLEIN_CLOSING.md) · [Subsequent repair](WILSON_POLYNOMIAL_ZERO_MOMENTUM.md)

The key target in this calculation is a **lower** bound on the partition with time closed by reflection of just the long spatial axis $y$. On spatial lengths $(1,1,B)$ a log loss of $10^{-12}QB$ can be tolerated. With the ordinary compact hypotheses, a short trace bound, suitable zero-momentum estimates and the stated choice of time, this is enough to return an exponentially small vacuum correction to the unit cube. The proof works at fixed parameters before refinement.

1. The [counterexample](WILSON_REFLECTED_TRACE_COUNTEREXAMPLE.md) rules out taking a lower bound of one in Perron units from split positivity alone. Its matrices are abstract finite transfers.
2. [Triangle insertion](WILSON_TRIANGLE_INSERTION.md) lets one keep a lower bound at one threefold convolution while adding two arbitrary pairs. An even density with no triangles can have zero odd convolution at the identity.
3. [Sevenfold rigidity](WILSON_SEVEN_FOLD_RIGIDITY.md) uses a single contributing triple of bins, then varies the other two pairs. This forces three product rates from any two well-separated surviving bins. Only two rates are available with the required accuracy in the reflected geometry.
4. The [one-rectangle argument](WILSON_SINGLE_KLEIN_CLOSING.md) uses odd powers three and seven to keep the signs of the reflection eigenvalues. The [second clock](WILSON_KLEIN_CONTINUATION.md) gives a variant with smaller aspect and more invariant tests. Neither proves the required energy lower estimates.
5. [Assignment affinity](WILSON_KLEIN_AFFINITY.md) relates the same test to a fourth power sum of singular values of a square-root density. Subsequent options are [finite wall records](WILSON_LOCAL_WALL_GUIDE.md) and [bulk matching followed by repair](WILSON_POLYNOMIAL_REFLECTION_GUIDE.md).

## Replays and scope

* [Integer transfer code](scripts/wilson_klein_counterexample_checks.py) and [results](data/wilson_klein_counterexample_checks.json) check three models by two distinct inequalities.
* [Exact abelian tests](scripts/wilson_triangle_insertion_checks.py) and [results](data/wilson_triangle_insertion_checks.json) cover 360 insertions, 1,436 odd extensions, 126 seven-node tests, 70 controls with a quotient of order two and 16 clock comparisons.
* [Finite affinity code](scripts/wilson_klein_affinity_checks.py) and [results](data/wilson_klein_affinity_checks.json) include 800 paired kernels and 1,200 stationary and thermal comparisons in floating arithmetic.

Run each with Python 3 from the repository root to compare with the checked record. The Lean files cover selected finite sums and inequalities in [triangle insertion](UnifiedTheory/Audit/WilsonTriangleInsertion.lean), [two-rate rigidity](UnifiedTheory/Audit/WilsonSevenFoldRigidity.lean), [clock arithmetic](UnifiedTheory/Audit/WilsonSingleKleinClosing.lean) and [affinity](UnifiedTheory/Audit/WilsonKleinAffinity.lean). These checks do not formalize the full argument. In particular they certify no spectrum of a refining Wilson family or reconstructed theory.

