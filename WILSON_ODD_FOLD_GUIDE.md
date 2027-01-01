# Reflected tubes and the zero-momentum tests

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Ordinary invariant grid](WILSON_INVARIANT_TUBES.md) · [Earlier exchange criterion](WILSON_EXCHANGE_CLOCKS.md)

## What the reductions give

The two arguments below address the same obstacle. A reflected time closure can eliminate longitudinal momentum, but each transverse label can still carry either sign. Bounding the signed sum at zero displacement does not automatically bound its average. With a common coefficient, compact rectangular bounds, the ordinary transfer framework and the indicated tests, both arguments give exponentially small scaled pressure and a weak zero-momentum gap at a cube. [Dyadic momentum transport](WILSON_DYADIC_MOMENTUM.md#8-removing-the-short-length-growth-assumption-for-the-gap-criterion) then gives a volume-uniform physical neutral gap on the extraction.

Use lengths in units of $r$, energies multiplied by $r$. Here $P=1+Y(1/8;1,1,1)\le c_* Q^4/(1+\log Q)^5$ with $Q$ large. Both arguments need the ordinary invariant energy grid through $11B$, a zero-momentum gap including all parities at $3B/4$ and one more ordinary reflection-even zero-momentum test. All energy thresholds are $Q$ unless otherwise specified.

| Additional input | $B$ up to dyadic rounding | Other ordinary test | Mechanism |
|---|---:|---:|---|
| One convolution floor at one shape, $k=O(Q^m)$ | $Q^{m+3}$ | $2(2k+1)B$ | An odd power retains the reflection sign |
| One upper bound on a weighted difference of six averages | $Q^3$ | $4B$ | Full inversion and a sum of squares |
| Second absolute exponent at most $-Q$ at $3B/4$ for each of a dense set of rational seam displacements | $Q^3$ | $4B$ | Sufficient for the preceding row |

For the first row see [midpoint recovery](WILSON_FOLDED_CONVOLUTION.md), [the odd power argument](WILSON_ODD_FOLD_TUBES.md) and [a sufficient condition on the measure of a set](WILSON_TRANSVERSE_SPREAD.md). For the second see [the inversion wall identity](WILSON_SCREW_INVERSION.md) and [squaring before averaging](WILSON_SCREW_SQUARES.md). For the last see [the spectral test](WILSON_SCREW_SPECTRAL_TEST.md), [the lift on a fixed screw torus](WILSON_SCREW_LABELS.md) and [absolute level comparison](WILSON_SCREW_TRANSPORT.md).

The hypotheses are unproved on a physical Wilson family. The last row involves infinitely many shifts and no estimate uniform in their denominators. The first row concerns a reflected translation distribution and differs from [the earlier fractional-moment criterion](WILSON_POLYNOMIAL_TUBES.md) for ordinary translated partitions. For a selected continuum field gap one also needs the compatible local and reconstruction inputs in [the neutral statement](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables).

## Scope of the checks

The [rational script](scripts/wilson_folded_convolution_checks.py) verifies 3,780 radical inequalities with both equal and unequal splits. It includes 36 failures with no floor, 360 failures of substituting even powers for odd ones and 420 finite sum-of-squares examples. [Recorded counts](data/wilson_folded_convolution_checks.json).

The [link script](scripts/wilson_screw_folding_checks.py) compares the two plaquette word multisets including orientation, half weights, all eight choices of the three signs encoded by bit masks, and the two endpoint constraints. On 104 geometries the comparisons cover 667,968 original plaquettes and 195,648 endpoint link tests. [Recorded counts](data/wilson_screw_folding_checks.json).

[Finite convolution](UnifiedTheory/Audit/WilsonFoldedConvolution.lean) includes the weighted midpoint recovery inequality for counting sums on a finite family with a permutation in each row. [Finite squares](UnifiedTheory/Audit/WilsonScrewSquares.lean) includes the square bound, recovery by counting labels and arithmetic for the basis changes and errors. The [first](scripts/CheckWilsonFoldedConvolution.lean) and [second](scripts/CheckWilsonScrewSquares.lean) axiom replays cover 28 statements with only standard Lean axioms. These checks do not certify the full transfer or analytic arguments.

~~~sh
python3 -B scripts/wilson_folded_convolution_checks.py
python3 -B scripts/wilson_screw_folding_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonFoldedConvolution.olean UnifiedTheory/Audit/WilsonFoldedConvolution.lean
lake env lean scripts/CheckWilsonFoldedConvolution.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonScrewSquares.olean UnifiedTheory/Audit/WilsonScrewSquares.lean
lake env lean scripts/CheckWilsonScrewSquares.lean
~~~
