# Probability tests for the regional argument

27 December 2026 (New York) · [Regional argument](WILSON_REGIONAL_RESAMPLING.md) · [Program](scripts/wilson_regional_law_checks.py) · [Results](data/wilson_regional_law_checks.json) · [Lean](UnifiedTheory/Audit/WilsonRegionalLawChecks.lean) · [Axioms](scripts/CheckWilsonRegionalLawChecks.lean)

The program uses exact fractions.

* For 40 pairs of chains with different rightmost weights, copying the first entry and completing by the second conditional law has the exact density cost of the left marginal ratio. A direct formula with factor $11^{1-n}$ checks the end influence for these chains of length $n$.
* In 100 small probability models, choose two successive swaps using both the current seeds and the unused future seeds. Summing over possible choices **before** applying the future kernels gives a valid bound on 2,400 output states. Conditioning the future as if the observed decision were independent of it fails in every model. Substituting the modified companion fields for the unmodified sources also changes the recorded joint law in every model. These checks illustrate why [the two projections of the bounding measure](WILSON_COUPLED_REFINEMENT.md#4-domination-in-the-presence-of-common-choices) are different.
* In the [two-sign example](WILSON_REGIONAL_CONSEQUENCES.md#3-why-a-strict-estimate-is-still-needed) use $1-2^{-n}$ for exact rational arithmetic. The program checks all three eigenvectors on each of 80 fibers and 1,600 conditional variance inequalities.
* Thirteen Lean statements cover finite domination and decision sums, a path inequality on finite probability spaces, the factor 288, growth and geometry arithmetic, an inner product bound and the obstruction from a positive eigenvalue below the requested threshold. They do not verify the sampled-history hypotheses or the full analytic proof.

~~~sh
python3 -B scripts/wilson_regional_law_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonRegionalLawChecks.olean UnifiedTheory/Audit/WilsonRegionalLawChecks.lean
lake env lean scripts/CheckWilsonRegionalLawChecks.lean
~~~
