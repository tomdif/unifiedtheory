# A test of the single-period argument outside Wilson theory

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Four-cut consequence](WILSON_FOUR_CUT_COERCIVITY.md)

* [The finite ring](WILSON_RANK_STEP_RING.md) uses a random outer product over a prime field. Its trace at period $2m$ is comparable to $q^{(d-m)^2}$.
* [An estimate for every bounded observation](WILSON_RANK_STEP_COVARIANCE.md) gives covariance at most $59/(q-1)$ even for readings of the two full disjoint half-arcs, including in a strictly positive version. Yet two single opposite cuts have TV distance from independence tending to one.
* [The subdivision check](WILSON_RANK_STEP_REFINEMENT.md) shows a negative mass for an explicit minor event at the positive semidefinite half-step. This construction cannot disprove the Wilson conclusion. It rules out an attempted purely discrete covariance shortcut without additional inputs.

The [replay](scripts/wilson_rank_step_checks.py) verifies 952 rational mass comparisons, the full-rank counts and multiplicities on two small examples (17,496 distinct endpoint tuples for a fixed start), 199,022 conditional phase histograms, and the determinant probabilities at 20 integer times. [Recorded counts](data/wilson_rank_step_checks.json).

The [Lean checks](UnifiedTheory/Audit/WilsonRankStepFinite.lean) cover 14 algebraic steps including the rank-one idempotent identity, counting exponents, common mass, summation of the two Fourier costs, covariance perturbation and the negative root test. [Axiom run](scripts/CheckWilsonRankStepFinite.lean). The finite-field construction and analytic implications are given in prose.

~~~sh
python3 -B scripts/wilson_rank_step_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonRankStepFinite.olean UnifiedTheory/Audit/WilsonRankStepFinite.lean
lake env lean scripts/CheckWilsonRankStepFinite.lean
~~~
