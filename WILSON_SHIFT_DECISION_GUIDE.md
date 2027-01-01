# Translating just one of two time slices

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Cyclic comparison](WILSON_CYCLIC_SHIFT_CRITERION.md) · [Two-strip test](WILSON_SHIFT_DECISION_PRESSURE.md)

## Main implication

Take the common-coefficient Wilson, pressure and selected-field hypotheses in the linked proofs. On a spatial cube of side $P=2^jP_0$, set $q=2^{\lceil(3/4)\log_2 j\rceil}$ and take time period $P/q^4$. There is one experiment on each large doubling scale. Hand an observer the two complete records at opposite times. With probability one half shift just the second one by
$$
                      (P/q,\ P/q^2,\ P/q^3).
$$
If the least probability of a wrong decision is at least $P^{-A}$ for any fixed $A>0$ throughout the required sequence, a positive selected physical mass gap follows. With the stated inverse sampling and noise assumptions it suffices to impose this bound on [two strips of finitely labeled level-zero links](WILSON_SHIFT_DECISION_PRESSURE.md), each of radius $C_A\log(2P)$. The probability estimate on the actual unpinned law is **open**.

The inference uses the following facts.

1. The affinity of the two possible fine-cut laws is the thermal translation character. It bounds twice the least decision error from above.
2. [Three changes of the clock](WILSON_CYCLIC_SHIFT_CRITERION.md) bound the shifted integral by the ordinary cube integral at $P/q$ with the same four-volume. The comparison handles states with zero momentum as well. The triangular pressure bound and a recurrence on dyadic scales give summability of the vacuum correction.
3. The existing [two-scale selection](WILSON_TWO_CUT_SCALES.md) or [pressure argument](WILSON_SCALE_CLOSURE.md) requires the corresponding reconstruction and transfer inputs. This argument alone establishes neither existence of the continuum theory nor the needed probability estimate.

## A different sufficient input

For each shift an [explicit sign of a kernel comparison](WILSON_THERMAL_SHIFT_OVERLAP.md) can be tested against its reflection. A small covariance forces the thermal character close to one if the two shifted pair laws overlap. The [range calculation](WILSON_SHIFT_DECISION_RANGE.md) and a path in the translation group show how to maintain that overlap. A [bound on three half shifts](WILSON_FOUR_SHIFT_BARRIER.md) can make the separation in the covariance test grow in physical units. These are separate sufficient estimates. They are unnecessary if one can prove the direct two-strip test.

## Finite checks

* [Rational control](scripts/wilson_shift_decision_checks.py) and [counts](data/wilson_shift_decision_checks.json). On 64 transfers the check uses 896 sign covariances including 156 direct four-cut expansions, together with 252 tests of equivariant channels and label regeneration. Keeping the forward order on the second pair would give 50 negative covariances.
* [Geometry control](scripts/wilson_cyclic_shift_checks.py) and [counts](data/wilson_cyclic_shift_checks.json). There are 66 integer changes of basis, 480 rational recurrence tests and 3,969 schedule checks. The 192-bit Arb checks use **massive nearest-neighbor Gaussian** integrals to check the direction of the shape inequalities, including successive skew shapes. They supply no data about the value of the Wilson ratios.
* [Shift inequalities](UnifiedTheory/Audit/WilsonShiftDecisionFinite.lean) and [pressure algebra](UnifiedTheory/Audit/WilsonCyclicShiftFinite.lean). The [first](scripts/CheckWilsonShiftDecisionFinite.lean) and [second](scripts/CheckWilsonCyclicShiftFinite.lean) axiom checks cover 35 finite statements with only standard Lean axioms. The analytic operator, probability and continuum arguments remain mathematical proofs for review.

~~~sh
python3 -B scripts/wilson_shift_decision_checks.py
python3 -B scripts/wilson_cyclic_shift_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonShiftDecisionFinite.olean UnifiedTheory/Audit/WilsonShiftDecisionFinite.lean
lake env lean scripts/CheckWilsonShiftDecisionFinite.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonCyclicShiftFinite.olean UnifiedTheory/Audit/WilsonCyclicShiftFinite.lean
lake env lean scripts/CheckWilsonCyclicShiftFinite.lean
~~~
