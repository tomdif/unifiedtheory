# One period, two pairings and a test on sparse time strips

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Sufficient physical criterion](WILSON_QUARTER_TURN_TEST.md) · [Sparse binary test](WILSON_ALTERNATE_STRIP_EVENTS.md)

## Status

This is a conditional reduction for the ordinary four-dimensional $SU(2)$ Wilson family. At one sufficiently large physical size it gives a test on one fixed resolution with only a polynomial absolute error. The required inequality for the actual coarse law is **unproved**. The inference to a selected physical gap assumes the stated reconstruction, sampling, trace and reference hypotheses throughout. It does not by itself establish existence or a mass gap for continuum Yang–Mills theory.

1. [A narrow time separation](WILSON_NARROW_CUT_SWAPS.md) permits polynomial errors in a thermal concentration estimate. A small covariance between opposite arcs gives either a nearly pure vacuum or a very small vacuum probability. In the latter case changes of order in a short four-cut experiment still cost very little.
2. [The moving-diameter lemma](WILSON_DIAMETER_READINGS.md) takes the second case and constructs a nearly balanced binary reading that agrees with itself after a quarter turn. It uses a chain on two cuts to find two successive readings that barely change, then alternates those readings around the **actual** time circle. [The initial information bound and rounding](WILSON_TURNING_DIAMETERS.md) control the two different uses of the refinement.
3. [The two-pair test](WILSON_QUARTER_TURN_TEST.md) thus needs strong decorrelation on one pairing and only the exclusion of near-perfect agreement on another pairing of the **same** four equally spaced time cuts. It would suffice to bound one weak variance coefficient on [the fine field](WILSON_UNPINNED_HEAT_TEST.md) or on [the level-zero field](WILSON_FIXED_LEVEL_HEAT.md). The latter can be restricted to a sparse list of time strips.
4. Alternatively, [the binary test](WILSON_ALTERNATE_STRIP_EVENTS.md) asks that a yes-or-no decision on the even strips of probability between $P^{-132}$ and $1/2$ cannot be predicted from the odd strips to within a fixed small fraction of that probability. [The proof](WILSON_STRIP_PROPAGATION.md) uses locality only for the original cut law and permits a finite label per retained link.

Here $P$ is fixed before refinement and large-volume limits. Uniform bounds are required at the actual bare coefficients prescribed by those limits. The large number of strips and potentially much larger number of decisions are important limitations of this form of the test. The [alternative fixed patch test](WILSON_SINGLE_FIELD_GUIDE.md) is spatially local and has a much stricter error requirement.

## Checks

* [Diameter replay](scripts/wilson_diameter_checks.py) and [counts](data/wilson_diameter_checks.json). Rational laws and 384-bit Arb intervals on 15 positive finite transfer rings. The replay compares adjacent-pair information loss with actual rotations 90 times, checks 45 reordered observations and 3,216 sign averages, and includes a separate eight-state example with a strictly positive sign lower bound.
* [Strip replay](scripts/wilson_strip_checks.py) and [counts](data/wilson_strip_checks.json). Exact rational checks on 706 events from 16 tables, 320 separate-channel examples and 104 pre-contact calculations on four inhomogeneous binary rings. The eight negative controls continue past contact.
* [Diameter Lean statements](UnifiedTheory/Audit/WilsonDiameterFinite.lean) and [strip Lean statements](UnifiedTheory/Audit/WilsonStripFinite.lean) cover 31 finite algebraic steps, including Hilbert-norm telescoping, sign errors, the median inequality and geometric iteration. [First](scripts/CheckWilsonDiameterFinite.lean) and [second](scripts/CheckWilsonStripFinite.lean) axiom runs. These checks do not formalize the full analytic arguments or decide the open probability bound.

~~~sh
python3 -B scripts/wilson_diameter_checks.py
python3 -B scripts/wilson_strip_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonDiameterFinite.olean UnifiedTheory/Audit/WilsonDiameterFinite.lean
lake env lean scripts/CheckWilsonDiameterFinite.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonStripFinite.olean UnifiedTheory/Audit/WilsonStripFinite.lean
lake env lean scripts/CheckWilsonStripFinite.lean
~~~
