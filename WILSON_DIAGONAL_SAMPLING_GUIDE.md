# From timed observations to a momentum test

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier local cone](WILSON_MOMENTUM_UPPER.md) · [Two lengths](WILSON_TWO_LENGTH_FOLD.md)

## What follows at present

On a fixed physical unit torus of the original Wilson law, the [observation set](WILSON_DIAGONAL_SAMPLING.md) reaches every spatial point during a time interval of length $2/m$ while leaving separated bands in both diagonal transfer directions. The [joint reading estimate](WILSON_TIMED_VISIBILITY.md) permits a single nonlinear function of all the observed links. Its proof needs compact rectangular limits with integer translation labels. The stated polynomial cost uses in addition a $C w^{-3}$ short-clock bound.

On the stationary cylinder with the same spatial side, let $W$ be this record, $X$ the complete slice just before the record and $Y$ the slice at $2/m$. If a unit vector $f$ through physical energy $E\le m^4$ carries an integer momentum index $|p|\ge C_1m^5$, the [mean-square estimate](WILSON_OBSERVATION_RECOVERY.md) gives
$$
              \|\mathbb E[f(X)\mid W]\|_2^2\le C_2(1+E)/m
$$
in upper mesh limit. The proof handles arbitrarily rare amplitudes by truncating the modulus at the far endpoint in dyadic bands. The masks can miss winding information exactly. In particular they cannot connect opposite electric characters along the tested axis.

One unproved sufficient input is that on neutral states with zero average under translations of that axis,
$$
 \mathbb E\operatorname{Var}(f(X)\mid W)
        \le (1-\rho)\|f\|_2^2
              +C m^{1-\alpha}\mathbb E|f(X)-f(Y)|^2
$$
for some $\alpha,\rho>0$ in the precise sense of [§3](WILSON_OBSERVATION_RECOVERY.md#3-a-single-conditional-inequality-sufficient-for-a-polynomial-bound). It would bound the neutral momentum polynomially in the energy. [Reference transport](WILSON_CUBIC_LABEL_COST.md) and the [progression argument](WILSON_PROGRESSION_TEST.md) would then remove the moving line test in the two-length comparison at polynomial aspect ratios. They also allow lower bounds restricted to a single label in certain forced progressions.

The remaining tests of zero-momentum gaps, the hypotheses on one common continuum trajectory and the [field and reconstruction conditions](WILSON_NEUTRAL_TUBES.md#5-neutral-trace-large-cubes-and-local-observables) remain separate. No physical mass is inferred from the observation upper bound alone.

## Verification

[Observation checks](scripts/wilson_diagonal_sampling_checks.py) cover a full cell of 12,000 spatial positions, 43,800 diagonal gaps using both signs and 1,400 rational amplitude pairs. There are also 216 floating-point checks of the bound for one joint insertion across three bands and negative controls for even period multipliers and for inferring small second moment from small first moment. [Counts](data/wilson_diagonal_sampling_checks.json).

[Transport checks](scripts/wilson_cubic_label_checks.py) include 4,070 rational estimates, 33,048 harmonic chord estimates, 120 dyadic calendars and 712 stopping indices. [Counts](data/wilson_cubic_label_checks.json).

[Observation arithmetic](UnifiedTheory/Audit/WilsonTimedVisibility.lean) and [transport arithmetic](UnifiedTheory/Audit/WilsonCubicLabelCost.lean) give 32 statements with only standard axioms in the [first](scripts/CheckWilsonTimedVisibility.lean) and [second](scripts/CheckWilsonCubicLabelCost.lean) Lean 4.28 replays. These cover finite sums and scalar inequalities, including the residual Hilbert-space bound. The analytic and lattice arguments are mathematical proofs for review outside those checks.

~~~sh
python3 -B scripts/wilson_diagonal_sampling_checks.py
python3 -B scripts/wilson_cubic_label_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonTimedVisibility.olean UnifiedTheory/Audit/WilsonTimedVisibility.lean
lake env lean scripts/CheckWilsonTimedVisibility.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonCubicLabelCost.olean UnifiedTheory/Audit/WilsonCubicLabelCost.lean
lake env lean scripts/CheckWilsonCubicLabelCost.lean
~~~

