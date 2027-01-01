# A conditional transmission test for the rectangular comparison

28 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Even powers](WILSON_EVEN_FOLD_GUIDE.md)

## What can be checked on a single rectangle?

On a periodic spatial box of scaled lengths $(1,1,B)$ record the entire history of two opposite site planes, including temporal links on the planes. With free temporal ends [the two halves are then conditionally independent](WILSON_WALL_CONDITIONING.md). An odd reflection eigenstate of low energy with an even zero-momentum gap supplies an almost perfectly predictable skew function of those halves. A [finite-rank obstruction](WILSON_SKEW_RANK.md) then gives a [lower energy bound](WILSON_ODD_CHANNEL_GAP.md) from the conditional rank at one positive separation. An alternative [matching bound](WILSON_HALF_RANK_INFORMATION.md) uses the error probability of the optimal assignment of two final records.

In the long-direction reading, [four copies](WILSON_FOUR_FOLD_RIGIDITY.md) at shifts adding to zero force three distinct products whenever there are two visible positive rates. The other reading has room for only two such rates after the strong invariant tests. This gives a [two-stage comparison](WILSON_TWO_STAGE_EVEN_FOLD.md), requiring a weak lower bound at just one spatial shape. The [combined test](WILSON_WALL_RANK_TEST.md) concerns only zero-momentum energies and the conditional one-arm experiment.

This is a reduction. A uniform estimate on the actual Wilson channels, the direct zero-momentum estimates, the common continuum hypotheses and the field reconstruction remain separate issues. In particular exact independence across the two halves gives no independence between the two ends of one half.

## What has been checked?

* [Skew approximation and matching](scripts/wilson_skew_rank_checks.py) includes 7,371 exact product comparisons, six incidence examples and numerical tests on 425 complex channels, with 85 restricted trace comparisons and 118 ordering controls. [Record](data/wilson_skew_rank_checks.json).
* [Wall calculation](scripts/wilson_wall_channel_checks.py) includes 3,200 exact sign-action tests over 200 wall assignments and 32,352 numerical conditional words for 48 open-chain pairings. [Record](data/wilson_wall_channel_checks.json).
* [Four copies](scripts/wilson_four_fold_checks.py) uses rational arithmetic for 378 product tests, 189 odd versus even controls and 144 time and gap comparisons. [Record](data/wilson_four_fold_checks.json).

The Lean 4.28 files cover 37 identities and implications in [skew approximation](UnifiedTheory/Audit/WilsonSkewRank.lean), [the odd gap algebra](UnifiedTheory/Audit/WilsonOddChannelGap.lean) and [four-copy rigidity](UnifiedTheory/Audit/WilsonFourFoldRigidity.lean). Their [first](scripts/CheckWilsonSkewRank.lean), [second](scripts/CheckWilsonOddChannelGap.lean) and [third](scripts/CheckWilsonFourFoldRigidity.lean) axiom lists use only standard axioms. The measure, geometry and asymptotic arguments are written proofs for review.

~~~sh
python3 -B scripts/wilson_skew_rank_checks.py
python3 -B scripts/wilson_wall_channel_checks.py
python3 -B scripts/wilson_four_fold_checks.py
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonSkewRank.olean UnifiedTheory/Audit/WilsonSkewRank.lean
lake env lean scripts/CheckWilsonSkewRank.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonOddChannelGap.olean UnifiedTheory/Audit/WilsonOddChannelGap.lean
lake env lean scripts/CheckWilsonOddChannelGap.lean
lake env lean -o .lake/build/lib/lean/UnifiedTheory/Audit/WilsonFourFoldRigidity.olean UnifiedTheory/Audit/WilsonFourFoldRigidity.lean
lake env lean scripts/CheckWilsonFourFoldRigidity.lean
~~~
