# What remains in the invariant-sector route

28 December 2026 · [Progress index](WILSON_MASS_GAP_PROGRESS.md) · [Theorem under assumptions](WILSON_INVARIANT_CLUSTER_CRITERION.md) · [Shorter test list](WILSON_SPARSE_INVARIANT_RETURN.md)

**The continuum mass gap remains open.** Here is a sufficient condition for one $SU(2)$ route. Its direct energy measurements all concern states unchanged by translations, center flips, coordinate reflections and exchange of the two fixed spatial directions. Earlier strip work also asked for a lower bound in all the other zero-momentum neutral parities together. The new proof allows up to 128 low ordinary levels.

## The outstanding inequality

Fix the physical width, mesh sequence and threshold in the [shorter criterion](WILSON_SPARSE_INVARIANT_RETURN.md#1-a-different-list-at-one-width). For each aspect on its finite list, take the [binary experiment](WILSON_BRIDGE_SIGN_TESTS.md) with the [reduced sample count](WILSON_BRIDGE_SAMPLE_SIZE.md). A cut is the entire field on one spatial slice. The experiment constructs 64 ways to split the cuts into two classes, using a matrix of similarities between conditional distributions of opposite cuts. Use the same split at every observation time on a fresh periodic Wilson box.

Let $p_m(A)$ be the chance that **all** $m$ observed cuts land in $A$. The probability below is over the random list used to construct the 64 splits. It suffices to prove
$$
 \boxed{\displaystyle
 \limsup_{\rm mesh}\Pr_{\rm list}\Big\{
        \exists i<64:\ 
        p_m(A_i)>0.80^m\ \text{and}\ p_m(A_i^c)>0.80^m
                       \Big\}\le 1/2 .}
$$
This is a quantitative question about how long a binary reading persists. If the invariant gap were below the target along some subsequence, the probability on that subsequence would be at least $0.99$ once the mesh is fine. The derivation uses [positive compressions](WILSON_INVARIANT_PERSISTENCE.md#2-compression-to-a-set) and the sampled two-dimensional subspace. There is also a [test on the first two eigenvalues of the sample matrix](WILSON_BRIDGE_SIGN_TESTS.md#3-an-alternative-with-just-a-matrix-and-a-small-threshold).

No bound of the displayed kind has been established here for the true Wilson family. The number of cuts sampled is finite at fixed physical parameters, but can be exceedingly large. The experiment requires the actual conditional laws. A [rare-state example](WILSON_RARE_BRIDGE_CUTS.md) shows an exponential cost can remain even with two states. The 64 decisions depend on the sampled list. They are not a fixed collection of 64 Wilson loops.

## What such a proof would buy

1. Under the [ordinary compactness and single-cube hypotheses](WILSON_INVARIANT_PRESSURE_RETURN.md#1-inputs-and-list), a [stationary comparison](WILSON_STATIONARY_REFLECTION_FLOOR.md) supplies a lower bound on a reflected partition at every later clock. [Thermal row concentration](WILSON_THERMAL_ROW_CONCENTRATION.md) then bounds the cost of states changing sign under that reflection.
2. [Choosing the clock from the preceding pressure change](WILSON_ADAPTIVE_FOLDED_CLOCKS.md) and separating a possible cancellation by a [signed determinant](WILSON_SIGNED_VACUUM_DETERMINANT.md) give an exponentially small pressure, using the earlier analytic continuation and root estimates.
3. A [bounded-multiplicity argument](WILSON_FINITE_MULTIPLICITY_RETURN.md) gives two ordinary thermal traces near the same integer on one cube. The cited [finite-volume propagation argument](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../swarm/sign/thermal_seed.md) then separates the 129th level from the vacuum uniformly on larger cubes. The proof gives no separation of the first two levels.
4. With [the required field limits and relativistic reconstruction](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/finite_rank.md), a finite-dimensional subspace below a fixed threshold cannot contain any nonzero positive-energy orbit. This gives a continuum gap conditional on those inputs. Identification of nontrivial Yang–Mills fields, vacuum selection and the uniform estimates on a common physical trajectory remain separate tasks. The discussion here only treats $SU(2)$.

The estimates at finite couplings previously reported by the different research routes do not supply this refining-family test. They also do not settle the additional analytic hypotheses.

## Verification scope

Run the [combined replay](scripts/check_wilson_invariant_return.py) in the repository with Python, NumPy and the local Lean 4.28.0 mathlib build.

~~~sh
python3 -B scripts/check_wilson_invariant_return.py
~~~

The [expanded replay](WILSON_MIDPOINT_GUIDE.md#checks) compares seven finite-model and arithmetic records and rechecks 78 selected Lean deductions. The finite transfers include deliberately slow examples. Their detection checks the method in examples, with no measurement of the missing continuum Wilson bound. The analytic argument and its cited dependencies still need independent review.

