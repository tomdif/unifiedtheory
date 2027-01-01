# Fixed-volume separation and the missing large-volume estimate

28 December 2026 · [Progress index](WILSON_MASS_GAP_PROGRESS.md) · [Earlier invariant-sector guide](WILSON_INVARIANT_RETURN_GUIDE.md)

**The continuum mass gap is unproved.** The following arguments concern the ordinary four-dimensional $SU(2)$ Wilson transfer. They give conditional control through refinement on fixed spatial regions and isolate what is still needed when the region grows.

## Results for review

Start with the [single-cube hypotheses](WILSON_SIMULTANEOUS_CUBE_REPAIR.md#1-statement-and-inputs) at physical side $r\ge64$ divisible by 16, including the uniform estimates on products of copies. These involve the actual histories, normalization, rare configurations, conditional sampling and local changes of the field. They are substantive analytic assumptions. No step below replaces the fine bare coefficient by a nearby coefficient when changing the geometry.

* [Induction on the number of enlarged periods](WILSON_CUBE_PRESSURE_INDUCTION.md) bounds the ordinary excess pressure for all sides at least $r$. The argument matches a slice while keeping an opposite cut as a passive observation. Reading an enlarged spatial direction as time reduces the number of long transverse periods by one. The resulting thermal bound is summable in the pressure calculation over repeated doublings.
* [Matching tilted midpoint distributions](WILSON_TILTED_MIDPOINT_GAP.md) gives a lower bound on the ordinary gap in physical units, in every sector. If $V$ is the spatial volume divided by $r^3$ and all sides are at least $r$, the bound is $r^{-1}\exp[-C_{r,\epsilon} V^{1+\epsilon}]$. The key identity is an exact second moment of the change of measure independent of the probability of the eigenfunction's sign. The earlier [S2](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/splice.md#6-the-log-likelihood-and-transfer-gap) already gave the analogous order on admissible cubes with their histories. The extension here works from one size on larger rectangles. [Smaller sides down to a quarter of the reference](WILSON_RECTANGULAR_SLICE_REPAIR.md) require an extra pressure assumption.
* [Transporting the matching estimate](WILSON_REPAIR_ACROSS_PERIODS.md) supplies the particular comparison used at larger widths in the [stationary argument](WILSON_PASSIVE_CORNER_REPAIR.md). It does not produce a full sampled history at those widths or give pressure compactness down to arbitrarily small positive lengths.
* [Repeated reflections of a local event](WILSON_LOCAL_RECTANGLE_COPIES.md) give a finite Wilson inequality independent of the surrounding volume. With the single-cube inputs, the [error of predicting a bounded local reading](WILSON_LOCAL_PREDICTION_FLOOR.md) from the whole distant field is bounded below when the variance is bounded below. This is uniform also on the stationary cylinder with even spatial periods.
* [Deleting a spatial region from a narrow time band](WILSON_SPATIAL_DELETION_ENERGY.md) controls the low-energy part of the prediction error for an arbitrary bounded reading in the **physical** transfer spectrum. The argument needs the exterior of a band of positive time thickness. Agreement just on an exterior part of one time slice need not survive the local changes.

## Why this still falls short

The ordinary gap estimate permits decay to zero at large spatial volume. The local bound is independent of surrounding volume, but it controls only the part of a reading lost when the region is removed. The complementary predictor can still carry low positive energies. The [independent signal example](WILSON_SPATIAL_DELETION_ENERGY.md#5-infinitely-many-distinct-positive-energies) has a unique vacuum, a local reading with positive energies approaching zero, and even stronger decay of the residual. It is a check on an attempted inference. It has no Wilson action and is not a counterexample to Yang–Mills theory.

## A sufficient quantitative target

One option uses the common trajectory, symmetry markings, pressure and geometric hypotheses of the [sparse criterion](WILSON_SPARSE_INVARIANT_RETURN.md). [A change of period](WILSON_RECTANGULAR_BLOCK_LIKELIHOOD.md) and [local messages with a common random tape](WILSON_LOCAL_CUT_MESSAGES.md) allow a test on [two ordinary rings](WILSON_FINITE_BAND_PERSISTENCE.md#1-the-experiment) at each of the specified spatial aspects. The number of symbols can be bounded before refinement. The readings themselves depend on the mesh. These tests use the two-way maps in addition to matching.

Let $\mathcal D$ be the event that the two rings have disjoint sets of observed tuples, with $M$ observations on each ring and the independent symmetry randomizations specified there. The open estimate is
$$
                 \limsup_{\mathrm{mesh}}\Pr(\mathcal D)^{1/(2M)}
                                 \le 0.91 .
$$
A low invariant excitation at or below the chosen threshold $Q$ would give a value above $0.915$. This is a one-event alternative to a maximum over all binary partitions. The period can be prohibitively large. No estimate at these thresholds is available here for the actual Wilson family. The [conditional conclusion](WILSON_INVARIANT_CLUSTER_CRITERION.md) uses additional analytic and relativistic reconstruction assumptions to exclude positive energies below a fixed threshold. Construction and identification of nontrivial continuum fields remain separate issues.

## Checks

Run the [combined replay](scripts/check_wilson_invariant_return.py) from the repository.

~~~sh
python3 -B scripts/check_wilson_invariant_return.py
~~~

The two added diagnostics examine [periods, messages and tilted transfers](scripts/wilson_local_message_checks.py) with [counts](data/wilson_local_message_checks.json), and [reflections, projections and slow signals](scripts/wilson_midpoint_checks.py) with [counts](data/wilson_midpoint_checks.json). They include 128 change-of-measure identities, 2,240 model patches, 1,800 reflection steps and 284 product signal subspaces. Lean checks selected [finite sums and band inequalities](UnifiedTheory/Audit/WilsonFiniteBandEstimates.lean) and [deletion bounds](UnifiedTheory/Audit/WilsonSpatialDeletionBounds.lean). The [first](scripts/CheckWilsonFiniteBandEstimates.lean) and [second](scripts/CheckWilsonSpatialDeletionBounds.lean) axiom lists name the declarations. The complete replay checks seven records and 78 selected declarations, including the preceding invariant-sector work. These checks do not establish the analytical hypotheses, all the written arguments, or the missing dynamical estimate.

