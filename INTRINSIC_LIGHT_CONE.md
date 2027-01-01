# Can a causal order grow its own light cones?

18 December 2026 · UnifiedTheory · [Derivations and limits](INTRINSIC_LIGHT_CONE_PROOFS.md) · [Lean module](UnifiedTheory/Audit/IntrinsicLightCone.lean)

**The strongest result is a constructive one.** Given the strict causal order of a sufficiently dense, uniformly sampled static round slab, we can recover a spatial frame up to rotation and reflection, draw new events, and attach their pasts without changing any old comparison. For this reference model the fraction of wrong comparisons under a geometric coupling goes to zero. The finite repair that guarantees transitivity is proved in Lean. The continuum argument is on paper.

**The strongest negative result is just as useful.** A local requirement that a past narrow toward one point passed all three large reference controls. It eliminated every competitor in the previous finite obstruction. Appending a genuine cone to each competing cut defeats it again, with the same $2^{-385064}$ probability ceiling for a specified family under the modified harmonic law.

These results separate two questions. The first asks whether we can continue a geometric order from the relations alone. The second asks why such an order should arise in the first place. We have an answer to the first in a restricted class of spacetimes. The second remains open.

## 1 · What the generator sees

The input is a shuffled Boolean matrix $P_{ij}=1$ if event $j$ strictly precedes event $i$. The generator receives no embedding, chronological labels, radius, duration, future masks or preferred coordinate axes. It assumes a static homogeneous spatial metric, uniform sampling, an interval of time and a family of possible geometries. All lengths are in units of the chosen spatial radius and light speed is one.

1. **Estimate time.** Rank the vertices by the number of ancestors minus the number of descendants. Convert tied ranks to fractional midranks. In a homogeneous slab the expected difference increases strictly with time.
2. **Find spatial directions.** For each difference in estimated time rank, estimate the probability that two vertices are comparable. Fit a nondecreasing curve, then subtract that probability from the symmetric comparability matrix. In the round model the leading eigenvectors of this residual are spatial coordinates times one common time-dependent factor. Normalizing each row removes the factor.
3. **Identify the spatial model.** Estimate the size of the leading eigenvalue cluster. Within a family of round spheres a cluster of size $d$ corresponds to $S^{d-1}$. This identification can fail across families. Section 4 tests a specific ambiguity. Calibrate the elapsed time from the fraction of comparable pairs.
4. **Draw a new event.** Choose its spatial location uniformly in the reconstructed space. Advance the clock at the inferred sampling rate. A vertex belongs to its proposed past if there has been enough time for light to cross the reconstructed distance.
5. **Make the past legal.** Choose the downward-closed set that changes the fewest memberships. Resolve a tie by taking the smallest minimizing set under inclusion. This is unique. The repair respects nesting, so a whole block of new events can be joined to the old order without any transitivity violation.

The move that changes the dynamics is step 4. Probability comes from the measure of possible **locations**. If many locations give the same unlabeled child, their probabilities add before any amplitudes are assigned. The old rule weighted every acceptable precursor through a harmonic kernel. A screen alone leaves that competition in place.

For a fixed clock and fixed reconstructed $S^3$, each old event imposes one affine inequality on the new unit vector in $\mathbb R^4$, or a constant answer. At $n=65536$ the number of positive-measure membership patterns is at most

$$
 \sum_{j=0}^4 {n\choose j} = 768590882125070337 < 2^{60}.
$$

This bound holds for one birth conditional on the reconstructed state. Deterministic repair and merging equivalent children can only reduce it. The previous family contained $2^{3600}$ distinct weak competitors at one birth. The polynomial bound says nothing by itself about which allowed children receive most of the mass.

## 2 · Hidden coordinates and independently drawn futures

Each row averages five new seeds with a unit $S^3$ and duration $T=2.1$. Each run added half as many events as the seed contained. The 4,096-event runs therefore generated 2,048 new events apiece. Every generated extension was checked for transitivity using all two-step paths ending at a new event. There were zero violations.

| Seed events | Mean angular error | Wrong old–new pairs | Matched shuffle | Wrong new–new pairs |
|---:|---:|---:|---:|---:|
| 512 | 6.80° | 3.439% | 27.509% | 0.292% |
| 1,024 | 5.12° | 2.528% | 28.062% | 0.147% |
| 2,048 | 3.35° | 1.744% | 28.464% | 0.131% |
| 4,096 | 2.49° | 1.299% | 28.890% | 0.098% |

**What is being scored.** Only after generation, align the reconstructed frame to the known seed by orthogonal least squares. In the reference continuation use the same randomly drawn directions after that rotation, with independent sorted uniform arrival times. This is a coupling test of cone shape. No one is guessing where an independent random event will land. For the control, shuffle old vertices within 32 estimated time strata, preserving every generated past size and its count in every stratum. This control is a prediction baseline and need not itself be a legal extension.

The five largest runs had old–new errors of 1.239% to 1.418%. Their average precision and recall were 98.80% and 98.61%. Repair mattered even at this density. Of 10,240 proposed pasts, 8,467 needed some change, yet only 0.0566% of old–new memberships changed.

**Independent test.** For random distinct old pairs $(i,j)$ estimate the chance that a fresh event sees both. Compare the vector of these probabilities to an independently drawn reference block. This uses no spatial alignment and shares no new directions. The values below are root mean square errors in percentage points, averaged over seeds. A second independent reference block shows the scale of sampling fluctuations. The generated clock uses quantiles, so it has different sampling variance.

| Seed events | Generated vs reference | Reference vs reference | Matched shuffle vs reference |
|---:|---:|---:|---:|
| 512 | 3.85 | 3.40 | 6.66 |
| 1,024 | 3.01 | 2.72 | 6.09 |
| 2,048 | 1.92 | 1.54 | 5.62 |
| 4,096 | 1.45 | 1.07 | 5.51 |

The independently drawn test still shows a residual error above the reference comparison. These are five-run summaries. Millions of pairs inside one order are correlated and cannot be treated as independent replicates.

[Generator and evaluation](scripts/intrinsic_light_cone.py) · [Raw results](data/intrinsic_light_cone.json)

## 3 · Can the order carry the geometry through another generation?

After every block, discard the fitted chart, permute the entire extended order and fit again. The scorer keeps a parallel reference history that never enters the next fit. Starting at $T=1.5$, each of three blocks adds half the original seed size. The fitted spans are 1.5, 2.25 and 3.0. The last block ends at 3.75, beyond $\pi$, where the forward distance test handles saturation. We never fit a seed longer than $\pi$.

| Original size | Block 1 error | Block 2 error | Block 3 error | Final size | Final error over all pairs |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 3.420% | 2.987% | 1.770% | 2,560 | 1.839% |
| 2,048 | 2.301% | 1.953% | 1.164% | 5,120 | 1.214% |

All ten trials recovered four directions on each fit. Block errors use only cross pairs at that step. Whole-order error includes the original exact seed. Longer time intervals make more pairs trivially comparable, so the decline in block error on its own is weak evidence. The central result is that discarding the chart did not cause a collapse in these three steps.

[Reconstruction after relabeling](scripts/intrinsic_cone_refit.py) · [Raw results](data/intrinsic_cone_refit.json)

## 4 · Six directions can mean three dimensions or five

On unit spheres with spatial dimensions one through five, the leading cluster identified the correct ambient dimension in 25 of 25 trials at $T=2.1$ and 2,048 events. Short slabs give a real failure mode. At $T=0.7$ and $1.05$ all ten $S^3$ trials returned unresolved. At $T=1.5$ and $2.7$ all ten succeeded.

A more serious ambiguity is exact in the continuum. A round five-sphere has six linear coordinate functions. A cubic flat three-torus has six first Fourier modes, a sine and cosine per circular direction. Both give six leading directions. We matched the population fraction of comparable pairs at $27/(60\pi^2)$ by choosing $T=3$ on the torus and $T\approx1.627$ on the sphere. The scalar density and leading multiplicity therefore agree.

**What separates them is multiplication of the recovered functions.** On the torus, in a suitable orthogonal basis, the normalized coordinates satisfy

$$
 w_1^2+w_2^2=w_3^2+w_4^2=w_5^2+w_6^2=1/3 .
$$

This gives two independent homogeneous quadratic equations. On the round sphere no nonzero homogeneous quadratic vanishes everywhere. We can find the number of such equations without knowing the axes. In the torus case, diagonalizing a generic linear combination of the two weakest forms recovers the three planes. Each plane gives an angle. This directly supplies the distances for the next birth.

| Seed events per trial | Correct sphere fits | Correct torus fits | Unresolved | Wrong labels | Sphere cross error | Torus cross error |
|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 5/5 | 1/5 | 4 | 0 | 4.280% | 4.015%* |
| 2,048 | 5/5 | 5/5 | 0 | 0 | 2.909% | 2.972% |
| 4,096 | 5/5 | 5/5 | 0 | 0 | 2.141% | 2.019% |

*The first torus error is for the single resolved trial. At 4,096 events the second-smallest scaled quadratic eigenvalue was at most 0.044 on every torus, while the smallest was at least 0.839 on every sphere. The cutoff was 0.4. This is a test between two specified families, with thresholds explored on separate pilot seeds. Arbitrary manifolds may share these low-order features.*

[Identification and periodic generator](scripts/intrinsic_cone_topology.py) · [Raw results](data/intrinsic_cone_topology.json)

## 5 · Where a tiny global error hides a large causal failure

Plant two antipodal events at times 0.4 and 1.7 in the round $T=2.1$ slab. They are too far apart for a signal. Insert one directed link between them and close under transitivity. This produces a legitimate partial order with an artificial shortcut. Fit the modified order from scratch and score each actual relation $i\prec j$ by

$$
 E_{ij}=d(\widehat w_i,\widehat w_j)-(\widehat t_j-\widehat t_i).
$$

A positive score measures how much faster the relation is than the fitted cone allows. The planted link had the largest score in **20 of 20** trials spanning 512 to 4,096 events. Its smallest score was 1.588. The largest score in any corresponding unmodified control was 0.366. At a cutoff of 0.5, 117 of the 118 inserted relations including transitive consequences were flagged. No original relation was flagged. At 4,096 events just 9 to 20 of 8,386,560 pairs had changed per run.

These are deliberately long shortcuts. Shorter links, broad changes in the metric, nonuniform sampling and failures of the inferred clock can give different behavior. A large residual is evidence against this fitted static model. It supplies no unique diagnosis of a topology change or an exotic smooth structure.

[Shortcut experiment](scripts/intrinsic_cone_relay.py) · [Raw results](data/intrinsic_cone_relay.json)

### Separating expansion from a shortcut

The static model failed an important control. If a universe expands, uniform sampling in physical four-volume puts more events in later intervals of conformal time. Treating equal counts as equal light-travel times can manufacture apparent shortcuts. In our [torus wave work](INTRINSIC_TORUS_WAVE_CLOCK.md), proper volume already acts as a clock. This experiment distinguishes a volume clock from the clock in a light-cone inequality. The geometries in the two experiments are different.

For this test only, assume round three-sphere slices and a spatially uniform scale factor. Group the order by time rank. For widely separated groups invert the measured fraction of comparable pairs to estimate how much conformal time separates them. Fit one clock to all those differences. The reconstruction receives neither the expansion function nor its endpoints.

| End scale / start scale | Effective late / early scale, true | Recovered | Mean time error, static | Mean time error, fitted | False flags, static | False flags, fitted |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1.000 | 1.004 | 0.0147 | 0.0137 | 0 | 0 |
| 1.5 | 1.152 | 1.159 | 0.0999 | 0.0144 | 324 | 0 |
| 2 | 1.217 | 1.225 | 0.1367 | 0.0159 | 75,981 | 0 |
| 2/3 | 0.868 | 0.871 | 0.0968 | 0.0148 | 373 | 0 |

Five 4,096-event controls per row, using the same five random seeds across scenarios. Errors are centered mean absolute errors in conformal time. Flags are totals using the earlier 0.5 cutoff. The recovered scale ratio compares two equal-volume interior windows. It is distinct from the endpoint ratio used to generate the scenario.

In the 20 paired runs with a planted shortcut, the fitted clock flagged **all 259 inserted relations and zero original ones**. This includes the transitive consequences. These are a separate set of trials from the 117/118 result above. The strongest lesson is that inferring the clock changes which features of the order count as anomalies.

There is an exact ambiguity. A varying sampling density can mimic the expansion signal. A physical expansion interpretation requires an independent reason for uniform sampling per proper four-volume. The experiment reconstructs a clock within the observed slab. Predicting its future evolution requires a dynamical law.

[Expansion and contraction test](scripts/intrinsic_cone_expansion.py) · [Raw results](data/intrinsic_cone_expansion.json)

## 6 · Why adding a tip test to the old law failed

Let $D$ be a proposed past at parent size $n$ and write $k=|D|$. Above a logarithmic cutoff, require an event $z\in D$ that already has at least $k/8$ strict ancestors. A point near the tip of a true cone should see a substantial fraction of that cone. This condition can be read entirely from the order.

The screen accepted every chronological birth in three 65,536-event controls, including all 72,307 large enough to activate it. The analytic upper bound on any false rejection in one idealized independent round control is $2.941\times10^{-7}$. It rejected the large competing cut and all $2^{3600}$ choices in the old construction in each control.

**Attack.** Attach a real event and its ancestors to each competing cut. Use a slightly smaller base for the weak choices, keeping 3,600 independently recognizable toggles outside the attachment. The new point certifies the tip condition while leaving thousands of free choices. The attached large cut still wins the harmonic competition.

| Control seed | Large real pasts tested | Eligible attachments | Fewest remaining distinct toggles | Largest weak past used |
|---:|---:|---:|---:|---:|
| 20261218 | 24,177 | 4,281 | 3,693 | 18,267 |
| 20261219 | 24,020 | 4,150 | 3,710 | 18,296 |
| 20261220 | 24,110 | 4,253 | 3,694 | 18,295 |

More than 1,966 attachments work in every control. At least one must be present throughout the final 1,966 births, in every natural labeling. The [finite argument](INTRINSIC_LIGHT_CONE_PROOFS.md) bounds the modified harmonic law's total probability of the specified family containing these controls by $2^{-385064}$. The bound covers this finite family only. The new location-based generator has a different probability law.

[Screen](scripts/intrinsic_cone_screen.py) · [Screen data](data/intrinsic_cone_screen.json) · [Attack](scripts/intrinsic_cone_graft.py) · [Attack data](data/intrinsic_cone_graft.json)

## 7 · Consequences for the unified theory

The [four-dimensional verification](https://math.mit.edu/~drew/exotic4sphere/) concerns manifolds with the same topology and different smooth structures. In the [earlier clock analysis](SMOOTH_SECTORS.md) we used an additional handle obstruction to pose the problem of two histories with the same spatial boundaries. Today's result sharpens what the model can actually test.

* **A regular sector now has a constructive continuation.** A sufficiently informative order can carry the spatial frame needed to generate its own next cones. The cone probabilities can be lifted to normalized complex amplitudes. This does not fix a phase law or derive quantum interference.
* **Dimension and topology need separate checks.** Even equal leading multiplicities and equal causal density can hide different spatial dimensions. Quadratic relations among the retrieved functions distinguish the two test families. They are a useful additional observable for the existing simulations.
* **Smoothness remains a different question.** The round and torus controls have different spatial topology. Neither is an exotic four-manifold. A regular static continuation assumes a product structure. It cannot by itself compute an amplitude for a history forced through a critical level.

The next discrimination experiment should give a regular, spatially inhomogeneous geometry and a model with a genuine causal discontinuity the same boundary data. Fit the regular part without the transition region, then measure the size, persistence and spatial pattern of the residuals there. A clock or expansion error must be allowed to explain the data before interpreting an anomaly as evidence for a change in causal structure.

## 8 · Verification boundary

The [technical companion](INTRINSIC_LIGHT_CONE_PROOFS.md) contains the population spectral argument, finite repair, sampling limit, error stability, sensitivity of the shortcut test and the counterexample to the harmonic patch. The statistical and geometric arguments are mathematical derivations for the stated models. They have not been checked by Lean. The programs are seeded floating-point experiments. Their reported rates are descriptive.

[Lean source](UnifiedTheory/Audit/IntrinsicLightCone.lean) · [Axiom checks](scripts/CheckIntrinsicLightCone.lean) · [Previous typicality attack](CAUSAL_SMOOTH_TYPICALITY.md) · [Original selection law](CAUSAL_SMOOTH_SELECTION.md)
