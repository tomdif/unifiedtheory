# From ordered Wilson readings to invariant mass

1 January 2027, New York · [Lean files](external/yang_mills/ThreeReadings/) · [Replay](scripts/check_wilson_phase_transfer.py) · [Original three-reading argument](WILSON_THREE_READINGS.md)

**The mass gap is open.** The proof in the pinned October theory's Lean environment connects ordered lattice sums, character selection and the joint momentum spectrum. Its physical gap statements are conditional. The [replay](data/wilson_phase_transfer_lean_432.txt) checked **630 theorems** across 92 modules, including 30 general results ported for this check. Only `propext`, `Classical.choice`, and `Quot.sound` appeared in the transitive axiom audit. No uniform mass estimate along the four-dimensional Wilson trajectory has been proved.

The [fixed-pair follow-up](WILSON_FIXED_PAIR.md) proves positive-energy support for a given simple-group `Final` without a signal assumption. It also connects a numerical inequality on two ordinary Haar partitions to the physical gap, using the [proved finite gluing construction](WILSON_MARKED_CUT.md). The convergence of a common finite link quadrature and the passage to the actual retained periods are checked in the same replay.

The [Wilson rectangle argument](WILSON_RECT_PRESSURE.md) constructs the transfer matrices of the actual quadrature, proves decay of the Haar cube differences from one small rectangular loss, and carries the rate to the physical spectrum. [The new proof](WILSON_MARKED_CUT.md) supplies the marked cut for any family satisfying the cutoff law, allows a mesh-dependent rectangle and gives a separate three-cylinder sufficient condition. Both estimates remain open on the refining trajectory.

[The direct cylinder calculation](WILSON_CYLINDER_DIRECT.md) proves exponential bounds for ordinary Haar integrals at small bare coefficient. The [necessary lower bound](external/yang_mills/ThreeReadings/WilsonCrossFloor.lean) shows why the verified interval cannot be used cofinally for a simple group with a final record. The larger interval for the defining $SU(2)$ action and the [weakened-row calculation](WILSON_CYLINDER_REPEATS.md) are written arguments for review.

The [larger starting threshold](WILSON_PACE.md) allows loss below $0.052$ on a short clock of at least 12,800 ticks. The [finite computation](WILSON_ROW_CUTOFF.md) gives a rational sufficient test with an explicit error budget. The selection lemma and scalar margins are in the Lean replay. The derivation for the Wilson operators is a separate analytic calculation.

## What is being tested

Let $F$ be a reconstructed theory of type `YM.Spec.Final C f S`. Thus the Wilson family $C$, the common extraction $f$ and the unselected table $S$ are fixed throughout. In [WilsonLatticeSpectrum](external/yang_mills/ThreeReadings/WilsonLatticeSpectrum.lean) each index $w$ is one finite separated word in the positive time half-space. Translate it forward by $n/2$ in physical units. Concatenate the reflection of the translate with the translate itself. Evaluate this configuration by a normalized smooth test of radius $1/(j+1)$ in the full configuration space. Use zero until the support stays away from collisions.

The real part of the resulting finite lattice sum is $C_{w,u}(n)$. It is exactly the upstream `YM.Extraction.Order.smears` applied to the tokens of that pair. The index $u$ consists of the localization, period and mesh indices. [WilsonOrderedReadings](external/yang_mills/ThreeReadings/WilsonOrderedReadings.lean) proves the limit in this order.

1. Send the mesh spacing to zero on the retained sequence at fixed period and fixed test.
2. Send the physical period to infinity with the same test.
3. Shrink its radius to zero.

This avoids using pointwise generic convergence on a mirrored configuration. A mirrored point and its original generally have equal spatial coordinates. The stronger generic coordinate condition would exclude them. No diagonal interchange is used.

Write $T=E(1/2)$ for the unselected heat operator. For the word vector $v_w$, the limit is $C_w(n)=\|T^n v_w\|^2$. Put $D_{w,u}(n)=C_{w,u}(n)-C_{w,u}(n+1)$. The open input `Compare C f a` is the following statement for one $a>0$.

$$
 \forall w,N\quad \exists n\ge N\quad \forall\epsilon>0\quad
 \text{frequently in the ordered filter}\quad
 D_{w,u}(n+1)\le e^{-a}D_{w,u}(n)+\epsilon .
$$

The integer $n$ is fixed before the tolerance and regulator choices. The common rate cannot depend on the word. [comparison_iff](external/yang_mills/ThreeReadings/WilsonLatticeSpectrum.lean#L63) proves that this is **equivalent** to a contraction off the fixed space of $T^2$ in the *unselected* chamber. The proof uses symmetric contraction, the totality of individual word vectors, and convexity of the rescaled norm losses. Thus this condition already contains the difficult long-distance information. Testing a fixed finite time window is insufficient.

## Transfer to a physical phase

Let $q=e^{-a}$ and $L(v)=\|v\|^2-\|Tv\|^2$. The comparison yields $L(Tv)\le qL(v)$ on every unselected vector. The ground algebra has three compressed reflected squares $B_j$ corresponding to the same word shifted by $j/2$, for $j=0,1,2$. For each unselected ground vector $g$ their quadratic forms read $\|T^j U_wg\|^2$. Consequently

$$
 \operatorname{Re}\langle g,[qB_0-(1+q)B_1+B_2]g\rangle\ge0 .
$$

[CharacterTransfer](external/yang_mills/ThreeReadings/CharacterTransfer.lean) proves that a character preserves this half-plane condition by estimating the norm of $tI-B$ for large positive $t$. [WilsonPhaseTransfer](external/yang_mills/ThreeReadings/WilsonPhaseTransfer.lean) uses the upstream slab adjoint, concatenation and receiving-character equations to identify the three character values with the readings in the selected chamber. Translates of individual words remain individual words. Totality finishes the extension. This argument eliminates the auxiliary simultaneous approximation hypothesis in the earlier abstract route.

For a vector projected onto $0<E<a$ put $r=e^{-E}$. The integrand $(1-r)(r-q)$ is strictly positive on that band. The preceding inequality says its integral is nonpositive. [WilsonBand](external/yang_mills/ThreeReadings/WilsonBand.lean) and [WilsonPhaseSpectrum](external/yang_mills/ThreeReadings/WilsonPhaseSpectrum.lean) show that the projection vanishes using the phase's own joint spectral measure. This step allows any multiplicity at energy zero. The selected vacuum statement uses the upstream uniqueness evidence separately.

[WilsonMassExclusion](external/yang_mills/ThreeReadings/WilsonMassExclusion.lean) transfers this to the attached physical fields by equality of the characteristic functions of the diagonal momentum measures. For a nonzero point in the forward cone let $s=E^2-\|\mathbf p\|^2$. If $s<a^2$ and the spatial momentum is nonzero, boost along it with rapidity $\log(a/(E+\|\mathbf p\|))$ in the upstream convention. The new energy is

$$
 E'=\frac{a^2+s}{2a}\in(0,a).
$$

This includes the light cone. A nonzero rest point with $s<a^2$ is already in the forbidden band. Lorentz covariance therefore excludes all such momenta. [Gapped](external/yang_mills/ThreeReadings/WilsonReselect.lean#L37) records the open energy band, invariant-mass exclusion off the origin, and equality of the zero-energy space with the vacuum line.

## When only one phase is needed

[WilsonOnePhase](external/yang_mills/ThreeReadings/WilsonOnePhase.lean) proves a separate criterion using the original ground algebra. For each word let $D_w=qB_0-(1+q)B_1+B_2$. For every finite batch $A$ require simultaneous targets $c_w\in\mathbb C$ with $\operatorname{Re}c_w\ge0$ on the batch and a number $M>0$. Put

$$
 B=M I-\sum_{w\in A}(D_w-c_wI)^*(D_w-c_wI).
$$

The test asks that for every $0<t<M$ there be an odd $n$ with $\operatorname{Re}\langle\Omega_0,B^n\Omega_0\rangle>t^n$. Here $\Omega_0$ is the original ground-space vacuum. The targets and $M$ can depend on the batch.

The maximum character value of $B$ is at most $M$. The odd moments force the maximum to equal $M$, giving simultaneous equality on that batch. Compactness gives one character working for every word. Conversely, at a good character choose its own values as targets and choose $M$ above the maximum squared cost. Every neighborhood of that character has positive measure, which makes the moment test hold even if the character has zero individual weight.

[final_one_iff](external/yang_mills/ThreeReadings/WilsonFinalCore.lean) states the exact equivalence to existence of a phase with the desired contraction. The stronger unselected test implies this one. It can be important that the successful character need not be the originally designated one. The condition includes arbitrarily high powers and all finite batches. It is still unproved for Wilson.

## Finite bound with four insertions

This strengthens the [shorter-ring sufficient test](WILSON_THREE_TRANSFER_REVIEW.md#6-a-shorter-ring-test-requiring-only-polynomial-accuracy) at the [exact midpoint](WILSON_FIVE_PARTITION_FOLLOWUP.md#3-adjusting-the-short-difference-removes-the-drift-cost). The finite proof needs only a fixed four-insertion norm at the measurement period $P$. The growth or boundedness of this norm for actual Wilson marks is a separate question.

Let $x_i>0$ be a finite list of transfer eigenvalues for **one physical time unit**, $Z(s)=\sum_i x_i^s$, $t=2k\le P$ and $v=2P-t$. Use one common operator at every clock. Let $p_i,w_i,b_i$ be the **square roots** of $x_i^s/Z(s)$ at $s=P,t,v$ respectively. Put

$$
 f=\frac{Z(P)}{\sqrt{Z(t)Z(v)}},\qquad
 h=1-\frac{Z(t+1)}{\sqrt{Z(t)Z(t+2)}},\qquad
 y_i=x_i\sqrt{\frac{Z(t)}{Z(t+2)}}.
$$

[WilsonPartitions](external/yang_mills/ThreeReadings/WilsonPartitions.lean) checks $fp_j^2=w_j b_j$ and $\sum_j w_j^2(1-y_j)^2=2h$. For a marked slab matrix $F$ of width $W$ write $D_{jj}=p_j x_j^{-2W}$ and $K_{ij}=D_{jj}|F_{ij}|^2$. Then the reading is $\sum_{i,j}p_j K_{ij}(x_i/x_j)^n$. [WilsonFourth](external/yang_mills/ThreeReadings/WilsonFourth.lean) bounds the Euclidean norms of both marginals of $K$ by

$$
 B=\|DF^*F\|_{\mathrm{HS}},\qquad
 B^2=\frac{\operatorname{Tr}(Q^{P-4W}(F^*F)^2)}{Z(P)},\quad Q=\operatorname{diag}(x_i).
$$

The row bound follows by taking the diagonal of $FDF^*$ and using cyclicity of the trace. The column bound uses the diagonal of $DF^*F$. The point is that $K$ contains $p_j$ at the original measurement clock. The repeated mark stays at $P$, even when the two comparison clocks are widely separated.

For $0<q<1$, $r=x_i/x_j$ and $q<r<1$, let $z=r^n(1-r)(r-q)$. Then $z^2\le1-r\le |1-y_j|+|1-y_i|$. Also $w_j\le q^{-k}w_i$. For any $u>0$ the arithmetic-geometric mean inequality and the exact midpoint identity give

$$
 2ufp_j z \le u^2 f b_j+w_jz^2
 \le u^2 f b_j+w_j|1-y_j|+q^{-k}w_i|1-y_i|.
$$

Multiply by $K_{ij}$, sum and use Cauchy–Schwarz. [clock_bound](external/yang_mills/ThreeReadings/WilsonClock.lean) bounds the positive part of the signed sum by $uB$ whenever

$$
 (1+q^{-k})\sqrt{2h}\le u^2 f.
$$

The other ratios have a favorable sign. The finite theorem holds uniformly in $n$ and the size of the finite state set. If each of the three actual readings is fitted to tolerance $\delta$ and $uB\le\delta$, [finite_comparison](external/yang_mills/ThreeReadings/WilsonFive.lean) gives the signed comparison with error $5\delta$.

For example, suppose the matched finite approximations become arbitrarily accurate on the ordered witnesses, $B$ remains bounded and $t\to\infty$. An estimate $h/f^2\le e^{-at+o(t)}$ then drives $u$ to zero for every $q>e^{-a}$ below one. [WilsonInitial](external/yang_mills/ThreeReadings/WilsonInitial.lean) checks how to remove this loss in the rate. It only needs times $0,1,2$ for *every forward translate* of every word. An arbitrarily long time interval is encoded in the translates.

**Scope of the finite result.** For this five-clock criterion the formal inputs are finite positive lists, marked matrices and a fit to the three ordered readings. They can vary with the tolerance. The code does not identify them with the exact transfer spectrum of a compact-group lattice, which may have infinite rank. One must justify a simultaneous approximation, the four-insertion control and the normalized clock estimate. Absolute precision on the five separate partition values may be inadequate because $h$ is obtained by subtracting nearly equal quantities. No numerical experiment settles the required limit.

## Exact final statements and scope

[WilsonFinalGap](external/yang_mills/ThreeReadings/WilsonFinalGap.lean) imports the upstream theorem constructing a field realization at every character. Its inputs are matched through the *same* record $F$.

| Lean theorem | Analytic hypothesis for $a>0$ | Conclusion |
| --- | --- | --- |
| [pressure_gap](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) | `RectStarts` | One rectangular loss gives the row mass and an excitation for a simple group. |
| [flexible_gap](external/yang_mills/ThreeReadings/WilsonFlexibleGap.lean) | `FlexibleStarts` | A variable even clock gives a mass determined by its physical ceiling. |
| [pace_ratio_gap](external/yang_mills/ThreeReadings/WilsonPaceCylinder.lean) | $Z_l\ge0.9494Z_s^2$ with the [ordered ceilings](WILSON_PACE.md) | A positive mass floor and an excitation for a simple group. |
| [three_cylinder_gap](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean) | `ThreeCylinders C f a` | The lengths $P,P+2,P+4$ give the mass floor $a$ and an excitation for a simple group. |
| [designated_gap](external/yang_mills/ThreeReadings/WilsonFinalGap.lean#L24) | `Compare C f a` | The designated field system has the gap and vacuum property. |
| [initial_five_gap](external/yang_mills/ThreeReadings/WilsonFinalGap.lean#L37) | `InitialFive C f a` | The same conclusion follows from the five clocks and four insertions. |
| [one_phase_gap](external/yang_mills/ThreeReadings/WilsonFinalGap.lean#L44) | `OnePhase F a` | Some final theory on $C,f,S$ with the same field algebra has the gap and vacuum property. |
| [excited_phase](external/yang_mills/ThreeReadings/WilsonFinalGap.lean#L63) | `Compare C f a` and $C_w(0)>C_w(1)$ for one word | Some such theory also has finite positive-energy spectral support at or above $a$. |

[WilsonSignal](external/yang_mills/ThreeReadings/WilsonSignal.lean) takes the average of a strict heat loss across phases. Some character must retain positive loss. The upstream surjectivity theorem supplies a physical vector in that phase, and the Laplace identity forces its measure to have a nonzero support point. The later [nontriviality proof](external/yang_mills/ThreeReadings/WilsonNontrivial.lean) supplies strict loss for some word for each simple-group `Final`. Neither argument identifies a discrete particle.

The [last theorem](external/yang_mills/ThreeReadings/WilsonFinalGap.lean#L85) quantifies over the upstream simple gauge inputs. It is an implication. It requires a final record with the one-phase moment test for each such input. Proving that premise is the outstanding analytic goal. The spectral predicate concerns the vacuum and forbidden bands. The separate excitation theorem is explicit about what would certify a nonzero positive-energy spectrum. This replay does not recheck the full construction of a final record for each group or establish equivalence of its specification with every requirement of the Clay problem.

## Reproduction

The local [pins](external/yang_mills/pins.json) specify [the upstream source](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission), Lean 4.32.0 and mathlib commit `81a5d257c8e410db227a6665ed08f64fea08e997`. The general three-reading file stays in the main project's 4.28 environment. The audit makes a temporary 4.32 copy, changes the two continuous-linear-map lemma names and drops one redundant simplification. It leaves both projects' source files in place.

On a prepared checkout the command is

```sh
python3 -B scripts/check_wilson_phase_transfer.py
```

The default checkout root is `tmp/ym-20261028-upstream`. With another checkout use `--checkout /path/to/YM`. For a clean pinned checkout, prepare the Lean dependencies in `submissions/openai-20261028/submission` first.

```sh
lake build YM.EveryPhase.Vacuum YM.Spec.Closed YM.Fields.Spectrum YM.OS.Dynamics YM.Extraction.Limits Mathlib.Analysis.Calculus.BumpFunction.Normed Mathlib.LinearAlgebra.Matrix.Trace Mathlib.LinearAlgebra.Matrix.ConjTranspose Mathlib.Analysis.Matrix.Spectrum Mathlib.LinearAlgebra.Matrix.Reindex
lake build YM.Push.STRESS_FLUX.FreeTests YM.TraceExtension.WilsonTrace Mathlib.MeasureTheory.Function.SimpleFuncDense Mathlib.MeasureTheory.Group.Prod Mathlib.MeasureTheory.Integral.DominatedConvergence Mathlib.Topology.Metrizable.Urysohn Mathlib.Data.Nat.Log Mathlib.Analysis.SpecialFunctions.Log.Basic
lake build YM.Euclid.Test YM.Space.Orthogonal Mathlib.Analysis.Calculus.BumpFunction.InnerProduct Mathlib.MeasureTheory.Integral.Pi Mathlib.Data.List.OfFn
```

The [auditor](scripts/check_wilson_phase_transfer.py) checks the checkout revisions and Lean version. It reuses upstream dependency objects, recompiles the local modules in a fresh directory with warnings as errors, and inspects the transitive axioms of every named theorem. The saved replay was run in two stages of 83 and 9 modules. Source identity was checked across stages, followed by one [joint dependency audit](data/wilson_phase_transfer_axioms_432.txt) importing all 92 modules. The current script runs all 92 in one pass. A clean result for the local implications leaves their displayed hypotheses in force.
