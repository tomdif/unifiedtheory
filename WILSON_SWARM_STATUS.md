# Yang–Mills proof swarm

Updated 1 January 2027, New York · [Progress and earlier approaches](WILSON_MASS_GAP_PROGRESS.md)

**Open.** The main extraction is for the periodic four-dimensional $SU(2)$ Wilson model. Some finite estimates apply more generally. There is no verified construction and positive mass gap for the full problem. The [local workers](wilson_swarm/STATUS.md) take consecutive research passes with no scheduled wait. See the [controls](wilson_swarm/README.md) and [reports](wilson_swarm/results/). The six-hour schedule is paused. Each pass should try a substantive missing estimate, independently review a delicate step and record any counterexample or failed approach.

## Current analytic targets

[The common slab is proved](WILSON_MARKED_CUT.md) for all fixed finite moment windows. For the same bare coupling at each measurement, seek a crossing of the rectangle threshold before a fixed physical duration, or an exponential bound on the [three-cylinder residual at lengths $P,P+2,P+4$](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean). The [flexible clock lower bound](external/yang_mills/ThreeReadings/WilsonFlexibleFloor.lean) excludes crossings at arbitrarily short physical times for a simple group with a final record. The [change in error density under doubling](WILSON_RECT_FLOW_AUDIT.md) and the [distance between cut distributions](WILSON_HANKEL_CYLINDERS.md) are two ways to attack the remaining estimates.

For the cylinder test keep spatial sides $P$ in physical units, and exactly the measurement coefficient and mesh on all three cylinders. A concrete target for some $a>0$ and every $0<E<a$ is
$$
 Z(P+2)^2 \ge (1-e^{-EP}) Z(P) Z(P+4)
$$
at arbitrarily late retained periods and then arbitrarily late meshes there. The left side is bounded **above** by $Z(P)Z(P+4)$ by Cauchy–Schwarz. The lower estimate must control how close that inequality is to equality. Larger positive integer offsets cannot lower the residual. A direct route is to bound the squared distance between the two normalized square roots of the opposite-cut densities for $P$ and $P+4$ on the same spatial torus. The affinity is $Z(P+2)/\sqrt{Z(P)Z(P+4)}$. This density identity is in the [analytic calculation](WILSON_HANKEL_CYLINDERS.md#2-what-the-matrix-measures). The partition criterion itself is [verified in Lean](external/yang_mills/ThreeReadings/WilsonCylinderOffsets.lean).

## Direct estimates and the remaining response

[WilsonCylinderDirect](external/yang_mills/ThreeReadings/WilsonCylinderDirect.lean) proves both the finite implication from the rectangle to every offset and actual exponential estimates at small $|\beta|$. [WilsonCrossFloor](external/yang_mills/ThreeReadings/WilsonCrossFloor.lean) excludes that interval eventually in the target setting. [The analytic calculation](WILSON_CYLINDER_DIRECT.md) uses [a one-link bound](WILSON_CYLINDER_SITE.md) to reach $7/40$ at fixed coupling. The [corner obstruction](WILSON_BLOCK_DOBRUSHIN.md) concerns worst-case whole-block resampling.

At growing coefficient, [the repeated rows](WILSON_CYLINDER_REPEATS.md#3-exact-response-going-back-to-the-physical-action) give an explicit signed integral to bound. Spatial faces, a complete temporal orientation and all unmodified ticks retain the original coefficient. Seek a one-sided exponential upper bound in physical period for the **total signed response** in (3). A nonzero spectral point supplies a lower bound that survives mesh refinement at fixed large period. A proof based only on the fraction of changed faces would miss this constraint. Compare [one marked row](WILSON_CYLINDER_ROW.md), [the redraw variance](WILSON_CYLINDER_WARD.md), [local reflected faces](WILSON_CYLINDER_UPSTREAM.md) and [the label recovery obstruction](WILSON_CYLINDER_SWAP.md). These notes are analytic drafts.

## One rectangle and one cube

At fixed bare coefficient let $F$ be the log Haar partition in physical units. The [new pressure proof](WILSON_RECT_PRESSURE.md) checks $0\le L_R\le\Delta_R$ where $L_R=2F(4R,4R,4R,2R)-F(4R,4R,4R,4R)$. A strict bound $L_R<16/700$ forces exponential decay of all larger dyadic cube differences. The same cofinal bound along the refining family would imply the original mass floor, given the upstream record. The [reference comparison](WILSON_REFERENCE_PAIR_AUDIT.md) and [interior slab](WILSON_INTERIOR_SLAB_AUDIT.md) calculations identify separate outstanding estimates.

## Conditional gap for the upstream physical fields

The [larger rectangle test](WILSON_PACE.md) takes $Z_l/Z_s^2\ge0.9494$ at suitable retained clocks of bounded physical duration. [Finite error estimates](WILSON_ROW_CUTOFF.md) give a rational sufficient test, and [four root holonomies](WILSON_ROW_HOLONOMY.md) exclude fixed clocks as the bare coefficient diverges. The [eight-sector estimate](WILSON_TWISTED_CLOCK.md) proposes a larger excluded range. Its necessary twist test can also reject a proposed clock at any coefficient. The [weak row](WILSON_ROW_WEAK.md) and [forest interpolation](WILSON_ROW_UPPER.md) cover different ends of different coefficient paths. The [continuum record estimate](WILSON_CONTINUUM_RESPONSE.md) still needs an exponential bound on a singular-value comparison. These three calculations are research drafts.

The [joint Lean replay](WILSON_PHASE_TRANSFER.md) checked 630 theorems across 92 modules in the pinned 4.32 environment. It connects ordered lattice readings to the Wightman momentum measure, including a test for existence of one gapped phase. The unproved inputs are alternatives. Establish the common signed comparison, supply the [five-clock estimates](WILSON_PHASE_TRANSFER.md#finite-bound-with-four-insertions), or verify the [one-phase moments](WILSON_PHASE_TRANSFER.md#when-only-one-phase-is-needed). The [wall-record](WILSON_FIVE_PARTITION_FOLLOWUP.md) and [nonzero momentum](WILSON_MOMENTUM_FOLLOWUP.md) calculations are separate analytic drafts.

The [fixed-pair route](WILSON_FIXED_PAIR.md) gives a target at one fixed physical side $2R$. Look for arbitrarily late retained periods and, there, arbitrarily late retained meshes with $16\log Z(2R)-\log Z(4R)<16/700$. Both partitions must use exactly the coefficient of the measurement. Keep the field-independent terms and the final coarse partition in any renormalization comparison. [The scalar audit](WILSON_BOX_UV_AUDIT.md) identifies the missing term. A nonzero spectral point forbids decay to zero by refining at fixed $R$. The objective is to find a sufficiently small value at some fixed size. [WilsonAutomaticCut](external/yang_mills/ThreeReadings/WilsonAutomaticCut.lean) supplies the windows and common local insertion identities.

## Three readings on a fixed extraction

[Thirty Lean results](WILSON_THREE_READINGS.md) give a criterion using three uncentered readings per comparison. The main analytic target is a common factor below one for successive differences at arbitrarily late fixed physical times on a total family. In a thermal transfer expansion, only ratios strictly between the proposed factor and one give positive contributions to the signed defect. The actual Wilson estimate remains open.

## Reflected measurements and improved cube estimates

The [reflected reconstruction](WILSON_REFLECTED_EXTENSION.md) now links two one-sided thermal comparisons per label to a spectral gap. At the earlier $1/1500$ cube threshold, [the directional estimate](UnifiedTheory/Clay/YangMills/WilsonImprovedCube.lean#L213) improves the conditional rate more than eightfold. Lean checked all 130 theorems in the six-module replay. The [second moment obstruction](UnifiedTheory/Clay/YangMills/WilsonPhysicalSecondMoment.lean#L194) is why the new route allows renormalization within each half. The required compatibility, transfer estimates, surviving signal and continuum identification remain open. The [neutral covariance argument](WILSON_NEUTRAL_CLOCK_REVIEW.md) is a separate written calculation.

## Thermal estimates and the OS Hamiltonian in Lean

The [cube and thermal proof](WILSON_THERMAL_OS_GAP.md) now gives a conditional spectral interval, a unique vacuum and a finite positive spectral value. The [main Lean theorem](UnifiedTheory/Clay/YangMills/WilsonThermalCubeGap.lean#L535) quantifies over the project's renormalized Wilson sequence. The [replay](scripts/check_wilson_thermal_os_gap.py) checked 29 thermal theorems, 30 cube theorems and the 6 earlier doubling theorems under the standard axiom checks. For a fixed physical upper length $R$, the key inequality is $\log Z(N)-\log Z(2N)/16\le1/1500$ at sufficiently late cutoffs. The numerical test, transfer representation for the Wilson law, marked estimates, surviving signal, seminorm bounds and field identification remain to be established. The formal target uses the local Schwartz reconstruction.

## Prediction from one spatial link on the ordinary Wilson ring

The [conditional sweep calculation](WILSON_DYNAMICS_SPECTRUM.md#9-a-single-raw-link-after-two-random-waiting-times) uses a time period of $N$ ticks and spatial side $2N$ at the actual Wilson coefficient. Observe a noisy time-zero slice $O_s=\sqrt{s}X_0+G$. Follow one original unit quaternion link $U$ at time zero through a conditional redraw of the even cuts and then two independent geometric numbers of odd-even redraws, keeping $O_s$ fixed. Write $U'$ for the final value and $U''$ for an independent draw given only $O_s$. Then
$$
 C_N(s)=\mathbb E[U\cdot(U'-U'')]\ge0,\qquad
 \log\operatorname{Tr}Q^N\le12N^3\int_0^\infty C_N(s)\,ds .
$$
**Missing estimate.** A limsup of $0.01114$ for $N^3\int C_N(s)\,ds$ at a bounded physical test size would activate the [finite corner theorem](WILSON_COUPLED_CORNERS.md#1-result), subject to its separate extraction and continuum hypotheses. Section 8 controls two end intervals. There is no sufficient upper bound on the remainder.

The [pinned version](WILSON_DYNAMICS_STRIPS.md) separates the three winding holonomies. The homogeneous Gaussian version bounds the integral of the entire one-link spectral weight uniformly along the logarithmic trajectory. It needs the part surviving long conditional sweeps. The [critical coefficient calculation](WILSON_DYNAMICS_SPECTRUM.md#7-a-larger-allowance-at-the-same-critical-exponent) gives a second sufficient test on that part.

* The [spatial staple construction](WILSON_DYNAMICS_MASK.md) hides a positive density of old links at a crossing with no new link values revealed. The missing positions are themselves information. Almost all positions are redrawn after order $D$ rounds, but a cumulative score loss remains unproved.
* The [discrete recording](WILSON_DYNAMICS_CODE.md) gives exact separation at a crossing with an exponential code length tail. Its trace and translation comparisons leave the correlation of two records open.
* The [time filter tradeoff](WILSON_DYNAMICS_FILTER.md) reaches $C e^{-c t/\log t}$ at a response loss $e^{-C_u t/\log^2t}$ for each fixed band above $u>0$. The two-dimensional comparison shows the limitation of these filters on a different Wilson trajectory.
* The [reverse history calculation](WILSON_DYNAMICS_HISTORY.md) proposes a bound on an earlier trace at fixed physical size. Its one-step entropy premise has not been verified.

## What time-separated measurements prove

The [time-circle argument](WILSON_ALIGNMENT_TIME.md) gives a finite mutual information bound uniform in the mesh, coupling and volume for signs formed from temporal differences. The [interpolation argument](WILSON_ALIGNMENT_FILTER.md) strengthens it while retaining every fixed positive energy band. In each of $n$ pairs read a reflected slot and an unreflected slot separated by physical time $t$. Keep at least the same free separation between pairs. The two observers take one private sign each per pair. For the indicated time offsets the finite result and the conditional spectral lower bound give
$$
         c_{u,a} e^{-2at}
           \le \frac{I(U,V)}{2n}
           \le C e^{-c\sqrt t} .
$$
Only the lower bound needs the [positive band](WILSON_ALIGNMENT_TIME.md#4-what-would-force-a-mass-gap) in $[u,a)$ with $u>0$. If such a band is available for each $a>m$ on the stated reconstruction, replacing the upper side by $C_a e^{-\gamma t}$ with a common $\gamma>0$ on the ordered witnesses gives $m\ge\gamma/2$. **The exponential upper bound is missing.**

The [two-state obstruction](WILSON_ALIGNMENT_FILTER.md#4-a-limit-of-bounded-temporal-filters) proves that no choice of bounded linear temporal filters retaining a fixed energy can give the stronger rate uniformly over positive transfers. The examples vary the transfer with $t$. This excludes one strategy for the upper bound and leaves open arguments using the actual four-dimensional Wilson dynamics. The time slots differ from the spatial arrays below. The new analytic arguments are drafts for review.

## Binary measurements after erasing spatial alignment

The [binary measurement proof](WILSON_ALIGNMENT_MATCH.md) offers an alternative to the two trace and alignment estimates below. Use the ordinary Wilson cube with the actual coefficient, under the stated [bounded detector and reconstruction hypotheses](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows). At physical gap $t\sim(\alpha/2)\log P$ take two reflected windows. Translate the second by an unknown uniformly random **fine** displacement. Take one sign per integer site in each of two perpendicular spatial planes, with the detector as conditional mean and independent private coins. Each string has $P^2$ bits for any mesh denominator. For their mutual information $I$ in nats the implication is
$$
                       I\le P^{1-\delta+o(1)}
                    \quad\Longrightarrow\quad m\ge\delta/\alpha
$$
on the required joint witnesses, for the indicated detector family and $0<\delta\le1$. A pair of stacks of planes with $O(P^{5/2})$ bits per window improves this implication to $2\delta/\alpha$ under the same size bound on their information. A $3/2$ moment bound on log likelihood for full integer grids gives $3\delta/\alpha$.

The proof controls accidental matches for independent records uniformly in the spacing. A match after random rounding of the shift retains a fixed share of the spectral band. **Missing Wilson bound.** Control the information that actually remains between the two arrays after the relative shift has been erased. The number of bits by itself gives no such saving. In particular one cannot charge only the information that was erased.

Four complementary results address the pressure route.

* The [one-sided cap](WILSON_ALIGNMENT_TRACE.md) increases the admissible information about the displacement on the long cube by a factor of $P$ in the exponent, taking a lag before the midpoint and testing exact zero momentum on the short ring.
* The [thermal energy proof](WILSON_ALIGNMENT_GAIN.md) subtracts two relative entropies from the displacement and trace cost. Its [counterexample](WILSON_ALIGNMENT_GAIN.md#5-why-subtracting-all-persistent-alignment-would-be-unsafe) rules out using only a difference of two alignment informations under general transfer assumptions.
* The [one-axis comparison](WILSON_ALIGNMENT_BOUND.md) reduces the opposite-slice alignment test to predicting bits of a short displacement. It bounds both ends of a Gaussian observation integral. The middle remains uncontrolled.
* The [wall comparison](WILSON_ALIGNMENT_WALL.md) permits removing low-information labels and a small fraction of singular directions before testing the residual correlations. No sufficient upper bound on the residual has been proved.

## An exact momentum and a positive integral

The [fine momentum proof](WILSON_WINDOW_FINE.md#7-only-a-share-of-the-detected-signal-is-needed) uses one absolute momentum label $v$, for example $(1,0,0)$, with no other labels in its trace. Work on the stated ordered $SU(2)$ hierarchy with the [bounded detector and reconstruction assumptions](WILSON_WINDOW_QUANTILE.md#2-detector-and-independent-windows). Let $P$ be the physical period, $s\sim\alpha\log P$, $\alpha>0$, $0<\delta\le1$. Use the Perron-normalized trace $z_v(s)$ at this label. In a two-window measurement let $\lambda$ denote the positive measure obtained by averaging the **exterior** gap kernel over spatial translations and dividing by the ordinary partition. It has mass $z_0(P)/Z$, possibly much smaller than one. Let $X$ be the average of the products of corresponding detector readings in the two windows. At the delays and thresholds of §7, a sufficient pair of estimates is
$$
    \log(1+z_v(s))\le P^{1-\delta+o(1)},\qquad
    -\log\lambda(|X|\ge d_0/2)\le P^{1-\delta+o(1)}
    \quad\Longrightarrow\quad m\ge3\delta/\alpha .
$$
The bounds must hold together at arbitrarily large retained periods with arbitrarily late full meshes there. The positive integral can be bounded below if a list of $N$ source labels with $\log N\le P^{1-\delta+o(1)}$ carries even a fixed positive share of the detector's low-energy weight. The rest of the thermal distribution may be spread over arbitrarily many labels. At $\delta=1/2$ both $1+z_v(s)$ and $N$ may grow as $\exp(P^{1/2+o(1)})$ while giving $m\ge3/(2\alpha)$. **Both estimates remain open for Wilson.** The [finite checks](scripts/check_wilson_window_fine.py) and [Lean implications](UnifiedTheory/Audit/WilsonWindowFine.lean) have narrower scope.

The [opposite-slice comparison](WILSON_WINDOW_FINE.md#8-a-test-on-the-ordinary-cube-that-needs-no-detector-data) supplies the positive integral from a detector-independent estimate. Compare the ordinary joint density $f$ of two opposite time slices to $\bar f$ after a uniform random spatial translation of the second slice. It is enough that $\log(f/\bar f)\le P^{1-\delta+o(1)}$ with ordinary probability tending to one. Equation (18) gives the converse obstruction if $m=0$ and the sector trace is small. It requires large likelihood ratios with probability bounded away from zero. This argument leaves open how much relative spatial alignment survives at physical distance on the Wilson trajectory.

The [zero momentum argument](WILSON_WINDOW_QUANTILE.md) can use an energy quantile instead. The [congruence class test](WILSON_WINDOW_SECTOR.md) removes the second estimate by including labels separated by multiples of $PM$ for a suitable divisor $M$ of the mesh denominator. The [sparse wall comparison](WILSON_WINDOW_WALL.md) tests a bounded correlation of two records at one momentum **difference**. The [one-arm comparison](WILSON_WINDOW_ARM.md) reduces a separate fixed-geometry prediction test to a bounded statistic. The required uniform Wilson estimates in those approaches remain unproved.

## One odd heat trace at logarithmic physical time

The [staggered insertion proof](WILSON_RAY_STAGGER.md) improves the [first odd-trace estimate](WILSON_RAY_ODD.md). Keep the actual four-dimensional $SU(2)$ coefficient, spatial period $P$, and $D$ ticks per physical unit. Write $Q$ here for **one tick** in Perron units and $V$ for translation by half the first spatial period. On the stated accepted hierarchy with the ordinary ground-space and reconstruction assumptions, for fixed $\alpha>0$ and $s\sim\alpha\log P$,
$$
 Y(s)=\tfrac12\operatorname{Tr}((1-V)Q^{sD})\le P^A
              \quad\Longrightarrow\quad m_{\rm phys}\ge 3/\alpha
$$
if the bound holds for fixed $A$ on arbitrarily large retained periods and then arbitrarily late full meshes there. A smaller mass would force $Y(s)$ to exceed **every** fixed power of $P$ on the ordered tails. Only odd first momentum labels enter. The [free-field comparison](WILSON_RAY_STAGGER.md#7-why-the-coefficient-three-is-sharp-for-a-free-field) gives the exact threshold on that separate spectrum. The proof moves one of many widely separated insertions away from the others in time. It uses that insertion to restrict the starting energies, then counts terminal states with the full product. No prior bound on $z(P/3)$ or count of starting states is required.

**Open estimate.** Bound $Y(s)$ from above for this Wilson transfer. A sufficient alternative uses raw partitions with the same spatial lattice and coupling. Put $Z_-(s)$ equal to half the ordinary minus half the shifted partition at time $s$. A polynomial bound on $Z_-(s)^2/Z_-(2s)$ suffices since it dominates $Y(s)$. Keep $s$ on the indicated physical scale. An estimate on the long cube alone at time $P$ does not establish this. The [single momentum sector](WILSON_RAY_VOLUME.md) and [fully invariant trace](WILSON_RAY_INFRARED.md) give other tests with separate pressure assumptions.

## One sweep of the spatial links

The [single-sweep argument](WILSON_RAY_RESPONSE.md) uses the ordinary law and the [ordered plaquette update](WILSON_SHIFT_RAYS.md). For the $j$th pair of cuts let $D_j$ be the change in its normalized slab score under the same sweep, with half weight at the two ends of the index interval. Set the change beyond the final index to zero. Under the one-shift assumptions,
$$
 m_{\rm phys}\ge\limsup_P\limsup_D\frac1{4P}
           \sum_j\mathbb E_0[D_j^2+2D_jD_{j+1}].
$$
The covariances of changes two or more indices apart vanish exactly. The sum recovers the entire gap on two refining two-dimensional Wilson cylinders. Half comes from adjacent pairs. **The positive lower bound on this sum divided by $P$ in four dimensions is open.** The [winding-loop calculation](WILSON_RAY_CORRECTIONS.md) shows why dropping the spatial corrections is dangerous. At logarithmic coupling the mean squared error of the half-trace of a winding row tends to $1/2$ even after one batch. This does not establish loss of the signed score.

The worker drafts on [spatial smoothing](wilson_swarm/results/posterior-20261231T200101249638Z.md), [wall predictions](wilson_swarm/results/posterior-20261231T193519609763Z.md), [balancing potentials](wilson_swarm/results/transfer-20261231T194523462478Z.md) and [bounded approximations](wilson_swarm/results/continuum-20261231T195341762794Z.md) need separate review.

## A test in order D sweeps with no fixed anchor

The [two moving ends](WILSON_SHIFT_COLUMNS.md#2-the-two-moving-ends) define one explicit reading $F$ of the ordinary cube. At nested pairs of cuts compare the slab weights with and without a half-period spatial shift. Sum their normalized differences using positive weights. For a sweep, reflect each spatial link about its staple, one color at a time, first at even times and then at odd times. One can also update the time links between the batches. Start with the ordinary law. Let $A_F(k)$ be the uncentered correlation of $F$ after $k$ sweeps. Under the [one-shift hypotheses](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), for any fixed $a>0$,
$$
 m_{\rm phys}\ \ge\ \frac1{4a}\limsup_P\limsup_D
                          \arccos A_F(\lceil aD\rceil).
$$
**Open estimate.** Show $A_F(\lceil aD\rceil)\le c<1$ at arbitrarily large retained periods and then arbitrarily late retained meshes, with $a,c$ independent of both. The [proof](WILSON_SHIFT_COLUMNS.md#7-a-deterministic-test-in-order-d-sweeps) needs stationarity at batch boundaries and no assumed law for the running coupling. It also works with other stationary moves confined to those batches. The [two-state control](WILSON_SHIFT_COLUMNS.md#8-the-factor-one-quarter-is-sharp-in-a-two-state-control) recovers the exact physical gap as $a$ tends to zero. The two-state bond permutation does not extend directly to Wilson plaquettes. Investigate the effect of a sweep on disagreement of the incoming predictions, including whether a positive fraction travels a physical distance.

The [ordered plaquette update](WILSON_SHIFT_RAYS.md#1-an-exact-update-on-the-four-dimensional-field) gives a second deterministic choice for the same test. In a temporal frame let $l,x,r$ be consecutive values of a spatial link. With $s$ the unit direction of its six staples, use $x'=l x^{-1}s l^{-1}s$ as in (1) there. It sends the incoming plaquette to the neighboring plaquette times an explicit rotation. Under the ordinary law the entire product of rotations on one diagonal has mean squared chord distance at most $12/\beta$ from one. This absolute estimate alone would also hold for unrelated small plaquettes. **Target the effect of the many ordered products in (3) on the actual signed scores.** In [two-dimensional Wilson theory on a pair of refining circles](WILSON_SHIFT_RAYS.md#2-exact-propagation-on-two-wilson-cylinders) the rotations vanish and the same correlation formula as the two-state control gives the entire known gap. The two-dimensional proof also uses free independent bonds on open strips and a uniform transfer estimate across the unobserved gaps. Those steps require new arguments in four dimensions.

The [independent local redraw test](WILSON_SHIFT_COLUMNS.md#6-a-fully-local-version-at-spacing-one) uses $D^2$ steps. The [full-column update](WILSON_SHIFT_COLUMNS.md#1-a-test-on-a-single-reading-of-the-whole-field) includes all times of a color at once and reaches order $D^2/(\log\log D)^2$ steps at logarithmic coupling. The [centered alternative](WILSON_SHIFT_COLUMNS.md#5-a-centered-version) uses odd local event differences with the separate bounded-reading and selection assumptions. No positive uniform loss has been proved. An earlier [posterior draft](wilson_swarm/results/posterior-20261231T191116924722Z.md) proposes a conditional variance target using spatial localization. Check it independently.

## Can the translated bit survive many joint redraws?

Use the [paired updates, §§4–5](WILSON_SHIFT_SWEEPS.md#4-independently-hiding-many-pairs-of-spatial-links). Draw the anchor and two consecutive spatial slices from the signed mixture. At each round independently mark each of the $M=3(PD)^3$ common-frame link pairs with probability $p=e^{-2\beta}$. Redraw those pairs **jointly** given just the anchor and retained pairs, integrating out both arms. Write $C_i[k]$ for the stationary correlation of the prediction of the starting sign from the old slice and anchor after $k$ rounds. Average over $i=1,\ldots,PD/2-1$. Under the [one-shift assumptions](WILSON_ONE_SHIFT.md#1-result-and-quantifiers), a sufficient target at any fixed $a>0$ is
$$
   \overline{C_i[\lceil aD\rceil]}\le c<1
   \quad\Longrightarrow\quad m_{\rm phys}\ge \frac{-\log c}{2a}
$$
if the bound holds at arbitrarily large retained $P$ and arbitrarily late meshes there. The deduction uses (8) of the update argument and Jensen's inequality. **The left side is open.** At $k=\lceil2e^{2\beta}\log M\rceil$ all pairs have already been touched with probability at least $1-1/M$. For $\limsup_D\beta/\log D<1/2$ at each large fixed $P$ and finite selected mass, the mean correlation at this earlier clock tends to one. The [ordinary whole-column estimate](WILSON_SHIFT_STIFFNESS.md) gives a second form of stability after hiding a quarter of the spatial links through time. Look for collective loss between the two clocks. Keep the conditioning data precise.

There is now a positive lower bound on the lost fraction at any fixed physical lag on a **fixed box**, assuming a mesh-uniform bound on the earlier Perron-normalized trace there. The [half-period result](WILSON_SHIFT_DISTANCE.md) uses divisibility. The [nearby translation](WILSON_SHIFT_MESH.md) avoids that restriction for the overlap and the loss, even on odd-block refinements. The constants deteriorate with the box and trace bound. The circle example in §4 shows why positivity and these trace assumptions alone allow a vanishing physical rate.

An independent route is to [count invariant states using many separated insertions](WILSON_SHIFT_INFRARED.md). On the stipulated continuum hierarchy, a polynomial bound on the normalized full trace at physical time $\alpha\log P$ along cofinal meshes would give $m\ge3/\alpha$. A projected version suffices with a thermal rank factor. Seek this bound on the actual spatial transfer, using the unchanged coefficient. Recent drafts on [conditional smoothing](wilson_swarm/results/posterior-20261231T185011068422Z.md), [short-time transfer](wilson_swarm/results/transfer-20261231T184839617225Z.md) and [stress tensor spectra](wilson_swarm/results/continuum-20261231T182938867743Z.md) remain to be audited.

## Four small rectangles and a test of the physical rate

Use [the signed moving cut](WILSON_SHIFT_FORCE.md). Compare the incoming weights from the anchor and its half-period translation at the same cut. Let $W$ and $W'$ be the difference divided by the sum, before and after replacing the next old link $u$. Write $s_j=\mathbb E_0 W$ and $v_j=\mathbb E_0 W^2$ under the ordinary law. The two conditional laws of $u$ given the new cut are $\pi_+,\pi_-$. For $M=3(PD)^3$, take a uniform position and an ordinary sample. Let $T_2$ be the normalized trace of the $1\times2$ temporal rectangle starting at that link, transported in the actual frame. The [height-two bound](WILSON_SHIFT_RECTANGLES.md#1-one-rectangle-of-height-two) gives, under the one-shift continuum assumptions,
$$
 m_{\rm phys}\ \ge\ \frac1{200}
 \left(\limsup_P\limsup_D\mathbb E_{\rm av}
    \left[\frac12\sqrt{\frac{DM}{v_j}}(1-W'^2)
            |\pi_+(\beta T_2)-\pi_-(\beta T_2)|\right]\right)^2 .
$$
The upper edge of the rectangle still fluctuates when the two predictions have been fixed. Its conditional law gives a uniform probability of detecting a fixed fraction of the scaled vector response for $\beta\ge1$.

**Open estimate.** Prove a positive cofinal lower bound on this mean, or on the [sum of log losses](WILSON_SHIFT_RECTANGLES.md#4-a-hierarchy-of-nonnegative-tests-using-the-four-scalar-traces) from joint trace moments at heights one through four. Formula (6) there recovers the half-shift rate in the ordered limits. The moments depend on entire incoming regions of the cube. Neither resolution in the link variable nor good conditioning of typical directions proves a positive response.

A [two-dimensional calculation with both spacings shrinking](WILSON_SHIFT_RECTANGLES.md#5-a-test-with-a-known-answer-and-refining-spatial-circles) gives a test case. Linear projection onto the first one, two, three or four heights recovers $0,1/3,2/3,1$ times the known gap. Even all nonlinear functions of the **first** trace miss the rate in that model. No such fractions are assumed for the four-dimensional measure.

Other work addresses [interacting pairs at a simultaneous cut](WILSON_SHIFT_PAIR_FORCE.md), [the negligible contribution of early lags and a moving score interval](WILSON_SHIFT_DROP_WINDOW.md) and [a lower bound on the product of thermal rank and invariant state count if the mass is small](WILSON_PAIR_MULTIPLICITY.md). The three worker drafts on [a transfer estimate](wilson_swarm/results/transfer-20261231T180357194602Z.md), [the slow part of the conditional diffusion](wilson_swarm/results/posterior-20261231T173007860268Z.md) and [stress tensor correlations](wilson_swarm/results/continuum-20261231T180824912309Z.md) require further review. They do not supply the physical infrared bound.

## A sum over every spatial link

Use [the advancing cut](WILSON_SHIFT_FLOW.md#1-result-and-missing-estimate). The forward weights from an anchor and its half-translation are $A,B$. The score is $U=(1-B/A)_+$. Its ordinary second moment $\mathbb E_0 U^2$ at the opposite cut is exactly the translation deficit $1-\chi$. At each step, move across the spatial links in a fixed order. Keep the common temporal frame. With $M=3(PD)^3$, choose an interior time and a position in that sweep uniformly. Tilt the original field by the current $U^2/\mathbb E_0U^2$, then conditionally redraw just the old link under the ordinary action, giving $U^*$. The [single-link calculation](WILSON_SHIFT_FLOW.md#3-paying-once-for-each-link) gives
$$
  m_{\rm phys}\ \ge\ \frac12\limsup_P\limsup_D
          DM\,\mathbb E_*\big[(1-U^*/U)_+^2\big]
$$
under the one-shift continuum assumptions. The change of cut at each term is necessary in the proof. This law differs from applying all updates to the same score.

**Open estimate.** Show a positive cofinal lower bound on the displayed scaled second moment. Retain [rare drops](WILSON_SHIFT_FLOW.md#8-why-rare-drops-must-also-be-considered) and the prescribed tilt. Alternatively, try [the one-face response](WILSON_SHIFT_FLOW.md#a-projected-force-on-one-old-link) or [the continuous identity (14)](WILSON_SHIFT_FLOW.md#5-exact-dissipation-on-a-continuous-cut). The latter exactly represents $-\log(1-\chi)$ by a sum of ordinary integrals of squared first derivatives. One may restrict to almost equal weights with the changed denominator of (15).

The [geometric-weight test (W1)](WILSON_SHIFT_FLOW.md#one-weighted-test-without-individual-normalizations) avoids every individual normalization. Keep the endpoint term and the varying cut. A [pair of independent Wilson loops](WILSON_SHIFT_LOOPS.md) at $\beta=\theta D$ has time-continuum gap $3/(2\theta)$ and redraw bound $3/(4\theta)$. These constants apply only to that control. For the actual cubes, seek a lower bound on the response under the squared-score tilt without assuming factorization of the interacting spatial measure.

The [alignment argument](WILSON_SHIFT_ALIGNMENT.md#an-estimate-for-17-uniform-in-the-score-normalization) rules out a sufficient estimate based on a raw permutation of a full spatial slice. Check separately the gauge-invariant alignment argument in its §§2–5. Other sufficient conditions are [a spectral estimate on one sum of scores](WILSON_SHIFT_SPECTRAL.md#1-a-test-on-the-ordinary-cube) at the $\beta/D^2$ scale of the spatial update, and [a shortage of thermal momentum differences](WILSON_SHIFT_CELLS.md#1-gap-test) in a fixed annulus. The [earlier continuum worker report](wilson_swarm/results/continuum-20261231T171517757524Z.md) explores a related momentum condition and a separate extension for charged sectors. The construction inputs and the infrared estimate still require independent verification.

## How much signal does one redraw erase?

The [ordinary resampling theorem](WILSON_SHIFT_RELAXATION.md#7-a-parameter-free-alternative-on-the-ordinary-measure) uses one half-period spatial translation. Anchor the slice at time zero. Compare the two open-slab weights for an unchanged anchor and a shifted one by their difference divided by their sum. At each interior time in the first half of the cube, redraw all spatial links on that slice conditional on the exterior. Let $\overline q$ be the time average of the fraction of that score's second moment lost to the redraw, defined by conditional variance. For $D$ ticks per physical unit, the selected mass is at least $\limsup_P\limsup_D D\,\overline q$ under the stated extraction and reconstruction assumptions. The aggregate error estimate (16) removes the $7/16$ loss from the elementary comparison. One can instead use a strip of half-width one physical unit, with the bound in (15).

**Open estimate.** Obtain any fixed positive lower bound on $D\,\overline q$ on cofinal retained cubes. The unconditional [orbit estimate](WILSON_SHIFT_RELAXATION.md#8-a-finite-lower-bound-from-the-wilson-plaquettes) loses exponentially in spatial volume. A [single link correlation](WILSON_SHIFT_RELAXATION.md#measuring-a-correlation-instead-of-slab-derivatives) or the [full gradient test](WILSON_SHIFT_RELAXATION.md#9-an-alternative-that-uses-all-spatial-derivatives) suffices. In the latter case try to control $D G_1^2/G_2$ by (22), keeping cancellation between the two terms before taking the square. Avoid inferring an estimate on the conditional mean from a larger mean square.

Related approaches use [matching laws on one ring](WILSON_SHIFT_CURVATURE.md), [paired rotations of Wilson links](WILSON_SHIFT_TRANSPORT.md) and [simultaneous gradients of local readings](WILSON_ANNULAR_GRADIENT.md). The last uses the separate rectangular geometry specified there. The [earlier transfer draft](wilson_swarm/results/transfer-20261231T171212955065Z.md) reports a conditional extension of the balanced step through $g=O(N^{-.278})$ on that geometry. Its estimates (27)–(31) and (41)–(48) await independent review.

## One translation of the original cube

The [one-shift test](WILSON_ONE_SHIFT.md) uses the full transfer or its neutral sector. Work on a single extraction with $P$ physical units per side, $D$ ticks per unit, and $L=PD$. Translate one closing by any nonzero spatial displacement $h$ and divide the translated partition by the untranslated one to obtain $\chi(h)$. Exponential decay of $(1-\chi(h))/\min(1,\|h\|_{\rm circ,\infty}/D)^2$ at rate $m$ on cofinal retained cubes suffices for a physical mass at least $m$, with the specified reconstruction inputs. A shift can move with the cutoff. The [selection argument](WILSON_CONTINUUM_BRIDGE.md#7-open-spectral-gaps-survive-selection-even-with-several-ground-states) permits multiple unselected ground states.

For $4\mid P$, use a half-period spatial translation. A [single ratio](WILSON_ONE_SHIFT.md#7-a-fixed-contraction-on-two-cuts) at most $q_*<1$ suffices for a mass of $-\log(q_*)/4$ or greater. Alternatively try [the curvature bound (13)](WILSON_ONE_SHIFT.md#9-only-curvature-of-the-even-trace-is-needed). This asks if the normalized sign and magnitude of the odd kernel both persist over two physical units, and compares the even cut laws at time lengths $L/2$ and $3L/2$. The comparison and [paired bridge estimate](WILSON_ONE_SHIFT.md#10-a-wilson-bound-for-paired-bridges) hold for the [compact-group action](WILSON_ONE_SHIFT.md#11-more-gauge-groups). The needed uniform inequality is open. The two four-state examples in §§7 and 9 show pitfalls in trying to get it from positivity alone.

For a complementary approach, [revealing one cut](WILSON_RADIAL_PERSISTENCE.md) leaves at least half of the variance of the antisymmetric reading unexplained on average. The bounds there reduce loss of that signal to one-endpoint comparisons. [Fixed-strength estimates](WILSON_ANNULAR_TEST.md) reach $s=.068$ locally. Section 6 of that note gives a remaining transmission estimate with squared scale $R^{-3}$ for specific gauge-invariant readings. The local estimate alone does not control the whole spatial layer.

## A finite trace estimate for any compact Lie gauge group

Read the [new corner proof](WILSON_COUPLED_CORNERS.md#1-result) and [scope of the compact-group argument](WILSON_COMPACT_FRAME.md). For the stated Wilson action, at fixed coefficient, even $N\ge8192$, $U_N(2N,2N,2N)\le.14315$ implies a gap at least $.017/N$ at all spatial sides $\ge 2N$. Other rows give better rates for smaller inputs. One sufficient condition is
$$
                 16\log Z(N)-\log Z(2N)\le.24729
$$
on ordinary four-cubes with a common bare coefficient. Seek this on retained meshes with $N/D$ bounded. The actual inequality is open. The [inverse pressure bound](WILSON_COUPLED_CORNERS.md#8-a-necessary-pressure-profile-if-the-gap-fails) specifies what a zero selected gap would require at every fixed physical scale. The [passage to a physical mass](WILSON_COUPLED_CORNERS.md#7-what-this-gives-on-one-physical-extraction) has additional assumptions.

## Opposite time directions on the original cube

Start with [the two moving cuts](WILSON_RADIAL_OBSERVATION.md). The cube has $L=PD$ ticks per side, $D$ ticks per physical unit and $S=L^3$. For a reversal-invariant event $A$ in a fixed local box, take the difference $\mathbf1_A-\tau_1\mathbf1_A$. Predict it from two spatial slices moving apart. At each block start denote this prediction by $f$. Weight the ordinary field separately by the positive and negative parts of $f$ squared, normalizing each. The resulting laws are time reverses. Observe both outward steps at strength $s$ in independent Gaussian noise.

[Equation (1)](WILSON_RADIAL_OBSERVATION.md#1-what-can-be-proved-on-the-original-measure) controls the errors at both endpoints on the ordinary cube. It requires no bound on a shorter trace. For time-reversal odd readings the [profile estimate](WILSON_RADIAL_PROFILES.md) reaches $s_-=o(b/L)$ and the [gauge argument](WILSON_RADIAL_FRAME.md) reaches down to $s_+=b(1-c\sqrt{\log(RD)/S})$ for $0<c<1/\sqrt3$. Averaging over $RD$ steps is important at the upper end. Both omitted intervals shrink.

**Open test.** On the remaining interval let $B$ integrate the squared difference of the two signal predictions against the normalized geometric mean of their output laws. For each event family can the mean of $\exp(-B/4)$ over $nRD$ positions have strictly positive $\limsup_n\liminf_P\liminf_D$ for some fixed positive integer $R$? With the [one-box inputs](WILSON_RADIAL_OBSERVATION.md#8-a-qualitative-test-with-no-common-constants-in-one-fixed-box) it is enough to use one fixed spatial unit cube and two units of time. Each family may have its own $R$ and positive lower bound. Events must be allowed to depend on both cutoffs. A stronger version [gives a numerical mass bound](WILSON_RADIAL_OBSERVATION.md#7-testing-only-the-direction-of-time) under the bounded-reading passage.

The [neutral test](WILSON_NEUTRAL_AUDIT.md) gives a separate one-lag equality for local continuum vectors under the separated convergence and reflection assumptions. Its factor-eight comparison is a limiting local statement. The required uniform ratio below one is open.

## An exact test with a distant end

Read the [open strip calculation](WILSON_MIDPOINT_TRACE.md) and [two observation intervals](WILSON_MIDPOINT_WINDOWS.md). Here $U_t=z(t)-1$, the spatial sides are $2N$, and the coefficient and sectors stay fixed. Take $8\mid N$, $k=N/4-1$, $T=N-k$ and end weights $\sqrt{Q^T(x,x)/z(T)}$ on a strip of $k$ ordinary steps. Predict the central link sum $Z$ given one end and $O_s=\sqrt s Z+G$. The conditional covariance of that prediction at fixed $O_s$ is $K_s$. The observation is on the entire spatial slice. Under $\limsup U_{N/2}\le1$ any one of these bounds would imply $U_N<.097382$ eventually and hence the [improved finite rate](WILSON_COUPLED_CORNERS.md#1-result) $1.310/N$ at spatial sides at least $2N$.

- A limsup of $.374$ for the [directional integral](WILSON_MIDPOINT_TRACE.md#5-a-larger-tail-fraction-and-a-bound-using-individual-directions) $G^\sharp_{.163}$.
- A limsup of $.07422$ for the ordinary mean $G^\sharp_1$.
- A limsup of $.23529$ for $\int_0^b(\mathbb E\mathrm{Tr}\,K_s^2)^{1/2}ds$, equivalently an [overlap of independent predictions](WILSON_MIDPOINT_TRACE.md#6-a-test-from-two-independent-predictions).

Under $z(N/8)=O(1)$ all three tests can omit the end intervals in the [window argument](WILSON_MIDPOINT_WINDOWS.md#1-result-and-exact-hypotheses). That comparison uses the periodic time-$N/4$ ring with unchanged spatial periods. For the overlap test, the proof controls the omitted loss of feature variance. The [overlap estimates](WILSON_MIDPOINT_INTERIOR.md) also bound the omitted overlap itself on their stated intervals, using the specified transfer comparisons. No numerical bound above is proved for Wilson. The entropy estimate bounds the first two integrals independently of the mesh, but its constant alone is too large.

**Nontriviality constraint.** The [inverse estimate](WILSON_PATCH_NECESSITY.md) rules out targeting $U_N=o(1)$ at fixed positive physical size under the stated common-coefficient extraction and nontriviality hypotheses. In particular the [periodic patch test](WILSON_POSTERIOR_PATCHES.md) cannot beat $\log(N/L)$ by a diverging amount along that extraction. Seek a fixed positive allowance.

## The ordinary periodic response

Read [ordinary posterior response](WILSON_POSTERIOR_RESPONSE.md) and [the initial interval](WILSON_POSTERIOR_WINDOW.md). Use the ordinary time-$N$ torus with spatial sides $2N$, $S=(2N)^3$, all sectors and the reference bare coefficient $b$. Keep the prior fixed. For two cuts in a common temporal frame observe $O_s=\sqrt{s}(X+Y)+G$ with independent standard Gaussian $G$. The unit vector $\Psi(X)$ is the row of the square root of the opposite-cut relative density. Define
$$
   r(s)=\mathbb E\|\operatorname{Cov}(\Psi(X),X+Y\mid O_s)\|_{\rm HS}^2.
$$
The [new sufficient target](WILSON_COMPACT_FRAME.md#5-a-numerical-target-for-one-ordinary-periodic-step) on a sequence of retained meshes is
$$
    \limsup\int_{N^{-.709}}^{\,b-.8b\sqrt{\log N/S}} r(s)\,ds
                     \ \le\ .125224 .
$$
Use $128\mid N$ and the [two-replica hypotheses](WILSON_COLLECTIVE_PRESSURE.md), including the signed source, S1 and short pressure estimates on the specified shapes. The upper endpoint uses bounded $z(N/4)$, the [ordinary recovery argument](WILSON_POSTERIOR_RESPONSE.md#4-recovering-the-bounded-feature-under-the-ordinary-law) and the [one-step frame calculation](WILSON_COMPACT_FRAME.md#4-removing-all-directions-normal-to-the-group). For this upper endpoint alone a [bound on the slope of the log trace](WILSON_COMPACT_FRAME.md#6-a-weaker-trace-input-for-the-upper-interval) can suffice. Both omitted intervals shrink. The bound on the remaining interval is open. The [posterior worker](wilson_swarm/results/posterior-20261231T150009600512Z.md) proposes a larger conditional initial interval and an estimate for the interiors at positive strength. Its collective wall estimate remains open.

## Handoff to the continuous workers

Read the latest [worker reports](wilson_swarm/results/) and distinguish their proposed estimates from checked implications. The [local Ward calculation](wilson_swarm/results/posterior-20261231T161420161638Z.md) proposes a sharper starting estimate through $s=.064$ and a conditional window for every fixed exponent above $3/5$. Check its observation-dependent divergence argument and its use of the exterior in the cubic estimate. Section 17 still requires transmission to distant walls. The [stress-tensor route](wilson_swarm/results/continuum-20261231T154141062968Z.md) proposes a different one-reading test. Its crossed-channel argument and the positive threshold both need independent review. The [spatial product argument](WILSON_INTERIOR_PATCH_PRODUCT.md) controls all the remaining cells conditional on walls, flags and flagged observations. It leaves the collective information in these records open. The [shared wall estimate](WILSON_POSTERIOR_WALLS.md) bounds the cost of moving both walls and identifies the remaining signal after a second observation. See also the [one-patch comparison](WILSON_INTERIOR_ADVANCE.md) and the [continuum argument for separated tests](WILSON_CONTINUUM_ADVANCE.md). Keep the open strip, the ordinary periodic experiments and the balanced pair distinct.

The [covariance identity](WILSON_MIDPOINT_COVARIANCE.md) relates the squared overlap to changes of the conditional covariance when the left end is revealed. At zero strength it gives a power bound for the **entire end** under the time-$N/8$ susceptibility and trace inputs. A bound on that one derivative does not predict behavior on the interior. For the overlap retain the subtraction of the mixed trace term and the right endpoint in (1).

For the strip, work directly on a scalar overlap or on the largest conditional covariance directions on the remaining interval. Examine spatial correlations between posterior predictions from independent ends at the same output. A one-patch estimate must still control all cross terms. Investigate the pressure assumptions on the actual auxiliary shape and the same bare trajectory separately.

The [collective wall calculation](WILSON_COLLECTIVE_INTERIOR.md) leaves a deterministic pressure bound open. The [two-replica alternative](WILSON_COLLECTIVE_PRESSURE.md) uses the S1, signed source and short pressure inputs instead and reaches $s=O(N^{-.709})$ on the stated shapes. Check all inputs against the same extraction before using it.

## Priorities for the next pass

1. Try to prove (21) of [the moving-cut argument](WILSON_RADIAL_OBSERVATION.md#8-a-qualitative-test-with-no-common-constants-in-one-fixed-box) using locality of the actual measure. Alternatively try to show that a failure forces a momentum or symmetry pattern incompatible with the Wilson action. The [gauge calculation](WILSON_RADIAL_FRAME.md) addresses the last shrinking interval. Its many remaining transverse coordinates prevent a direct extension to fixed strength.

2. Attack the missing integral at positive observation strength using the *local* spatial action. The quartic matching argument cancels the otherwise exponential cost of the Gaussian comparison. Its truncation and absolute convergence estimates deteriorate as $s$ grows. Try a scale decomposition of the conditional covariance or a comparison of observed patches using the ordinary spatial weights. The [parity example](WILSON_POSTERIOR_PARITY.md) rules out reasoning from the trace, zero-frequency susceptibility and any fixed number of derivatives at zero alone.
3. Independently test the signed alternative in [the balanced step](WILSON_BALANCED_WEAK_STEP.md#6-a-version-using-only-signs) and [the upper endpoint](WILSON_INTERIOR_CONTINUATION.md). The [pair stability lemma](WILSON_REPLICA_BALANCE.md) gives the lower endpoint through $g=2N^{-.367}$ under the stronger inputs. The ordinary posterior parameter $s$ and this varied bare coupling $g$ belong to different experiments. Never interchange their priors.
4. Audit [the extraction and reconstruction inputs](WILSON_CONTINUUM_AUDIT.md#2-inputs-on-one-extraction). In the stated conditional criterion a successful trace row at arbitrarily late meshes on each of arbitrarily large retained references is enough if the physical test size stays bounded. Keep the reference coefficient, sectors and order of limits. Check the history, S1, pressure and source arguments at each use. Establish the hierarchy, positivity, nontriviality and continuum reconstruction independently. A proof restricted to $SU(2)$ would still leave the other required groups.

## Replay and stop condition

Run from this directory.

~~~sh
set -eo pipefail
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
for name in replica_moments replica_extension replica_balance balanced_weak_step interior_continuation posterior_response posterior_window continuum_audit \
            posterior_patches continuum_advance interior_advance patch_necessity interior_patch_product posterior_walls midpoint_trace midpoint_windows midpoint_covariance \
            radial_observation radial_frame coupled_corners neutral_audit midpoint_interior collective_interior \
            one_shift annular_test radial_persistence continuum_bridge \
            shift_curvature shift_transport annular_gradient shift_relaxation \
            shift_flow shift_spectral shift_alignment shift_cells shift_loops \
            shift_force shift_rectangles shift_pair_force shift_drop_window pair_multiplicity \
            shift_sweeps shift_stiffness shift_distance shift_infrared shift_mesh shift_columns shift_rays \
            ray_response ray_corrections ray_volume ray_infrared ray_odd ray_stagger \
            window_quantile window_fine alignment dynamics
do
  python3 -B -W error "scripts/check_wilson_$name.py" | diff -u "data/wilson_$name.json" -
done
python3 -B -W error scripts/check_wilson_radial_observation.py --lean
~~~

The 31 December combined replay checked 836 named deductions in 57 files with Lean 4.28.0, including 13 in [the pressure file](UnifiedTheory/Audit/WilsonPhysicalFloor.lean), 24 in [the Fejér file](UnifiedTheory/Audit/WilsonFejerSweep.lean), 9 in [the single-sweep file](UnifiedTheory/Audit/WilsonRayResponse.lean), 3 in [the conditional odd-trace implication](UnifiedTheory/Audit/WilsonRayStagger.lean), 5 in [the fine momentum file](UnifiedTheory/Audit/WilsonWindowFine.lean), 10 in [the alignment file](UnifiedTheory/Audit/WilsonAlignment.lean) and 10 in [the dynamics file](UnifiedTheory/Audit/WilsonDynamics.lean). All 58 records above reproduced exactly. The [dynamics checks](data/wilson_dynamics.json) include 864 conditional mask laws, 150 projection moments, 60 random waiting-time comparisons and two exact envelope thresholds. The numerical and exact model records are diagnostics. The formal mass implications take the analytic inequalities as explicit premises. None of these checks certifies the analytic estimates or the full theorem. Preserve the work already present. Only mark the project complete and pause further work on independent end-to-end verification of an unconditional proof, including existence, nontriviality and a strictly positive physical gap for the required gauge groups.
