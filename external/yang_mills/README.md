# October Yang–Mills construction integration

This is a separate Lean **4.32.0** integration of the October 28 construction
assessed by the Yang–Mills group on November 10, 2026. The main UnifiedTheory
project remains on Lean 4.28.0. The external modules are not in its default
library build and cannot be imported as 4.28 object files.

The upstream repository is pinned to
[`55ba9fc36293b3f4d52c6b1f813169a0be76ee98`](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98).
[pins.json](pins.json) also hashes the assessment, specification, combined
acceptance theorem, original manifests, verification runner, and tool pins.
The original sources remain in a separate checkout with their license notices.
No external theorem is introduced as a new axiom.

## Mathematical scope

[Adapter.lean](Adapter.lean) proves an implication from the upstream
`YangMills.WightmanTheory.Axioms` to the existing local field interfaces. It
retains the Hilbert space, common domain, vacuum, and field operators. An
explicit coordinate permutation moves time from upstream coordinate 3 to
local coordinate 0. The bridge proves the Minkowski-square identity,
Schwartz-test inverses, support separation, locality, weak temperedness,
adjoints, vacuum-word correspondence, cyclicity, and translation-vacuum
properties. Nontriviality is transported by an equivalence, not inferred
from the Wightman axioms alone.

[Constructed.lean](Constructed.lean) applies the bridge to
`YMReview.Acceptance.combined_acceptance`. Its conclusion retains one Wilson
family, extraction refinement, correlation table, and `Spec.Final` together
with the upstream acceptance certificate. The translated fields come from
the phase reconstruction attached to that same witness. This is the stronger
combined target, rather than only `YangMills.jointExistence`.

The source of a theorem and a successful kernel check are different records.
See the [current verification record](../../data/yang_mills_external_verification.json)
for which stages actually completed. An `adapter` pass alone does **not**
check `Constructed.lean` or rebuild the existence proof.

The RunPod source build and all 43 review modules have now completed. A
separate preflight compile of `Constructed.lean` passed, and both instantiated
construction endpoints use only the three permitted standard axioms. The
four Comparator controls and public-submission Comparator check passed. The
acceptance build then hit the persistent-volume disk quota. Acceptance passed
when replayed on separate scratch storage, and OPE passed too. All three
targets passed across these runs. The original failed run is preserved. The configured mode is the upstream development launcher, without Landrun
isolation or an external kernel. These stages are recorded
separately rather than rewriting the original failed run as a successful one.

A fresh `constructed` replay also passed. [Excitation.lean](Excitation.lean)
uses the selected trace's zero one-point function and positive reflected
two-point function to construct a nonzero vector orthogonal to that phase's
vacuum. Cyclicity then proves `LocalFields.Nontrivial`: an existential
non-vacuum field word in the local interface, on the same accepted family and
`Final`. The actual energy-momentum PVM also has positive weight in some
finite window `(0,R]`. [EnergyWindow.lean](EnergyWindow.lean) projects to a
nonzero packet supported in `(delta,R]`, where `0<delta<R`, and proves

```text
exp(-R t) ||x||² <= Re <x, exp(-t H) x> <= exp(-delta t) ||x||².
```

The packet and the non-vacuum word belong to the same accepted family and
selected phase. The projected packet is not claimed to be a local field word.
Its lower endpoint depends on the packet; it does not bound the spectrum of
all excited states. No explicit evaluated smearing, numerical mass, or local
Hamiltonian `FiniteExcitation` adapter is provided.

[HeatGap.lean](HeatGap.lean) uses the actual PVM and `bHeat` operator to prove
an exact criterion: a positive empty interval `(0,epsilon]` exists if and only
if at one positive time there is a common `q<1` such that every
vacuum-orthogonal vector satisfies

```text
Re <x, bHeat(t) x> <= q ||x||².
```

A supplied bound excludes `(0,(1-q)/(t+1)]`. Conversely, if every positive
cutoff has nonzero spectral projection, the proof constructs a nonzero
vacuum-orthogonal packet whose heat correlation exceeds `q ||x||²`, for any
chosen time and `q<1`. This is a conditional alternative, not evidence that
the constructed theory is gapless. All 20 bridge and criterion endpoints
passed the [separate check](../../data/yang_mills_external_excitation_verification.json),
with only the three permitted standard axioms. The common contraction remains
an analytic obligation.

The latest [profile-catalog obstruction](#small-fixed-profile-catalogs-have-exact-blind-fields)
rules out a proposed deterministic shortcut: too few fixed directional
profiles can all have zero excess on fields with nonzero predictor curvature.
The argument uses Borsuk--Ulam and is not Lean-verified. A probability-weighted
selection bound remains available, but the required predictor comparison,
volume-uniform selection cost, and physical contraction are unproved.
The subsequent [localized-fiber estimates](#localized-fibers-linear-aligned-and-spectrally-controlled-cases)
give conditional bounds for linear fibers, all exactly flat backgrounds,
and shifted matrices of rank at most two. General nonaligned degeneracy
and the actual-law predictor comparison remain unresolved.
An [explicit plaquette threshold](#an-explicit-plaquette-threshold-and-a-growing-cubic-probe-bound)
now replaces the compactness threshold. For cubic probes, it gives common
moment constants when beta exceeds a specified constant times the squared
probe side. The later [energy-weighted refinement](#energy-weighted-exceptions-and-a-common-bare-wilson-source)
gives the common bare source `1/64` under the parity-volume hypotheses.
A [local measure-transfer bound](#local-density-costs-for-transferring-the-fiber-bound)
improves the mean ceiling to `14/beta` and separates two sufficient
non-Wilson density costs. Exact noise-component calculations isolate a
remaining predictor-center estimate; the actual evolved-law costs remain open.
The [actual posterior concentration estimate](#actual-noise-concentration-and-a-center-source-reduction)
now bounds the concentration term for every input law. A direct reduction
works even for degenerate Wilson fibers and leaves one center source to control.
A [covariant exponential estimate](#uniform-exponential-fiber-estimates-for-flat-and-near-flat-predictions)
now bounds that source for flat predictions and gives a quantitative
near-flat transfer. The actual predictor source and exceptional probability
still require control.
A [Wilson-weighted reflection argument](#wilson-weighted-odd-pairing-about-a-stationary-configuration)
now supplies a mechanism for suppressing signed cubic terms. It proves
source-weighted `beta^(-2)` bounds for a specified three-link conditional
law and for cubic odd observables in a gauge-fixed star with near-flat
exterior. The [exterior-controlled extension](#exterior-controlled-joint-star-moments-under-the-bare-wilson-law)
averages that exterior under the bare Wilson law and gives joint exponential
moments for the centered star displacements. The full predictor-patch
estimate and its iteration remain open. An exact stationary flux example
shows why these displacement moments alone cannot control all curvature.
The [nonlinear flux calculation](#exact-constant-flux-transport-by-the-original-predictor)
now identifies the original predictor on this example: it preserves the
quantized flux, including every torus seam. Its total action ratio approaches
one, so prediction alone has no volume-uniform strict action contraction.
A [collective escape estimate](#collective-instability-and-a-wilson-probability-bound-near-constant-flux)
shows that this background is nevertheless a classical saddle. An explicit
Haar-preserving deformation lowers its action by a volume-independent
amount and bounds the Wilson probability of a specified small neighborhood.
A [tree-coordinate extension](#haar-preserving-tree-transport-and-the-full-flux-gauge-orbit)
now covers a neighborhood of the entire flux gauge orbit. Its orientation
cover costs a polynomial in N, with an explicit coupling condition; the
actual evolved-law estimate remains open.
An [exact noise-transport calculation](#exact-noise-transport-costs-and-the-remaining-input-law-estimate)
now isolates the original prediction posterior in that missing estimate.
The conditional noise costs grow with volume. A separate noise-volume
argument suppresses thin flux-orbit neighborhoods for every input law
when `0<alpha<=N^6`. The selected-history axioms imply this regime at
all sufficiently fine levels, uniformly over physical periods and finer
starting depths; existence of such a history is not proved here.
Unrestricted input-independent transfer still fails.
A [two-sided escape](#a-two-sided-escape-that-survives-typical-blocking-noise)
now handles a fixed-frame event with typical original blocking fluctuations
included. Averaging the opposite action gains gives a volume-uniform noise
concentration bound and an exponentially small bare-Wilson event probability.
A [fixed-anchor extension](#gauge-invariant-two-sided-escape-and-a-fixed-anchor)
now gives a gauge-invariant action-gain event with no color-covering factor.
Its conditional noise estimate is uniform in volume, and freezing the
anchor adds at most `(alpha+6beta)/N` to the residual density cost.
The actual tree/anchor alignment mean and evolved posterior response
remain uncontrolled.
A [local information bound](#local-color-information-is-insufficient-for-noisy-flux-alignment)
now shows why a small nearby anchor cannot simply supply that alignment.
Under the original noise about the unit-flux predictor, every root-covariant
axis using a radius-R box has total variation distance from a uniform axis
at most `min(1,3sqrt(2)pi sqrt(alpha) R^3/N^2)`.
This constrains local axis recovery; it does not determine the probability
of the full action-gain event or the selected family's flux backgrounds.
A [global Laplacian-axis calculation](#global-laplacian-axes-and-the-original-noise-first-variation)
now gives an exact original-noise first-variation formula for a possible
nonlocal replacement. The transverse response has a positive logarithmic
volume contribution. It becomes small along suitable joint noise/volume
limits, but is unbounded with period at fixed noise strength. Neither a
uniform nonlinear recovery theorem nor an adaptive transport cost is proved.
A [rare-region argument](#rare-flat-boxes-and-a-nonlinear-lowest-mode-obstruction)
now rules out the proposed uniform coherent-overlap bound for any fixed
number of lowest auxiliary Laplacian modes. The result holds for every
original prediction law at bounded noise strength. A separate bound controls
the expected density of modes below a small spectral threshold; it does not
identify these auxiliary eigenvalues with physical excitation energies.
A [finite path construction](#flat-slice-path-averages-recover-the-noisy-unit-flux-orbit)
now gives uniform-in-period root-axis and pointwise frame recovery on the
exact unit-flux gauge orbit under the original independent noise. It uses
three-dimensional flat slices and a published exponential collision-tail
theorem. The recovery error tends to zero at low noise. This does not yet
give an adaptive Haar transport or an evolved-law action-gain bound.
A [posterior-averaged escape](#posterior-averaging-restores-noisy-orbit-alignment-with-an-explicit-selection-cost)
now gives a gauge-invariant action gain with uniform original-noise
concentration on the flux orbit. An exact change of variables includes
the cost of selecting its frame; bounding that cost together with the
actual evolved density remains open.
A [centered fine-scale lift](#a-centered-fine-escape-matches-the-original-predictor-at-fixed-shape)
now matches the coarse flux escape through the actual predictor, with
total squared mismatch tending to zero at fixed block shape. Its fine
action gain remains positive. This supplies a candidate coupled transport;
its control on the fluctuating input law and across scales is still missing.
A [local exact lift](#the-original-predictor-has-a-local-exact-lift-with-an-uncontrolled-volume-cost)
removes predictor mismatch throughout a small-link neighborhood, using a
right inverse with period-independent bounds at fixed shape. A fixed gauge
puts the flux background in this neighborhood. The input-density change,
the lift's volume change, and the probability of this region remain open.
A [gauge-response calculation](#the-first-lift-response-separates-gauge-amplification-from-physical-corrections)
shows that even a constant target can amplify gauge fluctuations. After
an explicit linear gauge projection, its physical first response instead
has polynomial shape bounds. This is not yet a nonlinear gauge fixing or
a bound on the actual density-and-volume cost.
A [signed volume formula](#the-canonical-lift-has-an-explicit-signed-volume-curvature-on-a-commuting-path)
now computes the canonical lift's Jacobian along a constant commuting
path. Its large-volume coefficient is a squared-norm integral minus
a bounded negative term.
A [midpoint Fourier argument](#midpoint-symmetry-proves-the-commuting-volume-coefficient-is-positive)
proves that this coefficient is strictly positive for every
fixed eligible block shape. Signed alias boundary conditions supply the
nonnegative weights, and the original frame supplies a strict witness.
The density contribution and the varying flux escape remain open.
A [two-seam identity](#the-actual-density-response-is-an-exact-correlation-between-two-seams)
expresses the actual finite density response as a prediction-current
covariance on disjoint periodic planes, with every input and tag weight
retained. It gives a precise one-sided correlation target; that bound
has not been established for the evolving posterior.
A [slow-escape volume estimate](#the-original-slow-flux-lift-has-positive-paired-volume-at-fixed-shape)
extends the positive leading volume coefficient to the original centered
flux lift. Pairing its two flows gives a positive quadratic-volume term
with a lower-order error at fixed shape. The actual evolved density,
probability coverage of the local chart, and calendar bounds remain open.
A [small-coupling gauge estimate](#small-coupling-controls-the-actual-commuting-source-cost)
controls the actual commuting source term for alpha<1/4, uniformly over
all gauge-invariant original input laws and their tag weights.
Its [locality extension](#small-coupling-also-controls-the-paired-slow-flux-source-cost)
bounds the paired source cost of the original slow flux lift in a small
chart. The positive volume term dominates there at fixed shape. This
does not establish the coupling gate along the Selected calendar or
provide probability coverage of these charts.
A [quantitative volume estimate](#a-narrowing-alias-transition-gives-an-explicit-volume-lower-bound)
proves `v_(L,J)>=9 L^2 J/(128 pi^2 log 8)` for odd L>=3 and J>=9.
It gives an explicit fixed-shape source budget at arbitrary finite alpha,
conditional on the original branch hypotheses. The original calendar
forces L to grow at least exponentially in J^2, so increasing J at fixed
L does not extend this argument to the complete history.
A [represented-source estimate](#the-original-representation-controls-flat-source-costs-at-all-couplings)
uses the actual activity support budget to control the density on flat
fields, conditional on a Selected history, without a small-alpha gate.
Its [small-curvature extension](#small-curvature-controls-the-original-represented-source-along-the-flux-lift)
also bounds the source cost along the original flux lift at fixed shape.
The remaining calendar work includes quantitative lift-curvature and
volume-remainder bounds; coverage of broader configurations is still open.
A [quantitative branch and inverse bound](#polynomial-branch-bounds-and-an-exponential-in-depth-canonical-lift-bound)
now supplies the shape dependence needed for the
[calendar flux comparison](#the-flux-source-and-paired-volume-comparison-survives-the-calendar).
Conditional on the original Selected representation, the paired density
and volume bound is positive at sufficiently late scales for that flux
background. These analytic arguments leave typical-background coverage,
gauge selection, and physical-time exponential decay open.
A [gauge-selection reduction](#normalized-gauge-selection-has-an-exact-additional-density-cost)
now retains the auxiliary orientation and its exact normalization cost.
Uniform gauge averaging cannot use the existing chart gain efficiently;
a coupled tree-gauge flow cancels selection weights exactly. Its
additional divergence is explicit; bounding that term and proving
coverage remain necessary before an orbit estimate can follow.
A [pointwise-inverse comparison](#the-pointwise-least-norm-lift-loses-the-positive-commuting-volume-coefficient)
now shows that the favorable leading volume term depends on the chosen
lift. The least-norm inverse has zero integrated commuting coefficient;
an exact-matching family can change its sign. Probability coverage and
the full gauge-selection Jacobian are therefore essential to this route.
A [block-forest quotient construction](#a-block-forest-quotient-retains-the-original-predictor-and-product-haar-law)
integrates internal gauge coordinates exactly. A new inverse chosen on
the remaining links has a nonnegative integrated volume coefficient and
an eventual lower bound proportional to L^2 J. This is an analytic
transport result; coverage under the actual law and a heat contraction
remain unproved.
The [quotient calendar extension](#the-new-quotient-lift-controls-slow-flux-through-the-calendar)
now controls the flow on a shrinking small-curvature chart, including
its cell-boundary jumps. Conditional on Selected, the resulting
change-of-variables bound makes that chart rare under the input law
and under the posterior at sufficiently smooth outputs. It cannot
serve as a high-probability chart for those posteriors.
A [direct energy-noise calculation](#the-actual-noise-has-a-joint-plaquette-energy-variance-floor)
gives a joint conditional variance floor at the fluctuation scale for
arbitrary predicted fields. A uniform actual-law energy covariance
ceiling would turn it into a uniform one-step contraction for linear
energy observables. Noise alone still gives summable losses along the
calendar, and this observable class is not yet closed under transfer.
A complementary [energy propagation estimate](#energy-moments-pass-through-the-actual-noise-with-an-explicit-budget)
gives an explicit upper budget for the actual noise. The original
linear predictor has a joint Gaussian energy covariance bound of
order J^(-2) beta^(-2), uniform in block length and volume. Transferring
that bound to the nonlinear prediction and its actual law remains open.
A [quadratic-observable stress test](#a-joint-energy-ceiling-does-not-close-the-linear-quadratic-observable-class)
shows that the linear curvature model can satisfy this energy ceiling
while its contraction on all quadratic observables approaches one with
growing volume. The actual nonlinear noise has a surviving infrared
term, so this comparison does not rule out contraction for the group update.
The [nonlinear energy-product extension](#the-actual-noise-controls-fixed-degree-products-on-disjoint-faces)
now gives variance floors for fixed-degree products on disjoint faces,
with an explicit covariance budget for energy pairs. A realizable
prediction mixture shows why a first-degree energy ceiling alone
cannot supply the required higher moments. The Selected-law bounds remain open.
A [third-moment reduction](#the-weighted-third-moment-follows-from-pair-covariance-and-a-marginal-moment)
removes the weighted third moment as an independent input once the
pair covariance and a marginal third moment are controlled. The actual
four-link noise has cubic energy moment at most 840/alpha^3. These
results simplify the conditional budget; the prediction bounds remain open.
A [weighted Poincare reduction](#a-weighted-poincare-inequality-controls-energy-pairs-with-the-squared-smoothing-scale)
now supplies the pair covariance for centered linear curvature coordinates,
including non-Gaussian laws, with order J^(-4) beta^(-4). Its functional
inequality must hold for the whole input law: smooth Gaussian mixtures
show that uniform conditional estimates do not suffice. The whole-law
inequality and the nonlinear prediction comparison remain open.
An [exact gauge-symmetry test](#the-raw-link-poincare-bound-is-false-even-after-removing-only-the-zero-mode)
rules out obtaining that uniform inequality in raw link-log coordinates.
The input statement must use a genuine gauge quotient or a suitably
proved inequality for the exact gauge-invariant observables.
A [quotient Dirichlet calculation](#a-fixed-green-weight-becomes-local-after-gauge-averaging)
now gives the exact metric on tree-reduced variables and explains why a
fixed Green weight loses its nonlocal part under gauge averaging.
A restricted Poincare inequality would control exact compact energy
pairs directly. The available whole-density comparison still costs
exponentially in volume, so it does not establish the required uniform bound.
The [regular-activity Hessian estimate](#the-existing-regular-activity-budget-gives-a-volume-uniform-hessian-bound)
does obtain a volume-independent derivative bound from the original
activity assumptions. Its constant tends to zero along the Selected
calendar. It controls the regular term inside fixed-flag chambers;
the full-measure Poincare inequality and physical heat gap remain open.
At identity, a [gauge reduction](#at-identity-gauge-invariance-upgrades-the-estimate-to-the-curl-norm)
also bounds this Hessian by the curl norm, with a separate exponentially
small term for harmonic links. That estimate retains the periodic modes.
The [nonflat checks](#the-nonflat-gauge-identity-retains-a-first-derivative-term)
show why this does not extend by dropping the first derivative: an allowed
regular payload gives a counterexample. The bare Wilson action itself has
negative curvature on healthy fields along horizontal, zero-mean directions.
These exclude pointwise convexity shortcuts, not an integrated variance bound.
The [energy-generator calculation](#integration-by-parts-produces-joined-loop-observables)
derives exact integration-by-parts identities for the bare law and proves
that energy polynomials do not form an invariant generator class.
An exact compression onto energies retains a conditional Haar matrix of
joined-loop coefficients. That matrix still needs a uniform variance estimate.
The [normalized conditional-score calculation](#the-original-noise-gives-an-averaged-score-bound)
proves an averaged Fisher bound for the actual RG joint law. Gauge averaging
removes the first physical response at identity, but the second response
retains a conditional Hessian covariance. Neither estimate supplies the
uniform physical heat contraction.
The [flat conditional coercivity bound](#the-original-soft-noise-has-a-flat-coercivity-bound-with-a-depth-cost)
supplies a volume-independent quadratic reference for the original noisy
step. Its constant retains the averaging depth: an explicit mode family
rules out dropping that dependence. In exact tree coordinates this also
gives a nonlinear conditional Poincare inequality for the bare step
restricted to a small chart. Controlling the full conditional law remains open.
The [local posterior density comparison](#the-original-tag-sum-has-a-local-input-density-ratio)
now gives unrestricted finite-block conditional variance bounds for the
bare step, with exponential coupling cost. It also proves that any fixed
product chart has vanishing posterior probability as volume grows.
A single-chart return estimate must therefore pay a volume-dependent cost;
uniform control of collective conditional variances through the coupling band is still missing.
The [band-crossing margin](#a-band-crossing-margin-must-control-the-full-effective-action)
is now stated in a spatially weighted mixed-oscillation norm of the full
effective action. An exact posterior-score identity gives a sufficient
quantity to estimate without differentiating fine-field branch choices.
The required uniform estimate remains open. A gauge-invariant comparison
shows that the original independent noise alone cannot guarantee clustering.
The [actual tag decomposition](#the-original-tag-law-factors-over-fallback-components)
separates fallback-component correlations from the remaining fine-field
covariance. It gives a uniform small-noise bound for the tag contribution.
A separate bare-posterior estimate shows that increasing the blocking factor
at bounded coupling makes minimizing patches rare, so dilution of these
fallback sites cannot be assumed as a consequence of larger blocks.
An [exact uniform-seed representation](#uniform-seeds-give-an-exact-bounded-interaction-representation)
now supplies a full bare-posterior Poincare bound and exponential clustering
of the actual coarse output in an explicit small-coupling regime. It retains
every branch and controls the fine-field covariance as well as the tag term.
Its conservative interaction budget does not reach the reference coupling
or establish a continuum physical mass gap.

The [requirement mapping](../../data/yang_mills_external_integration.json)
keeps full-target obligations separate from these partial bridges. In
particular, a unique translation-invariant vacuum in a selected phase does
not imply uniqueness of the infinite-volume limit or of the selected phase.
The following remain outside this integration's proved conclusions:

- Identification with UnifiedTheory's existing conditional RG/flux candidate.
- The complete conversion of local Poincaré and joint-spectrum interfaces.
- Full perturbative matching, a positive mass gap, and a finite physical
  excitation scale. A nonzero lattice probe is not a spectral mass.
- Chiral matter, gravity, coupling unification, or a physical TOE.

## Minimizing-frame and predictor control (2026-11-12)

[FrameAlignment.lean](FrameAlignment.lean) controls the actual upstream
`Patch.selected` frame on `Patch.usesMin`, for every upstream `Gauge`. Write
`d(a,b) = G.chord(a*b⁻¹)`, let `delta = C.frame_cut`, and choose any
center-rooted axial frame `a`. Every center-pinned global minimizer `h` satisfies

```text
d(h(x), a(x)) <= 10 delta                 for every patch point x.
```

The constant is independent of the number of patch points and route orders.
The proof does not assume `Patch.Branches` or uniqueness of the minimizer.
It first removes the center constraint using conjugation invariance of the
score, then identifies the score with a complete-pair squared-chord energy.
The comparison with the constant frame bounds the total energy. Replacing
one frame value by another bounds its incident row and column, which controls
every point without a patch-cardinality loss. The finite-array argument is
also checked on the main project's Lean 4.28 toolchain in
[FiniteFrameAlignment.lean](../../UnifiedTheory/Clay/YangMills/FiniteFrameAlignment.lean).

[PredictorAlignment.lean](PredictorAlignment.lean) propagates this through
the actual upstream `StepData.connector` and `Patch.predict`. When both endpoint
patches use minimizing frames, the connector differs by at most `20 delta`
from `axialConnector`, the same formula with the chosen axial frames. If every
axial connector lies within `eta` of one reference `u`, the actual prediction
lies within `40 delta + 2 eta` of `u`, for every site and bond tag.

There is also a weighted result that permits large errors at individual points.
For the upstream weights `w(x)`, define
`E(Y,u) = sum_x w(x) d(Y(x),u)^2`. Averaging over the **actual** bond-tag mass gives

```text
sum_r predictorMass(C,Y,r) d(predict(C,Y,r),u)^2 <= 4 E(Y,u).
```

Both predictor branches are covered. In particular, on the two minimizing
frame branches the bond-tag mean squared prediction error is at most
`3200 delta^2 + 8 E(axialConnector,u)`. This is deterministic error control,
not a contraction: the constants do not give decay under iteration.

[FrameTransportControl.lean](FrameTransportControl.lean) removes the frame-branch
restriction and the fixed cutoff error. For any normalized reference frame `a`,
if every transport `via(a,U,x,y,k)` has chord at most `delta`, the **actual** frame
is within `10 delta` of `a`, for every tag, on either branch. On the fallback
branch its relative transport is exactly
`via(a,U,root,center,order)^-1 * via(a,U,root,x,order)`, giving the stronger
bound `2 delta` there. This does not require `usesMin` or `Patch.Branches`.

With a fixed center-rooted axial reference, define the configuration-dependent
cost

```text
R(U,l) = sum_{x,y,k} chord(via(axial(U,center,l),U,x,y,k))^2.
```

This is a continuous, nonnegative, gauge-invariant sum of closed-loop errors.
The unconditional squared frame error is at most `100 R(U,l)`, simultaneously
for every tag and patch point. The actual bond-tag mean squared prediction
error is at most
`1600*(R_source+R_target)+8*E(axialConnector,u)`, covering both frame branches
and both predictor branches. The cost `R` is **unnormalized** and may grow with
patch size; its expectation has not been bounded uniformly in patch size.

Under the actual finite-volume Wilson law, the outer probability that **any**
frame tag and patch point has error at least `r>0` is at most
`100*E[R]/r^2`. This integrates only the continuous route cost. It does not
silently assume measurability of the classically selected minimizing frame;
the error event is evaluated with outer measure. No estimate of `E[R]` follows
from this reduction alone.

[RoutePlaquetteControl.lean](RoutePlaquetteControl.lean) now supplies the
geometric reduction to ordinary plaquettes. Every walk of length `L` that
closes on the integer cover has a list of at most `L^2` positive-axis
plaquettes such that its holonomy chord is at most the sum of their chords.
The proof moves opposite steps together through adjacent swaps and cancels
them. The filling is chosen **before the configuration**, and retains
multiplicities when projected onto a torus. It does not cover loops that close
only by winding around the torus.

If every actual torus plaquette has squared-chord expectation at most `M>=0`,
the same Wilson law satisfies

```text
E[chord(holonomy(loop))^2] <= L^4 M,
E[R(U,l)] <= K(P,l) M,
outer_probability(any frame-tag/point error >= r) <= 100 K(P,l) M / r^2.
```

Here `K(P,l)` is the sum of fourth powers of the actual axial route-loop
lengths. Its growth is explicitly bounded by
`K(P,l) <= 24 N^2 (24 rho)^4`, where `N` is the number of patch points and
`rho = P.radius`. The geometric factor has no dependence on the fine torus
period or coupling.

[WilsonPlaquetteMoments.lean](WilsonPlaquetteMoments.lean) discharges that
plaquette moment input directly for the actual upstream Wilson law, for every
upstream `Gauge`. Set `q_G(r)=Haar{u | chord(u)<r}`. For `r>0`, this is positive
and at most one. For every fine torus, plaquette, and `beta>0`, the proved bound is

```text
E[chord(plaquette)^2] <= M_G(beta,r)
M_G(beta,r) = 96 r^2 - 8 log(q_G(r))/beta.
```

The proof restricts the Haar prior to configurations whose links all have
chord below `r`. With `V` sites, this tube has mass `q_G(r)^(4V)` and energy
at most `48 r^2 V`. It therefore bounds the partition function from below.
Jensen's inequality gives `beta E[energy] <= -log Z`; translation invariance
then yields the plaquette estimate. No representation bridge or unproved
plaquette-moment premise is used.

First choosing a small fixed `r`, then a sufficiently large `beta`, proves
that plaquette moments tend to zero **uniformly in the fine torus and plaquette**.
The loop and route bounds above now give the same limit for each fixed
cover-closed loop and fixed patch. For each fixed patch and error tolerance
`s>0`, the outer probability that **any** frame tag or point has error at least
`s` tends to zero, uniformly in the fine torus, basepoint, and kernel choices.
Both frame branches are covered. The coupling threshold can depend on patch
size and the gauge group; no quantitative Haar-ball asymptotic is assumed.

[WilsonConnectorMoments.lean](WilsonConnectorMoments.lean) now controls the
axial-connector term against the actual center-to-center straight transport
`W_e(U)`. The relative holonomy is exactly a cover-closed loop of length at
most `18*rho`, including bonds crossing a torus seam. Its unweighted summed
squared error `A` therefore satisfies `E[A] <= N*(18*rho)^4*M_G(beta,r)`.
For every actual site/bond tag choice, the prediction error obeys

```text
distance(prediction(U,t,e), W_e(U))^2 <= 1600*(R_source+R_target)+8*A,
outer_probability(any tag error >= s) <= D(P,l)*M_G(beta,r)/s^2,
D(P,l) = 3200*K(P,l)+8*N*(18*rho)^4.
```

For each fixed patch and positive error tolerance, this tail tends to zero
uniformly over compatible coarse/fine tori, the chosen coarse bond, and kernel
choices. All frame and predictor branches are covered, without a uniqueness
or measurability hypothesis on the selected frames. `W_e(U)` is a random
open transport with the required endpoints; this result measures the
prediction's error relative to it. The tail is for one bond at a time, with
a common bound over bonds. It does not control a simultaneous event over all bonds.

[WilsonKernelNoise.lean](WilsonKernelNoise.lean) extends the estimate to the
actual noisy output. For the kernel penalty `kappa>0`, the normalized
single-bond noise has squared-chord moment at most

```text
N_G(beta,kappa,r) = r^2-2*log(q_G(r))/(beta*kappa).
```

The proof bounds its partition function on a Haar ball and uses Jensen's
inequality. Product integration identifies this law with the exact single-bond
marginal of `StepData.noise`, retaining all normalizers and unused bonds.
Writing `outputError(U,e)` for the integral of
`density(beta,U,V)*distance(V_e,W_e(U))^2` against the actual coarse Haar prior,
the kernel-averaged error satisfies

```text
E_Wilson[outputError(U,e)] <= 2*N_G(beta,kappa,r)+2*D(P,l)*M_G(beta,r).
```

The inner integral is proved integrable for every input; the outer Wilson
integral is proved measurable, integrable, and bounded by four under the
existing `Patch.Branches` contract. For arbitrary kernel choices this
contract remains explicit: it gives frame/predictor uniqueness on their
minimizing branches and nonempty eligible axial frames.

The final theorem also supplies **proved viable choices**. The upstream
`YM.Axial.viable` constructs one common kernel at any prescribed positive
penalty, valid for every patch. The new `viable_kernel_mean_error` applies
the estimate to those choices. For each fixed patch and requested accuracy,
the actual noisy-output mean squared error tends to zero uniformly in
compatible volumes and the chosen bond. For families of varying kernels,
the corresponding theorem requires a fixed positive lower bound on their
penalties. The coupling threshold may depend on the patch and penalty.

[PushedLaw.lean](PushedLaw.lean) constructs the actual output probability for
**any input probability measure**. Its density is the input expectation of
the original `StepData.density`; on density inputs it equals the existing
upstream `StepData.push` exactly. Normalization, measurability, joint
integrability, and the continuous-observable Fubini identity are proved.
The output need not have Wilson form.

[CoarsePlaquetteGeometry.lean](CoarsePlaquetteGeometry.lean) identifies a
plaquette of the center-path reference field with a fine rectangle of length
`4*L` closed on the integer cover. This includes torus seam crossings and
retains repeated edges. [PushedPlaquetteMoments.lean](PushedPlaquetteMoments.lean)
extends the loop, route, connector, and prediction moment bounds to arbitrary
input probabilities. If every input plaquette has squared-chord moment at
most `M>=0`, every plaquette under the **actual pushed probability** satisfies

```text
M_out <= A(P,l)*M + 64*N,
A(P,l) = 512*L^4 + 64*D(P,l) > 1,
N = penaltyMoment(G,S,beta).
```

Here `N` is the exact normalized noise moment; for positive coupling it has
the noise-envelope bound above. The factor `512*L^4` comes from the fine
rectangle, and the remaining terms control the four coarse-link errors.
Normalization still uses the explicit branch contract for arbitrary kernels.

[PushedIteration.lean](PushedIteration.lean) applies this to every valid finite
chain of compatible coarse/fine lattices. The chain carries the actual steps,
couplings, and route orders. Every intermediate output is a probability, with
plaquette moments bounded by the recursively defined budget
`B_0=M`, `B_(j+1)=A_j*B_j+64*N_j`. The Wilson input bound supplies `M` without
an extra moment assumption. `viable_chain_bound` supplies one proved viable
kernel at any prescribed positive penalty, covering every finite chain using
that kernel. No intermediate Wilson-form assumption is required.

The budget is proved nonnegative and at least its starting value. This says
the **upper bound amplifies**, not that the actual moments grow. It does not
give smallness uniformly in the number of steps, normalized covariance
contraction, or a mass gap.

[LocalKernelNoise.lean](LocalKernelNoise.lean) supplies a different estimate
for correlations: the exact marginal noise and density on any finite link
support `A`. Unused links integrate to one. For `beta>=0`, `k=card(A)`, and
`eta=exp(-2*beta*kappa*k)`, the actual local density obeys
`eta*localDensity(W,v) <= localDensity(U,v)` for all inputs `U,W` and local
outputs `v`. The partition functions cancel. This comparison survives the
actual mixtures over site and bond tags and depends on support size rather
than total volume.

[KernelVarianceContraction.lean](KernelVarianceContraction.lean) turns that
comparison into a bound using the **actual output variance**. For any input
probability `mu`, write `nu` for its actual pushed law and
`TF(U)=integral density(beta,U,V)*F(V) dprior(V)`. Every continuous observable
`F` supported on `k` links satisfies

```text
Var_mu(TF) <= (1-exp(-2*beta*kappa*k))*Var_nu(F).
```

All centering, square integrability, and changes of measure are proved. The
coefficient lies in `[0,1)`. In particular, the gauge-invariant observable
`F(V)=G.price(faceValue(V,p))` has the common coefficient
`1-exp(-8*beta*kappa)`, independently of total lattice volume. Repeated edges
on small tori are handled by a support with cardinality at most four.
Arbitrary kernel choices retain the `Branches` contract; the previously
proved common viable choices satisfy it.

This is loss of variance under conditional expectation across one blocking
channel, a form of the
[strong data-processing viewpoint](https://people.lids.mit.edu/yp/homepage/data/simple-IMA.pdf).
The formal proof is derived from the actual kernel rather than importing an
information-theoretic theorem. Its coefficient approaches one as
`beta*kappa*k` grows. Furthermore, the exact covariance identity is

```text
Cov_nu(F,H) = Cov_mu(TF,TH) + E_mu[T(F*H)-TF*TH].
```

The second term is residual conditional covariance. It remains necessary for
general observables. The variance theorem alone does not establish spatial
exponential decay or a uniform weak-coupling contraction.

[FiniteProductSeparation.lean](FiniteProductSeparation.lean) and
[ProductNoiseSeparation.lean](ProductNoiseSeparation.lean) now supply exact
factorization for disjoint coordinates under finite product weights and the
actual product noise. [KernelConditionalSeparation.lean](KernelConditionalSeparation.lean)
applies them to both levels of the actual tags. Write `endpoints(A)` for all
source and target sites of links in `A`, using the actual periodic lattice.
For continuous observables supported on `A` and `B`, with
`Disjoint (endpoints A) (endpoints B)`, it proves

```text
T(F*H)(U) = TF(U)*TH(U)                  for every fine input U,
Cov_nu(F,H) = Cov_mu(TF,TH)              for every input probability mu.
```

The proof first factors noise, then averages bond tags conditional on site
tags, and finally factors the site-tag average. Endpoint separation removes
shared frame tags. Disjoint links alone are not assumed sufficient. There
is no independence or Wilson-form assumption on the input field.

[SeparatedPlaquetteContraction.lean](SeparatedPlaquetteContraction.lean)
combines this exact transport with the variance estimate and the L2
Cauchy–Schwarz inequality. For plaquette prices `F_p,F_q` whose endpoint
supports are disjoint, it proves

```text
Cov_nu(F_p,F_q)^2 <= (1-exp(-8*beta*kappa))^2 * Var_nu(F_p)*Var_nu(F_q).
```

The squared statement includes zero variances. When both variances are
positive, the absolute correlation is at most `1-exp(-8*beta*kappa)<1`.
This is uniform in ambient volume and retains repeated-edge tori. The bound
does not improve as separation grows, and its coefficient approaches one
at weak coupling, so it does not establish a mass gap.

[BoundedKernelTransfer.lean](BoundedKernelTransfer.lean) extends the exact
expectation identity, centering, variance contraction, and covariance
decomposition to **bounded measurable** real observables. It identifies
`kernelMean` exactly with the real form of the upstream complex `back`.
[BoundedLocalCovariance.lean](BoundedLocalCovariance.lean) connects this to
upstream `Interior`: bounded measurable gauge-invariant functions local on
site sets. A measurable extension by identity links gives their finite-link
representation, without assuming continuity of transferred observables.

The audited upstream
[UVStress locality module](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Next/UV_STRESS/Insides.lean)
proves that transfer takes support `A` to

```text
shadow(S,A) = { wrap(z)+embed(x) : x in A, z in box(9*patch.radius) }.
```

This includes actual selected frames, both endpoint tags, and torus wrapping
under the viable `Branches` contract. Disjoint site supports give exact
conditional factorization in this closed observable class.

[LocalCovarianceIteration.lean](LocalCovarianceIteration.lean) now proves
finite iteration on the actual successive probability laws. Let `A_j,B_j`
be the recursively transferred site supports, and let `k_j(A)` count all
links with both endpoints in `A_j`. If the supports remain disjoint at every
factorization step and all couplings are nonnegative, then

```text
loss(A) = product_j (1-exp(-2*beta_j*kappa_j*k_j(A)))
Cov_output(F,H)^2 <= loss(A)*loss(B)*Var_output(F)*Var_output(H).
```

The proof transports covariance exactly and multiplies the proved variance
bounds. All support changes and coefficients remain explicit; it assumes no
Wilson form for intermediate laws.

There is also a proved limitation of these coefficients. With fixed
`beta,kappa>=0`, if `2*beta*kappa>=log(2)` and `k_j>=j+2`, then

```text
product_(j<n) (1-exp(-2*beta*kappa*k_j)) >= 1/2     for every finite n.
```

The proof bounds the retained constants by `2^(-j-2)`, whose sum is at most
`1/2`. This is a lower bound on the **upper-bound coefficient**, not on actual
correlations. It does not assert that every chain has these support sizes.
It shows why repeatedly applying this estimate in that growth regime cannot
force decay. An improved estimate using the actual input law or additional
observable structure is needed; further formal iteration alone will not
resolve it.

[QuadraticNoiseComparison.lean](QuadraticNoiseComparison.lean) supplies a
sharper comparison that retains the actual displacement of predictions.
For the normalized product-noise densities `p_Q,p_R` on any finite support,
write `alpha=beta*kappa` and `E(Q,R)=sum_e d(Q_e,R_e)^2`. For `beta>=0`,

```text
chiSquare(p_Q || p_R) = integral (p_Q-p_R)^2/p_R
                     <= exp(alpha*E(Q,R))-1.
```

The proof starts with the dimension-independent unitary-matrix inequality
`price(v*u)+price(v*u^-1)-2*price(v) <= chord(u)^2`. It compares
`p_Q^2/p_R` to the normalized noise centered at `Q*R^-1*Q`, coordinate by
coordinate; this reflected center stays in the same group. Product
normalization removes unused links. The result holds for every upstream
`Gauge`, without an abelian reduction or a Gaussian approximation.

The same module proves the actual tag-mixture bound

```text
chiSquare(localDensity_U || p_R)
  <= sum_t likelihood(U,t)*exp(alpha*E(prediction(U,t)|A,R))-1.
```

All site and bond tags retain their original weights. The earlier geometric
estimates give `E(prediction,R) <= 2*C(U)+2*E(centerTransport(U),R)`, where
`C(U)=sum_(e in A) predictionCost(U,e)`. For the input-dependent choice
`R=centerTransport(U)|A`, the sharper bound is `exp(alpha*C(U))-1`.
The center transport is not assumed close to a fixed configuration.

[NoiseObservableComparison.lean](NoiseObservableComparison.lean) connects
this to bounded measurable observables: for any real center `a`, the squared
difference between actual local kernel expectation and reference-noise
expectation is at most the displayed mixture bound times
`E_R[(F-a)^2]`. Integrability and weighted Cauchy–Schwarz are proved. This
reference variance is not yet variance under the actual pushed law.

[PairwiseVarianceTransfer.lean](PairwiseVarianceTransfer.lean) and
[LocalPairwiseContraction.lean](LocalPairwiseContraction.lean) remove the
separate reference-variance comparison from this route. For any input
probability `mu`, actual local kernel `K`, and bounded measurable real
observable `F` on the selected links, they prove

```text
Var_mu(TF) <= D_mu(K) * Var_(pushed mu)(F),
D_mu(K) = E_(U,W independently drawn from mu)[chiSquare(K_U || K_W)]
        <= E_(U,W)[sum_(t,s) likelihood(U,t)*likelihood(W,s)
             * exp(beta*kappa*E(prediction(U,t)|A,prediction(W,s)|A)) - 1].
```

Cauchy–Schwarz is applied jointly over the second input and the noise
configuration, with the observable centered at the true output mean. Its
second factor is exactly the actual output variance. The positive density
floor is used to prove integrability of inverses; it does not appear in
`D_mu(K)`. Both input integrals and all original tag weights are retained.

[AlignedPairwiseVariance.lean](AlignedPairwiseVariance.lean) and
[GaugeAlignedContraction.lean](GaugeAlignedContraction.lean) allow replacing
`W` in both costs by `gauge(g(U,W),W)` for **any measurable** fine gauge choice
`g` and any gauge-invariant observable `F`. The original input law is unchanged.
The actual upstream gauge-covariant transfer preserves the first and centered
second moments pointwise. Thus no input-law gauge invariance, independence of
the gauge choice, or measure-preserving selection assumption is needed.
This proves that adaptive alignment is permitted; it does not construct a
choice with small cost.

[ConditionalPairwiseVariance.lean](ConditionalPairwiseVariance.lean) and
[NormalizedGaugeContraction.lean](NormalizedGaugeContraction.lean) sharpen
the coefficient further. Centering at each input's own conditional mean gives

```text
Var_mu(TF) <= D * E_mu[Var_(K_W)(F)]
          = D * (Var_(pushed mu)(F) - Var_mu(TF)),
Var_mu(TF) <= [D/(1+D)] * Var_(pushed mu)(F).
```

Here `D` is the averaged gauge-aligned chi-square cost. It can also be
replaced by the proved two-input, two-tag exponential upper bound `C`, giving
`C/(1+C)`. Both costs are finite and nonnegative at each finite support and
coupling. The factor lies in `[0,1)`. Crucially, a **uniform finite upper bound**
on `C` would suffice for uniform contraction; `C<1` is unnecessary.

[TransportGaugeAlignment.lean](TransportGaugeAlignment.lean) now constructs
a relative gauge from any continuous fine-site frame `a(U,x)`:
`g(U,W,x)=a(U,x)^-1*a(W,x)`. It exactly aligns the two associated flat
references, preserving the actual prediction and likelihood covariance.
Define

```text
R_a(U,e) = a(U,embed(src(e))) * centerTransport(U,e)
           * a(U,embed(tgt(e)))^-1,
Gamma_a(U) = 4*sum_(e in A)[predictionCost(U,l,e) + chord(R_a(U,e))^2],
M = E_mu[exp(beta*kappa*Gamma_a(U))].
```

The module proves `Gamma_a>=0`, continuity, the two-tag shift bound
`E(prediction(U,t),prediction(gauge(g(U,W),W),s)) <= Gamma_a(U)+Gamma_a(W)`,
and the actual averaged exponential-cost bound `C<=M^2-1`. Since `M>=1`,
the resulting contraction factor is **`1-M^-2`**. Only one-input exponential
moment control remains in this comparison; there is no new reference law
or independence assumption on the original field. The product identity
uses two independent copies of its actual probability law.

[PathFrameCurvature.lean](PathFrameCurvature.lean) supplies an explicit frame:
transport from base `b` to `x` along the fixed coordinate route from `0`
to `lift(x-b)`. The frame is continuous and `Gamma` is gauge invariant.
For each selected edge, its residual equals the holonomy of a specified
cover-closed loop **provided the centered lifts of its endpoints differ by
exactly the block displacement**. This condition is proved whenever source
coordinates have absolute value at most `r` and `finePeriod>2*(r+L)`.
Torus-winding loops are not silently treated as contractible.

Every compatible residual has a configuration-independent plaquette filling.
If both endpoints are within lift radius `r`, its loop length is at most
`8*r+L`. For any input law with plaquette squared-chord moments at most `m`,

```text
E_mu[Gamma] <= pathGeometry*m,
pathGeometry <= 4*card(A)*(predictionGeometry + (8*r+L)^4).
```

The geometric constant is independent of ambient period; its support and
radius dependence remains explicit. A source-only radius bound uses `r+L`
in the displayed coefficient. The actual Wilson plaquette bound supplies
`m=plaquetteEnvelope`; the arbitrary-law theorem also applies to evolved
probabilities whose plaquette moments are controlled.

[WilsonExponentialObstruction.lean](WilsonExponentialObstruction.lean)
now proves a necessary condition for this moment target. For any continuous
cost `C` on an actual finite Wilson lattice,

```text
M_beta = E_Wilson[exp(beta*kappa*C)]
       = Z_beta^-1 * integral exp(beta*(kappa*C-energy)) dprior.
```

If even one configuration has `energy < kappa*C`, continuity and full support
of product Haar measure give `M_beta >= c*exp(beta*delta)` for some
`c,delta>0` and every `beta>=0`. The proof includes `Z_beta<=1`.
Consequently, a bound uniform over nonnegative coupling requires
`kappa*C(U)<=energy(U)` for every configuration. Small first moments do not
supply this condition or a uniform exponential moment.

[SU2ConstantField.lean](SU2ConstantField.lean),
[SU2RouteCostGrowth.lean](SU2RouteCostGrowth.lean), and
[SU2MajorantObstruction.lean](SU2MajorantObstruction.lean) give an exact
counterexample to the **uncapped sum-based** moment target over general
permitted steps. In the actual determinant-one subgroup of 2-by-2 unitary
matrices, take constant links `a=diag(i,-i)`, `b=[[0,1],[-1,0]]`, `1`, `1`.
A family of distinct route pairs has holonomy `-I`, with squared chord `4`.
For patch radius `R`, any continuous frame and nonempty selected support,

```text
Gamma(U) >= 51200*(floor(R/2)+1)*(R+1)^4,
energy(U) <= 12*finePeriod^4.
```

Fix any kernel, including an actual viable kernel at any prescribed positive
penalty. The family `L=3`, `J=j+4`, `R=3*(j+7)`,
`coarsePeriod=100*(j+8)`, `finePeriod=300*(j+8)` satisfies
`100*(R+1)<=finePeriod`; both periods are divisible by four. For sufficiently
large `j`, the strict excess criterion applies. Its uncapped path moment is
unbounded as coupling grows, for every nonempty selected support and every
path-frame basepoint.

This is a failure of this particular upper bound. It does not prove that
the actual chi-square cost diverges, that actual correlations remain large,
or that the mass gap fails. The family consists of admissible individual
steps; a realization as an entire fixed `Calendar`, or a failure along its
specified running-coupling diagonal, is not asserted.

[CappedTransportAlignment.lean](CappedTransportAlignment.lean) first repairs
the pointwise blowup by using the exact squared chord diameter:

```text
GammaCap(U) = 2*sum_(e in A)
  min(2*predictionCost(U,e)+2*chord(R_a(U,e))^2, 4),
0 <= GammaCap <= Gamma,        GammaCap <= 8*card(A).
```

This still controls the aligned shift and gives the actual-kernel variance
factor `1-MCap^-2`, where `MCap=E_mu exp(beta*kappa*GammaCap)`.
Capping a sum does not remove its repeated-route contributions before
saturation, so this alone is not a uniform-moment argument.

[MaxRoutePrediction.lean](MaxRoutePrediction.lean) removes that multiplicity
before capping. Let `Rmax` be the maximum squared axial route holonomy over
patch point pairs and route orders, and `Amax` the maximum squared axial
connector error. Each is continuous, nonnegative, at most `4`, and at most
its previous sum. The route maximum is gauge invariant. For the **actual**
frames and predictions, on both branches and for every tag,

```text
frameError^2 <= 100*Rmax,
predictionError^2 <= Cmax
  = 1600*(Rmax_source+Rmax_target)+8*Amax <= 12832,
Cmax <= predictionCost.
```

[MaxCappedAlignment.lean](MaxCappedAlignment.lean) carries the improved cost
through the full comparison. Replace `predictionCost` by `Cmax` in `GammaCap`
to define `GammaMaxCap`. Then

```text
0 <= GammaMaxCap <= GammaCap <= Gamma,
GammaMaxCap <= 8*card(A),
MMaxCap = E_mu exp(beta*kappa*GammaMaxCap),
Var_mu(TF) <= (1-MMaxCap^-2)*Var_(pushed mu)(F).
```

The theorem retains the original tag weights, actual pushed law, branch
contract, and bounded measurable local gauge-invariant observables.
`MMaxCap<=MCap` is proved. Repeating a route with the same error cannot
inflate either maximum. The maximum over longer and more numerous distinct
routes, residual loops, and growing supports still needs control.

The general uniform-moment target for this repair is now **refuted**, too.
[SU2Circle.lean](SU2Circle.lean),
[SparseWilsonEnergy.lean](SparseWilsonEnergy.lean),
[AxisLineTransport.lean](AxisLineTransport.lean),
[AxisLinePatch.lean](AxisLinePatch.lean), and
[MaxMomentObstruction.lean](MaxMomentObstruction.lean) construct an exact
periodic-line witness. Set `g=diag(exp(i*pi/R),exp(-i*pi/R))`, and put `g`
on the `f` links of one complete axis-0 line, with identity on all other
links. The matrix proof uses the equivalent sine/cosine expression. Then

```text
g^R = -I,                       chord(g)^2 <= (pi/R)^2,
energy(U) <= 48*f*(pi/R)^2,
routeMaximum at the origin >= 4,
GammaMaxCap(U) >= 8.
```

The route identity uses the actual patch point `(R,1,0,0)` and center,
the actual torus expansion, and the original path ordering. The cost bound
holds for every frame and every selected support containing the origin
edge. The action estimate follows from a proved general bound
`energy(U)<=48*sum_edges chord(U_e)^2` and an exact count of the `f`
nonidentity line edges.

In the same admissible family `100*(R+1)<=f<=200*R`, the action is at most
`9600*pi^2/R`. For every fixed positive kernel penalty, some sufficiently
large patch therefore has `energy(U)<kappa*GammaMaxCap(U)`. For every
continuous frame and support containing the origin edge, the corresponding
Wilson moment grows at least as `c*exp(beta*delta)`, for some `c,delta>0`.
The final theorem supplies actual viable branches at any prescribed positive
penalty. Thus neither removing repeated-route multiplicity nor capping the
cost yields the required general uniform moment.

This is an obstruction to the surrogate cost, not to the actual kernel or
mass gap. No realization as an entire fixed `Calendar` or failure along a
specified running-coupling diagonal is asserted. The periodic-line proof
uses an action **upper bound**; it does not certify the earlier exploratory
finite-segment formula `energy=6*R*price(g)`. That separate calculation remains
marked as historical, unverified evidence in the
[candidate record](../../data/yang_mills_route_cost_candidates.json).

[CoupledTagComparison.lean](CoupledTagComparison.lean) instead compares the
actual tag mixtures. For any nonnegative array `p(t,s)` whose row sums are
`likelihood(U,t)` and column sums are `likelihood(W,s)`, it proves

```text
chiSquare(K_U || K_W) <= C_p(U,W),
C_p = sum_(t,s) p(t,s)*exp(beta*kappa*
        sum_(e in A) d(prediction(U,t)_e,prediction(W,s)_e)^2)-1.
```

The proof uses weighted quadratic-over-linear convexity and the original
normalized product noise. Independent tags recover the earlier comparison.
Diagonal matching gives exactly zero cost for identical inputs, before any
additional gauge displacement.

[CoupledTagVariance.lean](CoupledTagVariance.lean) permits any measurable
family of these couplings alongside the existing adaptive fine-input gauge.
Gauge covariance preserves the tag marginals. For the average aligned cost
`C` under two independent draws of the actual input law,

```text
Var_mu(TF) <= [C/(1+C)]*Var_(pushed mu)(F).
```

The theorem includes joint measurability and integrability, and retains the
original blocking kernel, pushed law, branch contract, and bounded measurable
local gauge-invariant observables.

[CommonTagCoupling.lean](CommonTagCoupling.lean) supplies an explicit
measurable choice. With `u_t=likelihood(U,t)`, `v_t=likelihood(W,t)`, define

```text
d_t = min(u_t,v_t),   rU_t=u_t-d_t,   rW_t=v_t-d_t,
m = 1-sum_t d_t,
p(t,s) = indicator(t=s)*d_t + rU_t*rW_s/m.
```

The residual term is zero when `m=0`; this case is proved separately in the
marginal calculation. The coupling is nonnegative, has the exact original
marginals, is measurable in both inputs, and becomes diagonal matching at
identical inputs. `local_variance_shared` applies the normalized variance
bound to this constructed choice.

This coupling is not asserted to minimize the exponential cost or to beat
independent tags for every pair. Its zero self cost does not bound its
average under the Wilson or evolved laws. The next target is a uniform
bound on the actual coupled cost, with suitable alignment and support
control, or a stronger observable-specific estimate. Separation scheduling
and the physical-time/continuum bridge are still needed. No mass gap is
proved.

The next refinement uses the **actual weighted frames and loop observables**.
[EligibleFrameEnergy.lean](EligibleFrameEnergy.lean) proves that a fallback
frame with nonzero mass satisfies the upstream eligibility bound. Its
internal squared-link cost, also averaged with the original `frameMass`, is
at most `2*axial_factor*(2*R+1)*facesum(U)`. Nonzero joint likelihood implies
the required site-frame support condition. Here `facesum` sums chord lengths,
not squared lengths; this does not supply the required exponential moment.

[TagGaugeKernel.lean](TagGaugeKernel.lean) permits a separate measurable
coarse-site gauge `k(U,t)` for every sampled prediction. The mixture keeps
the original likelihoods. Its expectations agree with the original channel
for every bounded measurable local gauge-invariant observable, including
every centered square. The full output densities need not agree.
Reanchoring each frame at a fixed patch point gives an explicit measurable
example; both predictor branches transform correctly and `predictorMass`
remains unchanged.

[TagGaugeComparison.lean](TagGaugeComparison.lean) and
[TagGaugeVariance.lean](TagGaugeVariance.lean) carry these representatives
through the coupled chi-square estimate and the original-law variance bound
`Var_mu(TF) <= C/(1+C)*Var_(pushed mu)(F)`. Here `C` averages the exponential
shift cost of the separately gauged predictions with any measurable coupling
of the original tags. The common-tag coupling supplies a concrete instance.

[PlaquetteTagGauge.lean](PlaquetteTagGauge.lean) makes the geometric reduction
exact on every coarse torus with `1 != 0`. A continuous tree gauge sets three
links of a plaquette to one and the fourth to the inverse loop holonomy.
For a gauge-invariant observable supported on that plaquette, the same
normalized variance bound therefore uses

```text
C_loop = E_(U,W iid mu) [sum_(t,s) p(U,W;t,s)
  *exp(beta*kappa*[d(face(prediction(U,t)),face(prediction(W,s)))]^2)-1].
```

where the exponent is `beta*kappa` times the **squared distance**. The three
tree-link contributions vanish exactly. This does not optimize the residual
relative conjugation of the two holonomies. The remaining analytic problem
is a uniform bound on this actual predicted-loop cost under Wilson and
evolved laws, followed by control for enough observables and growing
supports, separation scheduling, and the physical-time/continuum bridge.
Neither eligibility nor the gauge reduction proves that bound or a mass gap.
That connector cancellation and the nonlinear predictor error now have an
explicit bound. [ConnectorLoopGeometry.lean](ConnectorLoopGeometry.lean)
shows that, at a common sample point `y`, the connector field is a coarse
gauge transform of the unframed block transports. Its plaquette chord is
exactly that of the translated fine-field `L` by `L` rectangle. Let `R(U,q)`
be the average squared chord of these rectangles with the original patch
weights; `0 <= R <= 4`.

[PredictorDispersion.lean](PredictorDispersion.lean) defines the normalized
weighted pair dispersion

```text
D(Y) = sum_y weight(y)*bondCost(Y,Y(y))
     = sum_(x,y) weight(x)*weight(y)*price(Y(x)*Y(y)^-1).
```

It is continuous, lies in `[0,2]`, and bounds the minimum bond cost from
above. On the minimizing predictor branch, the weighted squared error
between the prediction and the connector samples is at most `2*D(Y)`.
Fallback implies `D(Y) >= predictor_cut`, so its bounded loop error can
be charged to the same dispersion.

[PredictionLoopBound.lean](PredictionLoopBound.lean) proves, for **every**
site tag `r` and bond tag `b`, on all predictor branches,

```text
B(U,r,q) = sum over the four plaquette edges e of D(connector(U,r,e)),
K = 16 + 4/predictor_cut,
C(U,r,q) = 2*R(U,q) + K*B(U,r,q),
chord(face(prediction(U,(r,b)),q))^2 <= C(U,r,q).
```

When all four predictors use their minimizing branch, `16` suffices in
place of `K`. The bound uses normalized averages and actual connectors;
there is no maximum over patch points. It is measurable under `Branches`,
nonnegative, and at most `8+8*K`.

[WeightedLoopMoment.lean](WeightedLoopMoment.lean) retains the actual frame
weights in the resulting target:

```text
M = E_mu sum_r [product_x frameMass(U,x,r(x))]
                *exp(2*beta*kappa*C(U,r,q)).
```

The bond tags sum out exactly. Independent comparison tags give averaged
loop cost at most `M^2-1`, hence the original kernel satisfies
`Var_mu(TF) <= q(M^2-1)*Var_(pushed mu)(F)` for bounded measurable
gauge-invariant plaquette observables, where `q(D)=D/(1+D)`.
The finite moment and `M>=1` are proved. Its elementary upper bound still
grows exponentially in `beta`; no uniform bound is established. Controlling
the weighted connector dispersion and rectangle fluctuations under the
actual evolved laws is now the concrete analytic target. Support growth,
separation scheduling and the physical-time/continuum bridge remain open.

[SmoothedRectangleAction.lean](SmoothedRectangleAction.lean) controls the
raw rectangle term by the total Wilson action without a block-size factor:
if `2*patch.radius < finePeriod`, then

```text
weight(y) <= 1/card(Small) = L^(-4),
R(U,q) <= 512*energy(U).
```

The weight bound follows by forgetting one roll: its value is determined
by the other rolls and their prescribed sum. The four-dimensional small
block has exactly `L^4` points. Injective translations of the patch into
the torus and the existing loop filling bound then cancel the `L^4` loss.
The buffer condition follows from `Calendar.Fits.fitsPatch`. The constant
does not depend on `L`, `J`, or the period. This is a bound by the **total**
action; it does not bound the required moment uniformly in volume.

The same module proves a necessary condition that tests the new target:

```text
M >= exp(4*beta*penalty*E_mu R).
```

This holds for every input probability, `beta>=0`, and the original branch
contract. It uses `C>=2R`, the actual normalized tag weights, and Jensen's
inequality. A bounded `M` therefore requires bounded `beta*E_mu R` along
the trajectory. The estimate cannot exploit cancellations lost by taking
the squared chord before averaging.

A [Gaussian comparison diagnostic](../../scripts/probe_yang_mills_gaussian_rectangles.py)
tests that loss of cancellation. Its [record](../../data/yang_mills_gaussian_rectangle_diagnostic.json)
is **not** a nonabelian Wilson simulation or a Lean proof of a Gaussian-to-YM
comparison. In this model the real link potential has covariance
`delta_mu_nu*(-Delta)^+/beta`, with constant modes removed. For a
nonwrapping `L`-square, the conserved loop current has squared norm `4L`.
Since lattice-Laplacian eigenvalues are at most `16`, its Gaussian
circulation `theta` has variance at least `L/(4*beta)`. Commuting SU(2)
phases have squared chord `2*(1-cos(theta))`. Translation invariance makes
the expectation of `R` independent of the normalized sampling weights.
Consequently this comparison law gives

```text
E R >= 2*(1-exp(-L/(8*beta))),
log M >= 8*beta*penalty*(1-exp(-L/(8*beta))).
```

The latter diverges when both `L` and `beta` diverge, independently of `J`.
This obstructs the majorant for this Gaussian comparison law; it does not
refute it for Wilson or the actual represented histories. The finite
Fourier checks independently construct the loop current, verify its
conservation, norm and spectrum, and compare averaging before and after
forming the loop error. At period `64`, `J=4`, increasing `L` from `3` to
`15` raises `beta*Var(theta)` from `2.30519` to `14.11584`; averaging the
real circulation first instead gives `0.02466` and `0.01827`.
The periods are diagnostic choices; the analytic lower bound holds for
every period larger than `L`, including the required patch buffers.

The Gaussian model also gives a scale-independent target after retaining
the cancellation. If `theta_bar` is the circulation averaged **before**
taking the chord, then `sigma^2=beta*Var(theta_bar)<=1`. Indeed, the squared
Fourier loop current is at most `L^4*lambda(k)`. Parseval and contraction
of the maximum weight under convolution give
`mean_k |weight_hat(k)|^2=sum_y weight(y)^2<=L^-4`, also for periodic folded
weights. Gaussian integration and `2*(1-cos(t))<=t^2` then give, for
`0<penalty<1/8`,

```text
E exp(4*beta*penalty*chord(exp(i*theta_bar))^2)
  <= (1-8*penalty)^(-1/2).
```

This analytic comparison calculation and its finite Fourier checks are
not Lean verified. They concern a Gaussian proxy, not the actual predictor
or a mass-gap conclusion.

The next analytic task is to retain cancellation inside the actual
nonlinear predictor before bounding its plaquette curvature. The averaged
Gaussian circulation is not that predictor, and no uniform nonabelian
remainder or evolved-law estimate has been proved.

Source inspection identifies an existing starting point for that repair.
In pinned upstream `YM/PREC/Derivative.lean`, `YM.Push.lips` identifies
the actual predictor near the flat field with the nearest-group projection
of its weighted matrix mean, and `YM.Push.prices` computes its derivative.
`YM/PREC/FrameResponse.lean` defines that derivative's scalar matrix as
`probe = mean + d0*fixRoot`. Thus `d1*probe = d1*mean` by `d1*d0=0`:
the frame contribution cancels at linear order. The sampling filter is
identified by `YM.Next.Free.pays_roll` in `Next/FREE_KERNELS/PatchMean.lean`.
These inspected upstream results are not new endpoints in this replay.
`YM.AnalyticBridge.LocalGaussianLaws.Remote.transfer_cost` in
`AnalyticBridge/LOCAL_GAUSSIAN_LAWS/NearJet.lean` supplies a nearby derivative
bound with constants and radius uniform over periods **for fixed `P,K`**.
Its quantifiers do not give uniform control as `L,J` grow. The concrete
remaining step is a nonlinear curvature remainder estimate retaining the
averaging cancellations, with constants compatible with the selected
calendar, plus probability control of configurations outside that regime.

There is now an exact nonlinear SU(2) improvement of the deterministic
bound, using the original predictors and tags.
[SU2QuaternionBridge.lean](SU2QuaternionBridge.lean) constructs explicit
quaternion coordinates for the actual determinant-one matrix gauge and
proves preservation of products, inverses, price and normalized chord.
Every unit quaternion decodes to this gauge; no surjectivity assumption is
introduced. [QuaternionWeightedMean.lean](QuaternionWeightedMean.lean)
then proves, for the actual connector mean `m=sum_y weight(y)*encode(Y(y))`,

```text
D(Y) = 1-||m||^2,
m = ||m|| * encode(best(Y)),
||m-encode(best(Y))|| = 1-||m|| <= D(Y).
```

The identities include the zero-mean case and do not assume uniqueness.
[QuaternionLoopCancellation.lean](QuaternionLoopCancellation.lean) uses
an exact six-covariance expansion to show

```text
||mean(a*b*c*d)-mean(a)*mean(b)*mean(c)*mean(d)||
  <= (3/2)*(Var_w(a)+Var_w(b)+Var_w(c)+Var_w(d))
```

for norm-at-most-one quaternion fields with common nonnegative normalized
weights. Multiplication remains ordered throughout; no commutative
approximation is used. Combining this with the normalization identity gives
the [actual loop bound](AveragedPredictionLoop.lean). Put

```text
L_y = face(connectorField(U,r,y),q),
A(U,r,q) = ||sum_y weight(y)*encode(L_y)-1||^2,
B2(U,r,q) = sum over the four edges e of D(connector(U,r,e))^2.
```

Exactly `A=R-D(loopSamples)`, so `0<=A<=4`. On the all-minimizing predictor
branch, the actual predicted squared loop chord is at most `2*A+50*B2`.
On every branch and for every site and bond tag it is at most
`Cavg=2*A+(50+4/predictor_cut^2)*B2`. Fallback is retained and paid using
`D>=predictor_cut`. The bound is measurable under `Branches`, nonnegative,
and at most `8+16*(50+4/predictor_cut^2)`.

[AveragedLoopMoment.lean](AveragedLoopMoment.lean) carries this cost through
the original-law variance comparison. With
`Mavg=E_mu sum_r frameWeight(U,r)*exp(2*beta*penalty*Cavg(U,r,q))`, the
original bond tags sum out exactly. Independent comparison tags yield
averaged loop cost at most `Mavg^2-1`, hence
`Var_mu(TF)<=q(Mavg^2-1)*Var_(pushed mu)(F)` for the same bounded measurable
gauge-invariant plaquette observables on a nontrivial coarse torus.

This retains averaging before the norm and replaces the linear connector
dispersion error by squared dispersion. It is specific to the explicit
SU(2) gauge, and is not claimed to improve the older bound pointwise on
every configuration. No uniform moment or mass gap follows yet. The
averaged group-valued loop is also different from the Gaussian average of
real circulation: its radial bias remains. The Gaussian diagnostic now
records the further lower bound

```text
log Mavg >= 4*beta*penalty*(1-exp(-L/(8*beta)))^2.
```

Its derivation uses invariance of the real quaternion component under the
connector frame conjugations and Jensen. For `L/beta -> 0`, this lower
exponent is asymptotic to `penalty*L^2/(16*beta)`. This is an analytic
Gaussian comparison diagnostic, not a Lean-verified Wilson/evolved-law
obstruction or an upper bound. It identifies a scale relation that still
needs attention, alongside moment control of `A` and `B2`, evolving laws,
support growth, separation scheduling, and the continuum limit.

The radial part can now be removed from the deterministic loop term.
[DirectionalPredictionLoop.lean](DirectionalPredictionLoop.lean) puts
`M=sum_y weight(y)*encode(L_y)` and defines

```text
H = chord(M/||M||)^2                         when M != 0,
H = 4                                      when M = 0,
Cdir = 2*H + (200+4/predictor_cut^2)*B2,
Cref = min(Cavg,Cdir).
```

Here the chord on a unit quaternion is its distance from `1`. The actual
scalar definition is `H=2-(2-R)/sqrt(1-D(loopSamples))` when the dispersion
is not `1`, and `4` otherwise. Its equivalence to the directional formula,
measurability, and bounds `0<=H<=4` are proved. In particular, `H=0` whenever
`M=a*1` for any `a>0`: shrinking the mean radially no longer creates this
loop error. The zero case retains the full cost and needs no uniqueness
or measurable-choice assumption for a minimizing unit quaternion.

For every original site/bond tag, on every predictor branch, the actual
predicted squared loop chord is at most `Cdir` and hence at most `Cref`.
The larger coefficient `200` comes from comparing the product of the four
normalized connector means with the direction of their shared loop mean.
The exact noncommutative covariance estimate is retained. Squared connector
dispersion and the fallback penalty remain; eliminating radial error from
`H` does not eliminate them.

[RefinedLoopMoment.lean](RefinedLoopMoment.lean) proves the same original-law
variance reduction with
`Mref=E_mu sum_r frameWeight(U,r)*exp(2*beta*penalty*Cref(U,r,q))`.
It also proves `Mref<=Mavg`, with the exact original tag weights.
Thus this refinement cannot worsen the earlier certified control. Its
uniform boundedness under the actual evolving laws is still unproved.

There is a corresponding analytic check in the **fixed-frame commuting
Gaussian model**, distinct from the actual frame-dependent connector loop.
Let `Z=sum_y w_y exp(i*theta_y)`, `v=beta*Var(theta_y)`,
`m=E Z=exp(-v/(2*beta))`, and
`K=beta*||Cov(theta)||op*sum_y w_y^2`. The Fourier current bound and the
sampling-weight bound give `K<=1`, uniformly in period, `L` and `J>=1`.
Each real coordinate of `Z`, as a function of the phase vector, has gradient
norm at most `||w||2`. The standard
[Gaussian concentration theorem](https://elliotpaquette.github.io/high-dimensional-probability/lectures/11-gaussian-concentration.html)
therefore gives each centered coordinate sub-Gaussian proxy `K/beta`.
For this comparison model, our calculation yields

```text
E exp(4*beta*penalty*H) <= (1-64*penalty*K/m^2)^(-1/2),
provided 64*penalty*K < m^2.
```

Indeed, radial projection gives `H<=4*|Z-m|^2/m^2`, including the zero
case. An auxiliary one-dimensional Gaussian integral bounds the exponential
square of each centered sub-Gaussian coordinate; Cauchy–Schwarz combines
the two coordinates without assuming independence. Thus `v/beta<=B` and
`penalty<exp(-B)/64` suffice for a uniform directional moment in this model.
This condition does not require the earlier radial-bias relation
`L^2/beta=O(1)`. The diagnostic script checks the Fourier operator and
weight bounds, with the analytic moment argument explicitly **not Lean
verified**. At period `64`, `L=15`, `J=4`, `beta=225`, `penalty=.01`, its
upper bound is about `1.01546`.

This calculation does not estimate the configuration-dependent frame
conjugations in the actual `M`, the `B2` moment, or the Wilson/evolved law.
Those are the next analytic obligations. No uniform `Mref`, separation
decay, physical-time or continuum bridge, or mass gap has been proved.

In fact the remaining dispersion requirement can be stated sharply.
Both controls, and hence their minimum, are at least
`K2*B2`, where `K2=50+4/predictor_cut^2`. If `nu` denotes the normalized
joint law of the input and its original frame tags, Jensen gives

```text
log Mref >= 2*beta*penalty*K2 * sum_e (E_nu D_e)^2.
```

This is an analytic consequence of the displayed controls, not an
additional audited Lean endpoint. It makes clear that fixing the radial
loop term does not settle the full moment target. The Gaussian diagnostic
also evaluates `E D` exactly by Fourier summation for straight commuting
connectors with fixed identity frames. At period `32`, `J=4`, and `beta=L`,
`beta*(E D)^2` grows from about `.0930` at `L=3` to `.6564` at `L=15`;
at `beta=L^2` the corresponding values are `.0352` and `.0542`.
These finite values suggest a remaining scale constraint but prove no
asymptotic obstruction by themselves. A separate elementary argument now
gives the model bound, for every period `>L`, `J>=1`, and `beta>0`:

```text
E D >= (1-L^-3)*(1-exp(-L/(16*beta))).
```

Two translated length-`L` straight currents on different transverse lines
have disjoint support. Their difference has squared norm `2L` and zero
constant modes. Since every Laplacian eigenvalue is at most `16`, the
phase-difference variance is at least `L/(8*beta)`. The transverse marginal
of the sampling weight has maximum at most `L^-3`, so two independent
samples land on different transverse lines with probability at least
`1-L^-3`. The Gaussian cosine identity gives the displayed bound. The FFT
diagnostic independently checks the disjoint-current variance and collision
inequalities in its finite examples.

For the model cost with four such connectors, this yields
`log E exp(2*beta*penalty*Cref) >=
8*beta*penalty*K2*(1-L^-3)^2*(1-exp(-L/(16*beta)))^2`.
As `L/beta -> 0` and `L -> infinity`, this exponent is asymptotic to
`penalty*K2*L^2/(32*beta)`. Thus the full refined surrogate still requires
`L^2/beta` bounded along a uniform-moment scaling limit in this model,
even though its directional loop term alone can do better. This analytic
argument is not Lean verified. Its fixed identity frames are not the
actual selected frames, so it is not a Wilson or evolved-law counterexample.

Source inspection also locates a way to pay this numerical scale condition.
In pinned `YM/Price/Intent.lean`, `Delays.betaEntry` is an arbitrary
stage-indexed threshold chosen before the bar and calendar;
`Paid.pays` guarantees `betaEntry(J(m+1))<=hatBeta(m)`.
`YM/Price/Waits.lean::Wait.ready` constructs levels paying these thresholds.
`YM/Next/SCHEDULE/Post.lean::Boost` and
`Final.lean::Loaded.later` retain the corresponding scheduling obligations
under increases chosen **before** fixing the bar/wait.

For example, replace an existing threshold by
`max(oldThreshold(j),2*j*L_j^2)`. On any resulting selected history,
`History.Conv.band` bounds the actual step coupling
`beta(N,p,m+1)>=hatBeta(m+1)/2>=hatBeta(m)/2`. Consequently
`L_j^2/beta(N,p,m+1)<=1/j`, with `j=J(m+1)` and `m<N`;
the required ratio tends to zero as stages tend to infinity. This is a
source-level arithmetic inference, not a newly replayed theorem or a
retroactive change to an existing history. It does not construct a selected
history with the new moment estimates. The next task is therefore to
prove concentration and dispersion estimates with explicit geometric
constants that such an advance threshold can pay, for the actual selected
frames and evolving laws. Scheduling alone cannot supply those estimates.

The next deterministic step now works directly with the actual framed
connectors. [ConnectorGradient.lean](ConnectorGradient.lean) proves, for
every upstream gauge group, the exact local identity obtained by comparing
`Y(x+e_i)` with `Y(x)`. Multiplying by the source framed fine link on the
left and by the inverse target framed fine link on the right leaves the
holonomy around an `L`-by-`1` strip. All products remain ordered. Hence

```text
distance(Y(x+e_i),Y(x))
  <= chord(A_source(x,i)) + chord(A_target(x,i))
     + sum_{k=0}^{L-1} chord(tile(x+k*e_j,i,j)).
```

The squared version is at most three times the sum of the two framed-link
squares and `L` times the sum of strip-tile squares. Here `j` is the coarse
bond direction; coincident axes have trivial tiles. These statements hold
for every original frame tag and branch, without a frame regularity or
probability assumption.

[WeightedConnectorGradient.lean](WeightedConnectorGradient.lean) retains
the normalized sampling weights. Write `G_e,i` for their mean squared
neighbor difference of the connector, and `F_z,i` for their mean squared
framed fine-link chord at endpoint `z`, omitting nonexistent patch edges.
Under the already required size condition `2*radius<finePeriod`,

```text
weighted strip square <= 2*E/L^2,
G_e,i <= 3*(F_source,i+F_target,i) + 6*E/L^2,
F_z,i^2 <= L^-4 * Q_z,i,
```

where `E` is **total** fine Wilson action and `Q_z,i` is the unweighted
sum of fourth powers of those framed-link chords. The proof also retains
an arbitrary bound `max(weight)<=W`: the weighted strip energy is at most
`2*L^2*W*E`, and the generic weighted fourth-power estimate retains `W`.
Thus a stronger sampling estimate can be substituted without changing
the strip geometry. For every nonzero-likelihood fallback tag, actual
eligibility gives the additional checked bound
`Q_z,i<=8*axial_factor*(2*radius+1)*facesum(U_z)`.
This still grows with patch geometry; no uniform fourth-power bound is
inferred from it.

The [sampling diagnostic](../../scripts/probe_yang_mills_sampling_poincare.py)
and its [record](../../data/yang_mills_sampling_poincare_diagnostic.json)
test a possible way to combine these estimates. The actual roll weight is
the product of four one-dimensional convolutions. For a uniform `L`-point
interval, pairwise variance and path Cauchy–Schwarz give a Poincare constant
at most `L^2/8`. Tensorizing over the `4J` independent roll coordinates and
pushing forward their sums gives the analytic bridge
`Var_weight(F)<=J*L^2/8 * sum_i E_weight ||Delta_i F||^2`.
The internal-edge weights produced by this argument are at most the full
sampling weight. This argument is not yet formalized in Lean.

There is also an analytic proof of the stronger peak estimate with
`C=81`. For the centered uniform interval, put
`phi(t)=sin(L*t/2)/(L*sin(t/2))`. On `|t|<=pi/L`, the identity
`1-|phi(t)|^2=E(1-cos(t*(X-X')))` and
`1-cos(u)>=2*u^2/pi^2` for `|u|<=pi` give
`|phi(t)|^J<=exp(-J*(L^2-1)*t^2/(6*pi^2))`.
On the rest of `[-pi,pi]`, the bound is `(pi/(L*|t|))^J`.
Fourier inversion and integrating these two majorants yield

```text
max_k p_J(k)
  <= sqrt(6*pi)/(2*sqrt(J*(L^2-1))) + 1/(L*(J-1))
  < 3/(L*sqrt(J)).
```

The last step uses `L>=3`, `J>=4`, and
`sqrt(27*pi/16)+2/3<3`. Taking the product of four coordinates gives
`max(weight)<=81/(J^2*L^4)`. This is a paper argument, not yet Lean
verified; the finite numerical checks are supplementary.

Combining these sampling estimates with the local identities gives the
following analytic bound for the actual SU(2) connector, still awaiting
formal verification as a combined statement:

```text
D(connector)^2 <= (9*C/4)*Q + (18*C^2/J^2)*E^2,
Q = sum over both endpoints and all four directions of Q_z,i.
```

Here `C=81` is available from the Fourier argument. This is not a new
Lean-checked theorem.
It identifies why fourth powers of the framed links matter in four
dimensions. The numerical probe checks the one-dimensional weighted
Laplacian for `L=3,5,9,17` and `J=4,8,16`. Its largest checked Poincare
ratio `C_P/(J*L^2)` is about `.08498`, below `1/8`; its largest checked
peak ratio `J^2*L^4*max(weight)` is about `4.40404`. The all-scale conclusions
come from the separate analytic arguments, not these finite checks.

The proposed pointwise completion `Q<=constant*E^2` fails even for an
eligible original fallback frame. The
[axis-frame diagnostic](../../scripts/probe_yang_mills_axis_frame.py) and
its [record](../../data/yang_mills_axis_frame_diagnostic.json) give an
explicit counting and trigonometric argument, **not yet Lean verified**.
Put `R=(J+3)L`, take `U_0=rotation(pi/R)` on the periodic axis with all
three transverse coordinates zero, and set all other links to identity.
Use the axial tag rooted at the patch center with coordinate order
`(1,2,3,0)`. Its normalized frame is `rotation(pi*x_0/R)` on the axis
and identity elsewhere. For `R>=2`,

```text
Q_total = 72*R+96,
Q_in_each_transverse_direction = 24*R+32,
facesum = 12*R*chord(rotation(pi/R)),
E = 6*finePeriod*(1-cos(pi/R)).
```

There are six transverse framed edges per axis coordinate. Their total
chord cost is at most `12*(2R+1)`, while `facesum>=24`; hence the tag is
eligible whenever `axial_factor>=1/2`, including the viable construction's
factor `16`. A route of length `R` along the axis has chord `2`, forcing
fallback when `frame_cut<=2`. The original tag mass is then positive.
Choosing a fine period divisible by `L` between `100*(R+1)` and `200*R`
respects the buffer condition and gives `E->0`, whereas `Q_total->infinity`.
More explicitly, `1200/R<=E<=600*pi^2/R`, so
`Q_total/E^2>=R^3/(5000*pi^4)`.
This rules out a patch-uniform pointwise bound of this `Q` by either
`constant*E^2` or `constant*E`. The all-tag counting argument below now
also gives a lower bound for its average over the original tag law.
It does not refute a specified calendar or the actual connector estimate.

Keeping the sampling weights resolves this particular example. Choose the
same center-rooted axis-last tag at the two endpoints of a coarse bond.
These translated endpoint tags are eligible fallback tags under the same
conditions. Let `p(k)` be the one-dimensional roll probability, set
`a=p(0)^3`, `b=p(0)^2*p(L)`, `theta=pi/R`, and
`delta=1-phi(theta)^J`. Directly evaluating the actual connector gives

```text
D_parallel = 2*a*(1-a)*(1-cos(theta*L)),
D_transverse = 2*(a+b)*delta - ((a+b)*delta)^2,
F_source,i = 2*(p(0)+p(1))*p(0)^2*delta   (i transverse).
```

The first connector mean is `1+a*(exp(i*theta*L)-1)`; the transverse mean
is the real number `1-(a+b)*delta`. These formulas use
`D=1-|mean|^2`, with the target frame evaluated in its translated patch.
The peak estimate above and
`delta<=theta^2*J*(L^2-1)/24` yield

```text
D_parallel <= 27*pi^2 / (L^3*J^(3/2)*(J+3)^2),
D_transverse, F_source,i
  <= 9*pi^2*(L^2-1) / (2*L^5*sqrt(J)*(J+3)^2).
```

Thus the actual dispersions for these tags tend to zero while the global
unweighted fourth-power sum grows. Using the lower action bound also gives
`D_transverse^2/E^2<=9*pi^4*(L^2-1)^2/(640000*L^8*J*(J+3)^2)`, tending to
zero while `Q_total/E^2` diverges. The diagnostic separately enumerates
small boxes to check the frame/face counts, evaluates the route definition
on the entire roll support for `L=3,J=4`, and checks the formulas up to
`J=65536`. The analytic formulas and bounds are not Lean endpoints. These
particular formulas concern center-rooted tags; the next argument covers
all eligible tags on the same field.

For a general root and order, let `k` be the number of transverse axes
visited before axis zero, `d=2R+1`, and `B=2R*chord(rotation(pi/R))`.
If any later root coordinate misses the physical axis, the axial frame
is identity, with cost `B`. Otherwise, writing `a` for the longitudinal
root coordinate, the cost is exactly

```text
(d^(3-k)-1)*B + 2*k*d^(3-k)*C(a),
C(a) = 2*cot(pi/(4R)) + chord(rotation(pi*(R-a)/R)).
```

Pairing antipodal points gives `C(a)>=2R`; also `B<=2*pi<8`.
Eligibility with `axial_factor=16` requires cost at most `96*d*B`.
For valid patches, this excludes active tags with `k=0,1`; when `R>=97`
it also excludes `k=2`. Every axis-last tag (`k=3`) is eligible.
The same counts hold in the translated endpoint patches. For `R>=97`
the total eligible count is exactly `6*(4*d^4-d^3-d^2-d)`.
The independent route-based enumeration checks 42 combinations of root,
order position, activity and patch origin on a small box; the geometric
classification is an analytic proof, not an inference from those cases.

There are `6*d^4` eligible axis-last tags among at most `24*d^4` total
tags. Each has unweighted fourth sum at least `72R`. Consequently the
**original normalized fallback tag law** has `E_tag Q>=18R`, and
`E_tag Q/E^2` diverges on this deterministic family. This strengthens the
failure from a single tag to the tag-averaged unweighted surrogate.

In contrast, every eligible frame at `R>=97` is constant off its physical
axis. On an origin plaquette in the `(0,j)` plane, where `j` is transverse,
each actual connector is therefore constant off the union of its two
endpoint axis sampling sets. Their total roll mass is at most
`q=p(0)^3+p(0)^2*p(L)<=54/(L^3*J^(3/2))`. Uniformly over every eligible
endpoint tag pair,

```text
D <= 4*q <= 216/(L^3*J^(3/2)),
D^2/E^2 <= 81*(J+3)^2/(2500*L^4*J^3) -> 0.
```

The constant connector values have the form `c_source*c_target^-1`, so
their plaquette product is one. If `2*q<predictor_cut`, every actual
predictor uses its best branch, lies within `4*q` of this reference, and
the predicted plaquette chord squared is at most `256*q^2`, for every
bond tag. This result covers all positive-mass site tags on this family,
including their original mixture. It supplies no bound under a fluctuating
Wilson or evolved input law. The axis-family geometry remains outside the
Lean replay.

[ExceptionalConnectorSamples.lean](ExceptionalConnectorSamples.lean)
proves the general weighted estimate used in this argument, including an
extension to imperfect constancy. If `A` has roll mass `q`, and the actual
SU(2) connector stays within `epsilon>=0` of `u` outside `A`, then

```text
norm(connectorMean-u) <= epsilon+2*q,
bondCost(Y,u) <= epsilon^2/2+2*q,
D(Y) <= epsilon^2+4*q,
distance(best(Y),u) <= 2*(epsilon+2*q).
```

The best branch is forced when `epsilon^2/2+2*q<predictor_cut`. More
generally, if the four reference links have trivial plaquette product,
every actual predictor branch satisfies

```text
predicted_loop_chord^2
  <= 16*sum_e (epsilon_e+2*q_e)^2
     +(4/predictor_cut^2)*sum_e (epsilon_e^2/2+2*q_e)^2.
```

For exact constancy this becomes
`(64+16/predictor_cut^2)*sum_e q_e^2`. The four-term sums retain repeated
edges if present. These are general SU(2) theorems, with no commutativity
assumption. This module requires the stated flat reference and
off-exceptional-set estimates; the following construction supplies them
automatically. A useful probability bound remains open.

[AutomaticExceptionalControl.lean](AutomaticExceptionalControl.lean)
removes those reference/set hypotheses. For each actual connector sample
`y`, form its coarse connector field `Q_y`, let `g_y=treeGauge(q,Q_y)`, and
define the globally flat reference
`V_y(e)=g_y(source(e))^-1*g_y(target(e))`. At a fixed tolerance
`epsilon>=0`, set

```text
A_y,e = {x : distance(connector_e(x),V_y(e)) > epsilon},
q_y,e = sum_{x in A_y,e} weight(x),
B_y = 16*sum_e(epsilon+2*q_y,e)^2
      +(4/predictor_cut^2)*sum_e(epsilon^2/2+2*q_y,e)^2,
Cauto = min(Cref, min_y B_y).
```

Every actual predictor branch has loop chord squared at most `Cauto`.
The exceptional masses, finite minimum and combined cost are measurable
under the original `Branches` contract. `Cauto` is nonnegative and
pointwise no larger than `Cref`, so the previous constant envelope is
retained. The reference is flat even on a degenerate torus; recovery of
its three sample links, and sparse-reference recovery, use the stated
nondegeneracy hypothesis. No minimization over arbitrary gauge fields or
unproved measurable choice is used.

The sparse comparison is also checked: if one sample agrees on the four
plaquette links with a flat field `V`, and the connectors equal `V` off
specified sets `A_e`, then
`Cauto(epsilon=0)<=(64+16/predictor_cut^2)*sum_e mass(A_e)^2`.
Thus the automatic construction retains the bound needed for the
thin-axis example. Its geometric hypotheses for that family remain
analytic, separately from this general Lean theorem.

[AutomaticLoopMoment.lean](AutomaticLoopMoment.lean) now feeds this actual
cost into the original probability law. With unchanged site and bond tag
weights, define

```text
Mauto = E_mu sum_t likelihood(U,t)*exp(2*beta*penalty*Cauto(U,t.1,q,epsilon)).
```

For `beta>=0`, the bond tags sum out exactly, the fixed-parameter moment
is finite, and `1<=Mauto<=Mref`. For `epsilon>=0`, independent comparison
tags have expected loop cost at most `Mauto^2-1`. Consequently the actual
plaquette variance bound holds with `contractionRatio(Mauto^2-1)` for any
input probability and the stated bounded measurable gauge-invariant
observable class. This includes evolved laws without asserting their
Wilson form. Uniform boundedness of `Mauto` has not been proved.

The [automatic-control probe](../../scripts/probe_yang_mills_automatic_control.py)
and [record](../../data/yang_mills_automatic_control_diagnostic.json) check
256 eligible axis-last root tuples at each of seven depths from `J=4`
to `16384`, with `L=3`. They evaluate one candidate reference, so the
reported budget is an **upper bound** on the automatic minimum, not its
computed value. The tolerance is positive, `p(0)^3/10`, below the smallest
nonzero chord in this family; the diagnostic predictor cutoff is `.1`.
At `J=16384` the best checked candidate is about `.28958` times the
previous refined control. A separate full path enumeration at `J=4`
checks the translated frames, means and exceptional masses for the chosen
all-boundary-root example. This demonstrates strict pointwise improvement
in finite cases, not a uniform Wilson/evolved-law moment estimate or a
claim about a prescribed selected history.

The [first-moment module](ConnectorFirstMoment.lean) also proves a direct
bound that retains the size of the deviations on exceptional samples.
For any flat reference `V`, put
`m_e=sum_x weight(x)*distance(connector_e(x),V_e)`. The actual bond cost
relative to `V_e` is at most `m_e`, the best predictor is within `2*m_e`,
and dispersion is at most `2*m_e`. Every predictor branch satisfies

```text
predictedLoopChord^2 <= (16+4/predictor_cut^2) * sum_face m_e^2.
```

If all four predictors use the best branch, the factor is `16`. Otherwise
some `m_e` is at least the predictor cutoff, and the universal loop chord
bound `2` pays for that branch. In particular, if `m_e^2<=b*E` on each
of the four oriented edges, the loop square is at most
`(64+16/predictor_cut^2)*b*E`. The flat reference and first-moment
estimates are hypotheses; this module does not estimate an input law.

The [noncommuting-axis probe](../../scripts/probe_yang_mills_noncommuting_axis.py)
and [record](../../data/yang_mills_noncommuting_axis_diagnostic.json) check
a broader geometric argument. Allow an **arbitrary SU2 profile** `g_n`
on the longitudinal links of one periodic physical axis, with all other
links identity. No commutativity is assumed. Consider the origin coarse
plaquette in the `(0,1)` plane, with `R=(J+3)*L`, no torus overlap, and
the physical axis strictly inside all four endpoint patches. Assume all
four frame branches are fallback. Write `A=axial_factor`, `d=2R+1`,
and suppose `R>6*A`.

For one endpoint patch, let `B` be the sum of its `2R` internal axis-link
chords and `T(a,n)` their ordered parallel transport. An active axial
tag, with `k` transverse axes before the longitudinal axis in its order,
has the exact cost

```text
(d^(3-k)-1)*B + 2*k*d^(3-k)*C(a),
C(a) = sum_n chord(T(a,n)).
```

If any later root coordinate misses the axis, the axial frame is
constant. For active tags, the first term counts the longitudinal links
away from the physical axis but inside the frame's support; the second
counts its transverse boundary links. Conjugation preserves the chord,
so the identity holds for noncommuting profiles and after center
normalization. The patch face sum is exactly `6*B`.

For `B>0`, eligibility excludes `k=0,1` when `R>6*A`. It permits
`k=2`, unlike the earlier constant-rotation example, but then forces
`C(a)<=3*A*B/2`. If `B=0`, every axial frame is constant. Define

```text
I = [-R,R+L) intersect integers,
E_I = 3*sum_(n in I) chord(g_n)^2,
p* = max single-coordinate roll probability,
K = max(1,3*A/2).
```

Here `E_I` is exactly the action of the six plaquettes adjacent to each
listed axis link, counted once. It is local and at most the total action.
The chord triangle inequality and Cauchy–Schwarz give
`B^2<=2*R*E_I/3` and `chord(T(a,n))<=sqrt(2*R*E_I/3)`.
The normalized frame equals `c*h_raw`, where `c` is its constant value
outside the active set. With the original product roll weights:

```text
sum_x weight(x)*distance(h(x),c)
  <= K*(p*)^3*sqrt(2*R*E_I/3).
```

For `k=2`, two transverse coordinates are fixed and the longitudinal
sum is bounded by `p* C(a)`. For `k=3`, three coordinates are fixed and
the maximum path bound applies. These cover every positive-mass fallback
tag, with the original eligibility condition intact.

Choose the flat reference `V_e=c_source*c_target^-1`. The connector
triangle inequality contributes the two endpoint frame bounds. The raw
longitudinal segment is supported on the physical axis and contributes
at most `(p*)^3*sqrt(L*E_I/3)`; transverse raw segments are identity.
Thus every such connector satisfies

```text
m_e <= (2*K+1)*(p*)^3*sqrt(2*R*E_I/3).
```

Combining the generic first-moment theorem with the analytic roll peak
estimate `p*<=3/(L*sqrt(J))` yields, for **all predictor branches**,

```text
predictedLoopChord^2
 <= 1944*(16+4/predictor_cut^2)*(2*K+1)^2
      *(J+3)/(J^3*L^5) * E_I.
```

The coefficient is `O(J^-2)` at fixed `L` and fixed kernel choices.
The probe independently enumerates actual noncommuting paths, framed
links and plaquettes in 42 small-box cases, then checks all longitudinal
roots in the exact formulas for nine valid large-patch cases. Returning
and commutator profiles include eligible `k=2` tags, while the drifting
profiles exclude them. Explicit route witnesses verify the assumed
fallback branch in those large cases. The small boxes test algebra, not
valid `StepData` scales. Three further valid-patch cases compute actual
connector first moments and best predictions with mixed eligible frames.
They enumerate the exact union on which a connector can differ from its
flat anchor, including its full sampling weight, and check independent
directed-path evaluations at 13 sample points per case. These are finite
sums, not Monte Carlo estimates. The geometric argument and roll peak estimate
remain analytic, **not Lean checked**; the generic first-moment implication
is separately compiled.

The minimizing branch admits an additional analytic argument, checked
by the [minimizing-frame diagnostic](../../scripts/probe_yang_mills_axis_minimizing.py)
and its [record](../../data/yang_mills_axis_minimizing_diagnostic.json).
Let `h` be any global minimizer of the actual all-pairs, all-orders patch
score, `s=average_x encode(h_x)`, and `e=score_U(1)`. A center-pinned
minimizer is also a free global minimizer: multiplying any competitor
on the left by its center value's inverse pins it without changing the
score. Thus varying a single frame value is a valid comparison, including
the value at the center.

The squared chord triangle inequality gives

```text
1-||s||^2 <= 2*score_U(h)+2*e <= 4*e.
```

For each order, a path can encounter the physical axis only when three
specified transverse coordinates of its uniformly sampled endpoints
match the axis. That fraction is exactly `d^-3`; using `price<=2`
gives `e<=2/d^3`. Consequently
`||s||>=sqrt(1-8/d^3)>1/2` for `R>=1`.

Reversing the path and its coordinate order identifies the row and column
terms in a variation of `h_x`. The off-diagonal row mean is therefore
a nonnegative multiple of `h_x` at any global minimizer. Including the
self term `h_x/N`, where `N=d^4`, makes the full row mean `m_x` a
**strictly positive** multiple of `h_x`, even when the off-diagonal
mean vanishes. This avoids assuming uniqueness of the minimizer.
Writing `b_x=average_(y,order) chord(T_xy)`, bi-invariance gives
`||m_x-s||<=b_x`. Normalizing the two nonzero vectors yields

```text
distance(h_x, s/||s||) <= 2*b_x/||s|| <= 4*b_x.
```

For an order with `k` transverse coordinates before the longitudinal
axis, the path-hit probability under the original weighted `x` and
uniform `y` is at most `d^-k*(p*)^(3-k)`. Since `p*>=1/d`, this is at
most `(p*)^3`. The same path-energy bound as above now gives

```text
sum_x weight(x)*distance(h_x, s/||s||)
  <= 4*(p*)^3*sqrt(2*R*E_I/3).
```

Hence the noncommuting-axis connector and loop bounds extend to
**all frame and predictor branches**, replacing `K` by
`max(4,3*A/2)`. For `A=16`, the previous value `K=24` is unchanged.
The condition `R>6*A` is still needed for the fallback eligibility
argument. No frame-cut condition or fallback assumption remains in this
combined analytic statement.

The new diagnostic independently sums all 24 actual route orders for
each of 64 transverse-mask pairs. It then uses exact site multiplicities
to check nine stationary frames whose scores are no larger than the
constant-frame score, including six cases at valid patch sizes.
It verifies the row equations, mean-norm lower bound and weighted estimate.
It **does not certify global optimality or compute the classically
selected frame**. The general optimality argument is now formalized
below; the axis-family geometry and path-hit counts remain analytic.

The [minimizing-row module](MinimizingFrameRows.lean) proves that argument
for arbitrary finite SU2 transport data, and connects it to the actual
upstream selected frame. For `N` sites, any finite set of path tags, and
transports `T_xyk` with `T_xxk=1`, define

```text
s = average_y encode(h_y),
m_x = (1/(2*N))*sum_y average_k
        [encode(h_y*T_xyk^-1) + encode(h_y*T_yxk)].
```

Both incoming and outgoing transports occur. No path-reversal hypothesis
is needed. At any global minimizer, the off-diagonal row sum is aligned
with `h_x`; the diagonal adds a strictly positive multiple of `h_x`.
The full `m_x` is therefore nonzero and points in the direction of `h_x`.
Writing `e` for the normalized constant-frame score, Lean proves

```text
||s||^2 >= 1-4*e,
||s||*distance(h_x,s/||s||) <= 2*||m_x-s||     (s != 0).
```

For `e<=3/16`, this gives, with **any nonnegative weights** `w_x`,

```text
sum_x w_x*distance(h_x,s/||s||)
 <= 4*sum_x w_x*||m_x-s||
 <= 4*sum_x w_x*rowChord_x,
rowChord_x = (1/(2*N))*sum_y average_k [chord(T_xyk)+chord(T_yxk)].
```

The first bound takes a quaternion norm after averaging, retaining
cancellation. The second is a simpler transport-only majorant. The proof
derives row optimality from single-site variations of the full score and
handles the self term explicitly. It assumes neither uniqueness of the
minimizer nor a law for the fine field.

For an actual reference frame `a`, apply this to
`T_xyk=via(a,U,x,y,k)` and `h_x=selected(U,x)*a_x^-1`. Its constant-frame
score is exactly `score_U(a)`. On the actual minimizing branch, a
center-rooted axial reference has score at most `frame_cut^2/2`.
Thus `frame_cut^2<=3/8` discharges the hypothesis for every original
frame tag. The module also proves that, for every prescribed positive
penalty, a viable kernel with that cutoff bound exists for all patches.
This is a compatible existential choice; it does not change or verify
an already prescribed history.

There is a further **analytic, not yet Lean-checked** way to remove the
selected frame from the first bound when all reference transports are
small. Suppose `chord(T_xyk)<=delta<=1/8`. Put
`u=s/||s||`, `eta_x=distance(h_x,u)`, and define the explicit forcing

```text
F_x = m_x(T,constant_frame_1)-1
    = (1/(2*N))*sum_y average_k [encode(T_xyk^-1)+encode(T_yxk)-2].
```

Expanding products in their original order gives the exact identity

```text
m_x(T,h)-s = encode(u)*F_x
 + (1/(2*N))*sum_y average_k
     (encode(h_y)-encode(u))*
       [(encode(T_xyk^-1)-1)+(encode(T_yxk)-1)].
```

It does not commute quaternion factors. Multiplicativity of their norm
therefore bounds the remainder by `delta*average_y eta_y`.
The reference score is at most `delta^2/2`, so the checked row bound gives

```text
eta_x <= 4*||F_x|| + 4*delta*average_y eta_y.
```

Averaging first with uniform weights yields
`average eta<=8*average ||F||`. Averaging again with any nonnegative
weights of total mass one gives

```text
sum_x w_x*eta_x <= 4*sum_x w_x*||F_x|| + 4*average_x ||F_x||.
```

The right side contains only the reference transports. For the actual
minimizing branch with `frame_cut<=1/8`, these are explicit axial paths
in the fine input field. A smaller positive frame cutoff preserves the
upstream branch contracts, so such a fixed kernel choice is compatible
with viability; the stricter cutoff and this bootstrap are not claimed
as additional replayed endpoints here. The forcing keeps the path average
before the norm, but taking norms separately at each sample still loses
cancellations needed below.

The [row-forcing diagnostic](../../scripts/probe_yang_mills_row_forcing.py)
and [record](../../data/yang_mills_row_forcing_diagnostic.json) expose a
Gaussian obstruction to targeting either forcing term separately. This
uses the same commuting comparison law as the earlier loop diagnostic:
four-dimensional link potentials with covariance
`delta_mu_nu*(-Delta)^+/beta`, with constant modes removed. It is
**not the nonabelian Wilson law or an evolved law**.

Take the center-rooted axial reference in order `(0,1,2,3)`. The closed
loop current is

```text
J_xyk = route(0,x,reference)+route(x,y,k)-route(0,y,reference),
K_x = average_(y,k) J_xyk.
```

Let `d=2R+1`. If `x_0>0` and all three transverse coordinates of `x`
are nonzero, the coefficient of `K_x` on the positive axis edge
`((n,0,0,0),0)`, for `0<=n<x_0`, is exactly

```text
((R+n+1)/d)*(1-1/(4*d^3)).
```

The reference route to `x` contributes `1`; the averaged reference
route to `y` contributes `-(R-n)/d`. A route from `x` to `y` can
traverse that physical axis only when axis zero is last and all three
target transverse coordinates vanish. Its contribution is
`-(R+n+1)/(4*d^4)`. This proves the formula for every radius, not just
the numerical cases. Each displayed coefficient has square at least
`1/5`, so `||K_x||^2>=x_0/5`. The conserved current has zero constant
mode in each direction. Since nonzero lattice-Laplacian eigenvalues
are at most `16`, the beta-one Gaussian circulation `X_x` satisfies
`Var(X_x)>=x_0/80`.

For each fixed finite geometry, `sqrt(beta)*F_x` converges in `L1`
to `-i*X_x` as `beta` grows. The inequality
`|exp(i*t)-1|<=|t|` supplies domination. Put
`G=uniform_average_x |F_x|`. At least a fraction `2/27` of uniform
sites have `x_0>=R/2` and all transverse coordinates nonzero. Gaussian
absolute moments and Jensen therefore give, for every fixed `t>0`,

```text
liminf_(beta->infinity) log E exp(t*beta*G^2)
  >= t*R/(14580*pi).
```

The **original roll weights** do not repair this forcing statistic.
For one roll coordinate `S`, write `v=J*(L^2-1)/12`.
Its fourth moment is at most `3*v^2`; Cauchy–Schwarz and symmetry give
`P(S>=sqrt(v/2))>=1/24`. Convolution keeps its maximum point mass at
most `1/L`, so the roll mass with `x_0>=a=sqrt(J*(L^2-1)/24)` and all
transverse coordinates nonzero is at least `1/81`. Consequently, with
`W=sum_x weight(x)*|F_x|`,

```text
liminf_(beta->infinity) log E exp(t*beta*W^2)
  >= t*a/(262440*pi),
a >= L*sqrt(J)/sqrt(27).
```

Both lower bounds grow with patch scale. At fixed finite geometry, all
reference-loop phases tend to zero under the Gaussian scaling, so
restricting to the actual minimizing-branch event has the same limit.
Taking a larger entry coupling cannot make these particular model moments
uniform over growing patches.

The probe independently enumerates exact integer path currents in four
small boxes, checks current conservation and the axis coefficients, and
evaluates their Fourier variances. It also checks the roll-tail estimates
at seven valid patch scales. The analytic argument applies to arbitrarily
large nonoverlapping periods, including the required patch buffer; the
small enumerations themselves are not valid `StepData` sizes. This
obstruction is not Lean checked and is not a counterexample under a Wilson
or evolved input law.

The row theorem and its bootstrap remain valid. Their isolated-frame
forcing majorant is too strong in this comparison model. The next estimate
must retain the reference-path cancellations between neighboring frames
and actual connectors before taking these norms. The predicted-loop,
refined-cost and automatic-cost moments are not refuted by this diagnostic.
Generic fallback control, an actual-law exponential moment, sufficient
growing-support observables and the physical-time bridge remain open.

This supplies localized action control on a broader deterministic family,
covering both frame branches. It does not cover a neighborhood of that
family or typical fluctuating four-dimensional fields. The uniform
exponential moment under Wilson and evolved laws is still missing.
Formalizing the sampling and geometric estimates and extending the action
control remain open. No separation decay or mass gap follows from these
bounds alone.

### Coupling neighboring minimizing frames before estimating them

The next argument treats the two frames together. It gives a deterministic
stability estimate on the branch where both endpoint frames minimize their
scores. Its constant is independent of the number of patch points, path
orders, and the normalized sampling weights. The complete argument below
is analytic; the [coupled transport module](CoupledFrameTransport.lean)
checks its exact frame changes, ribbon identity, centered price
perturbation, row estimate, and scalar/weighted closing steps. The global
coercivity expansion and its averaged Cauchy–Schwarz bridge have not yet
been assembled into an unconditional Lean stability theorem.

Let `T_xyk` and `K_xyk` be finite SU2 transport arrays with diagonal one.
All averages in the score and row equations are uniform. Suppose `h`
minimizes the `T` score, the constant frame `1` minimizes the `K` score,
and `chord(K_xyk)<=delta<=1/8`. For arbitrary nonnegative weights `w`
with sum one, set

```text
E       = average_(x,y,k) distance(T_xyk,K_xyk)^2,
Erow_x  = (1/2) average_(y,k) [distance(T_xyk,K_xyk)^2
                            +distance(T_yxk,K_yxk)^2],
Ew      = sum_x w_x Erow_x,
D_w(h) = 1-||sum_x w_x encode(h_x)||^2.
```

Then the finite stability estimate is

```text
D_w(h) <= 32 (E+Ew).
```

Here is the proof, including where minimization enters. Write
`s=average_x encode(h_x)`, `r=||s||`, and `V=1-r^2`. Choose the unit
quaternion `u=s/r` when `r>0`, and any unit quaternion when `r=0`.
With `d_x=encode(h_x)-u` and `A=average_x ||d_x||^2`, one has
`A=2(1-r)<=2V`. Exact constant-frame row stationarity says
`m_K(1,x)=lambda_x 1`, where `lambda_x>=1-delta^2/2`.
Expanding the score around the constant frame, and collecting both its
incoming and outgoing linear terms, gives

```text
score_K(h)-score_K(1)
  = average_x lambda_x ||d_x||^2
    -average_(x,y,k) inner(d_x encode(K_xyk), d_y).
```

The identity uses the actual symmetrized row equation and requires no
reciprocity of `K`. Replacing `K_xyk` by one in the bilinear term gives
`||average d||^2`; the replacement error is at most
`delta (average ||d||)^2<=delta A`. Consequently

```text
score_K(h)-score_K(1)
  >= V-(delta+delta^2/2) A
  >= (1-2delta-delta^2) V >= V/2.
```

The crucial perturbation estimate subtracts the constant-frame change
before taking an absolute value. Quaternion trace cyclicity gives the
pointwise inequality, now checked in Lean,

```text
|[price(h_x T h_y^-1)-price(h_x K h_y^-1)]-[price(T)-price(K)]|
  <= distance(T,K) distance(h_x,h_y).
```

Because `score_T(h)<=score_T(1)`, averaging and Cauchy–Schwarz give
`score_K(h)-score_K(1)<=sqrt(2EV)`. Thus `V<=8E`, including the case
`V=0`, and `A<=16E`. This step retains the vanishing perturbation at a
constant frame; a bound by `distance(T,K)` alone loses that information.

For `E<=1/32`, one has `r>=sqrt(3/4)>=3/4`. A constant left rotation
puts `u=1` without changing any score or dispersion. The exact row
expansion is

```text
m_T(h,x) = (r+lambda_x-1) 1 + R_x,
||R_x|| <= delta average_y ||h_y-1|| + sqrt(Erow_x).
```

The `delta` term comes from the bilinear expression
`(h_y-1)(K_xyk^-1-1)+(h_y-1)(K_yxk-1)`; no factors are commuted.
The last term is the row transport discrepancy, with the incoming and
outgoing samples kept equally weighted. Lean checks this expansion as a
norm bound with the unsquared row discrepancy. Jensen supplies its
`sqrt(Erow_x)` version. Since `r+lambda_x-1>=1/2`, positive row alignment
of the minimizing `h_x` implies

```text
||h_x-1|| <= 4[delta average_y ||h_y-1|| + sqrt(Erow_x)],
||h_x-1||^2 <= 32 delta^2 A + 32 Erow_x <= 8E+32 Erow_x.
```

Weighted variance is at most the weighted squared distance from any
fixed unit quaternion. Therefore `D_w<=8E+32Ew` in this case. For
`E>1/32`, the elementary bound `D_w<=1<32E` completes the proof.
The argument actually needs only positive row alignment of `h` and
`score_T(h)<=score_T(1)`, rather than a separate certificate of its global
optimality. The original minimizing frames satisfy both conditions.

To apply this to the actual connector, let `U,W` be the source and target
patch configurations, `h_s,h_t` their frames, and `p_x` the length-`L`
segment joining corresponding samples. Define

```text
a_x = h_t(x) p_x^-1,
T_xyk = via(a,U,x,y,k),       K_xyk = via(h_t,W,x,y,k),
Y_x = h_s(x) p_x h_t(x)^-1.
```

The module proves that `Y` minimizes the `T` score and that `1` minimizes
the `K` score when the original frames minimize. If `A_xyk,B_xyk` are the
raw coordinate-path transports in `U,W`, it also proves exactly

```text
distance(T_xyk,K_xyk)
  = chord(A_xyk p_y B_xyk^-1 p_x^-1).
```

On neighboring patches, the right side is a closed translation ribbon.
Both minimizing frames have disappeared from its holonomy. The former
individual axial reference paths are absent as well. The target
minimizing branch gives `chord(K)<=21 frame_cut`, and the module proves
existence of a viable kernel with `frame_cut<=1/168`. This is an existence
statement for choosing a kernel, not a change to an already fixed history.
With such a cutoff, `E` and `Ew` above are explicit squared ribbon
averages and the estimate controls the **actual connector dispersion**
with its original roll weights.

The [finite diagnostic](../../scripts/probe_yang_mills_coupled_frames.py)
and [record](../../data/yang_mills_coupled_frames_diagnostic.json) check
40 noncommuting arrays, 1,240 coercivity/perturbation cases, the exact
noncommutative changes of frame, and uniform, concentrated, and random
sampling weights. Symmetric baseline arrays have exact constant row
stationarity by construction; the additional recentered arrays satisfy
it to the recorded numerical residuals. The computed source frames satisfy
row stationarity and `score_T(h)<=score_T(1)` numerically. This does not
certify global optimality, an actual classically selected frame, or a
probability-law estimate.

This replaces an isolated-frame forcing target by a coupled curvature
target on the minimizing branch. Squaring the estimate gives
`D_w^2<=1024(E+Ew)^2` for the existing refined loop control. Uniform
exponential moments of these ribbon terms under the actual evolving law,
the averaged loop term, and generic fallback branches remain unresolved.
Neither the finite stability estimate nor these numerical checks prove
exponential correlation decay or a physical mass gap.

### A local curvature bound for the coupled ribbons

A further deterministic counting argument controls these ribbon averages
for arbitrary noncommuting fields. It is not restricted to the axis family.
Let `Qbox` be the sum of **squared plaquette chords**, counted once per
geometric face, in the box containing the translated patch and its ribbon
fillings. This is twice the corresponding local Wilson plaquette-price
sum. Work on the cover lattice, or assume the box embeds in the fine torus
without overlap; a sufficient side-length condition is `finePeriod>2R+L`.

A coordinate path from `x` to `y` has at most `8R` unit steps. Its
translation ribbon telescopes into conjugates of the unit-step ribbons.
Negative steps use conjugated inverses, and steps parallel to the
translation have trivial ribbons. Each remaining unit ribbon fills with
`L` plaquettes. The chord triangle inequality and Cauchy–Schwarz therefore
give

```text
chord(ribbon(x,y,k))^2
  <= 8 R L * sum_(plaquettes in this filling, with multiplicities) chord^2.
```

Keep the endpoint sampling before summing this bound. Suppose the source
and target distributions are independent products over the four
coordinates, with every one-coordinate point mass at most `p`. At a fixed
plaquette in directions `i,j`, where `j` is the translation axis and
`i!=j`, the route can cross the relevant `i` edge at most once. This
crossing event depends only on the `i` endpoint coordinates and has
probability at most one. Each of the other three coordinates is taken
from one endpoint according to its position in the coordinate order.
Two must equal the specified face coordinates, costing at most `p^2`.
The remaining `j` coordinate can lie in `L` strip positions, costing at
most `L p`. Independence across coordinates gives expected multiplicity
at most `L p^3`, for each order separately. Thus

```text
average squared ribbon chord <= 8 R L^2 p^3 Qbox.
```

This also handles the incoming half of the symmetrized row average, by
exchanging the source and target distributions. No maximum over sampled
paths or extra factor counting faces has been introduced.

The original roll law is a product of four one-dimensional `J`-fold
convolutions. Its peak `p*` is at least the uniform patch density
`1/d`, where `d=2R+1`. Consequently the two stability inputs satisfy

```text
E  <= 8 R L^2 d^-3 Qbox,
Ew <= 8 R L^2 (p*)^3 Qbox,
D_w(actual connector) <= 256 R L^2 [d^-3+(p*)^3] Qbox.
```

The last line assumes both actual endpoint frames use the minimizing
branch and the compatible cutoff from the preceding argument. With
`R=(J+3)L` and the earlier analytic roll-peak estimate
`p*<=3/(L sqrt(J))`, the weighted ribbon coefficient obeys

```text
8 R L^2 (p*)^3 <= 216 (J+3)/J^(3/2) = O(J^-1/2).
```

The uniform coefficient is `O(J^-2)`. These bounds hold for each field
satisfying the branch conditions, with local energy explicitly retained.
They do not say that the local energy, which covers a growing box, is
uniformly small under the input law.

The [ribbon-congestion diagnostic](../../scripts/probe_yang_mills_ribbon_congestion.py)
and [record](../../data/yang_mills_ribbon_congestion_diagnostic.json) exhaust
all 157,464 coordinate-ordered paths in a small box, retaining both a
nonuniform product distribution and the uniform distribution. Their face
multiplicities match an independent factorized counting formula. A
separate 48-case noncommuting check verifies the ordered ribbon
telescoping and filling inequalities, including negative and parallel
steps. Seven valid `L=3` roll scales check the coefficients. The small
exhaustive boxes themselves are not valid `StepData` geometries.
This filling/counting theorem and the full composed stability theorem are
not yet Lean checked. Uniform exponential integrability, fallback control,
and the physical gap remain open.

### Capped dispersion moments and the required joint energy estimate

[CappedDispersionMoment](CappedDispersionMoment.lean) now proves a
probability reduction that retains both available bounds on dispersion.
For `beta,eta>0`, `b,t,Q>=0` and `0<=D<=min(1,bQ)`, it gives

```text
exp(t beta D^2)-1
  <= [2 t b^2/(beta eta^2)] exp((t b+eta) beta Q).
```

Indeed, `D^2<=bQ` controls the exponential, while `D^2<=b^2 Q^2`
controls its prefactor. Use `exp(a)-1<=a exp(a)` and
`z^2<=2 exp(z)` with `z=eta beta Q`. This also explains why replacing
the bounded dispersion by an uncapped quadratic energy everywhere is
unsound: a positive quartic Gaussian exponent can have infinite integral.

For an actual probability law `mu`, a bound
`E_mu exp((t b+eta) beta Q)<=M` therefore implies

```text
E_mu exp(t beta D^2) <= 1 + 2 t b^2 M/(beta eta^2).
```

The module checks integrability, the explicit entrance budget for a
specified error, and the version with `D` replaced by `1_A D` for any
measurable event `A`. In that version, `D<=bQ` is required only on `A`;
the measure is not conditioned or renormalized. It also checks the actual
connector and the complete original likelihood mixture, preserving all
site and bond tags under the existing `Branches` condition. Thus the
both-minimizing event can be used without silently discarding its
complement. A separate pointwise event bound retains the complement's
cost: if it implies `Q>=q`, the trivial dispersion cap costs the factor
`exp(beta*(t-s q))` against the energy moment at parameter `s`. This
decays only when `s q>t`; making beta large does not fix a wrong sign.

The required energy moment is still an input. For the original Wilson
law, the module proves the exact global tilt identity and its local
consequence:

```text
E_Wilson(beta) exp(a beta energy) = Z((1-a)beta)/Z(beta),
Q<=2 energy  ==>  E_Wilson(beta) exp(s beta Q)
                  <= Z((1-2s)beta)/Z(beta),  s,beta>=0.
```

The normalizing ratio has not disappeared. This formula alone is not a
bound uniform in ambient volume or weak coupling, and it does not
identify an evolved law with another Wilson law.

The [moment diagnostic](../../scripts/probe_yang_mills_capped_moment.py)
and [record](../../data/yang_mills_capped_moment_diagnostic.json) distinguish
two sources of Gaussian estimates. Individual coordinate tail estimates
are insufficient: let all `N` standardized coordinates equal one standard
Gaussian `Z`. Each has exactly the same marginal tail as an independent
Gaussian coordinate, but

```text
E exp(s sum_i Y_i^2) = (1-2sN)^(-1/2),  s<1/(2N),
```

and the integral is infinite above that threshold. With
`Q=N Z^2/beta` and `D=min(1,bQ)`, a direct scalar integral gives

```text
lim_(beta->infinity) beta^-1 log E exp(t beta D^2)
  = max(0, t-1/(2bN)).
```

The saturated tail gives the lower rate. Below saturation, rescale
`u=bN Z^2/beta` into `[0,1]`; the exponent
`t u^2-u/(2bN)` is convex, so its maximum is at an endpoint and gives
the matching upper rate. Thus coordinate tails cannot supply a
dimension-independent admissible energy exponent. This is a countermodel
to that inference, not a Wilson-law or actual-connector counterexample.
The inspected pinned
[`Savings` account](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/PhysicalNext/WEIGHTED_GAUSSIAN_MARGINAL_LIMIT_45C/Sweep/Funds.lean)
states coordinate tail and polynomial-test estimates and explicitly
distinguishes them from an exponential of joint energy. This account
alone does not discharge the new moment hypothesis.

There is a separate, useful upstream result:
[`cloud_laplace`](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/SectorTools/PHYSICAL_GAUSSIAN_INSERTION/Laplace.lean)
bounds a Gaussian quadratic exponential by `exp(2K sum_i w_i)` when
the covariance has the counting quadratic-form ceiling `K`, the weights
are nonnegative, and `K w_i<=1/4`. The neighboring `Hot` result obtains
such a ceiling from covariance entry bounds, but its `topBill=1+Kread E`
retains the allowed read cardinality. These are Gaussian-law theorems
with explicit ceiling hypotheses. What is needed here is curvature
control in those spectral units, together with a transfer valid for the
nonlinear evolving law. These additional upstream modules were inspected,
not added to the fresh Lean replay's import closure.

There is a positive result in the **commuting Gaussian comparison**.
Let the periodic real link potential have covariance
`(-Delta)^+/beta`, with constant modes removed, and let `F=dA`.
At a nonzero Fourier mode, write `d_mu=exp(i k_mu)-1` and let `W`
be wedge multiplication by this vector. Then

```text
beta Cov(F) = W W*/sum_mu |d_mu|^2
```

is a rank-three orthogonal projection. Here `W*` denotes the adjoint:
`W*W=lambda I-d d*` and `W d=0`, which give
`(W W*)^2=lambda W W*`; its trace divided by `lambda` is three. Compression
to any `m` local plaquette components has covariance at most `1/beta`.
Diagonalizing this finite covariance and integrating the scalar Gaussians
therefore gives

```text
E exp(s beta sum_(local p) F_p^2) <= (1-2s)^(-m/2),  0<=s<1/2.
```

This admissible exponent is independent of ambient volume. For compact
commuting link variables obtained from these Gaussian angles, the actual
plaquette chord obeys `chord(exp(iF_p))<=|F_p|` globally, so the same
bound applies to `Qbox`. Combined with the analytic ribbon/connector
bound on the both-minimizing event, it controls the actual **guarded
dispersion** in this comparison model; no linearization of the selected
frame is needed. For example, `t b<=1/8` and `eta=1/4` give

```text
E exp(t beta (1_A D)^2) <= 1 + 32 t b^2 2^m / beta.
```

For each fixed local geometry, beta can pay this finite prefactor. This
is not a constructed Yang–Mills history and does not estimate the loop
direction term or the frame-fallback complement. The next subsection gives
a separate analytic energy estimate for the original Wilson law on large
periodic lattices; the evolved laws still need their own estimates.

The diagnostic checks 2,000 scalar bounds, 25 one-dimensional Gaussian
integrals, and all 5,054 nonzero Fourier modes across periods 3, 4, 5,
and 8. The coherent countermodel and Gaussian curvature corollary are
analytic/model results, not newly replayed Yang–Mills-law theorems.

A source check also excluded a tempting direct import.
[Faria da Veiga and O'Carroll, Eq. (82) and Theorem 4](https://arxiv.org/html/2205.07376v2#S5)
use sources coupled to the scaled imaginary trace of a plaquette. For
our fundamental SU2 representation, this observable is identically
zero, as the new module verifies from the existing quaternion bridge.
Its generating-function estimate therefore does not directly provide
the exponential moment of `Qbox`, which uses squared chords. This is
an observable mismatch, not a refutation of their stability results;
no theorem from that paper is imported as an axiom.

### Local Wilson energy from chessboard reflection and a boundary budget

There is now an **analytic original-Wilson-law estimate**, distinct from
the Gaussian comparison and not yet a new Lean endpoint. The
[diagnostic](../../scripts/probe_yang_mills_chessboard_energy.py) and
[record](../../data/yang_mills_chessboard_energy_diagnostic.json) check its
finite elimination and packing combinatorics, scalar integral constants,
and periodic-boundary budget. They do not simulate the Wilson measure.

The pinned source supplies more than a conditional chessboard theorem:
`YM.Cells.laws` in `YM/Cells/Certificate.lean` uses
`Slice.reflected_positive` to establish it for the original Wilson law
at nonnegative coupling. This module was inspected, not included in the
fresh replay below. The partition-bound strategy is related to
[Faria da Veiga and O'Carroll, Theorem 1](https://arxiv.org/html/2205.07376v2#S4),
whose periodic upper and lower bounds retain different bond counts.
Here is a direct calculation in our SU2 price normalization; it keeps
that boundary discrepancy explicitly and uses the action itself as the
source observable.

Write `E=sum_p price(U_p)`, so squared plaquette chord is `2 price(U_p)`.
Let `z(v)=int_SU2 exp(-v price(g)) dg`, with normalized Haar measure.
The quaternion coordinates give

```text
z(v) = (2/pi) int_0^pi exp(-v(1-cos theta)) sin(theta)^2 dtheta,
c v^(-3/2) <= z(v) <= C v^(-3/2),                 v>=1,
c = 8 exp(-1/2)/(3 pi^3),   C = (pi/2)^(5/2).
```

For the lower bound restrict to `0<=theta<=1/sqrt(v)`, use
`sin(theta)>=2theta/pi` and `1-cos(theta)<=theta^2/2`. For the upper
bound use `sin(theta)<=theta`, `1-cos(theta)>=2theta^2/pi^2` and extend
the resulting Gaussian integral to infinity. The upper bound in fact
holds for every `v>0`.

For a torus with `N>=2` sites per axis, let
`r=3N^4-4N^3+1` and `e=4N^3`. Tree gauge fixing and positivity give

```text
z(24 beta)^(r+e) <= Z_N(beta) <= z(beta)^r,        beta>=0.
```

For the lower bound, set a spanning tree's links to one. Haar invariance
preserves the partition integral and leaves `r+e=3N^4+1` variables.
The chord triangle inequality gives each plaquette price at most four
times the sum of its link prices. Each link occurs in six plaquettes,
so `E<=24 sum_(retained links) price(U_e)` and the lower integral
factorizes. No commutativity or small-angle approximation is used.

For the upper bound, discard all wraparound plaquettes. In the remaining
free box, choose tree links in direction `j` whose earlier coordinates
all vanish. For every other `j`-link at `x`, choose the first `i<j`
with `x_i>0` and keep the `(i,j)` plaquette based at `x-e_i`.
Its two `i`-links are tree links; its other `j`-link is the parent at
`x-e_i`. There are exactly `r` such plaquettes. Integrate retained
links in descending order of `sum_(i<j) x_i`: each variable then occurs
in just one remaining plaquette. Haar invariance contributes `z(beta)`
at each integration. Dropping all other positive action terms proves
the upper bound.

Now enclose the desired local plaquettes in one cell of width `ell`.
Require `N/ell` to be an even positive integer and include all four
vertices of each plaquette inside the cell. With link-seam reflections,
the cells have disjoint vertex sets. Their reflected plaquette sets are
therefore disjoint, including after orientation reversal. For
`Q=sum_(local p) chord(U_p)^2` and `F=exp(s beta Q)`, the product of
all `B=(N/ell)^4` reflected copies is at most `exp(2s beta E)`.
The positive, bounded, gauge-invariant local observable `F` satisfies
the chessboard locality requirements. Apply the chessboard inequality
to one copy of `F` and constants in the other cells, then the exact
Wilson tilt identity:

```text
E_Wilson(beta) exp(s beta Q)
  <= [Z_N((1-2s)beta)/Z_N(beta)]^(1/B)
  <= K(ell,s) beta^(6 ell^4/N),          beta>=1, 0<=s<1/2.

K(ell,s) = [C (1-2s)^(-3/2)]^(3 ell^4)
           [24^(3/2)/c]^(4 ell^4).
```

The first inequality uses the actual finite-volume Wilson measure.
For the second, `r/B<=3ell^4`, `(r+e)/B<=4ell^4`; the unmatched power
of beta is exactly `3e/(2B)=6ell^4/N`. It must not be dropped. In
particular, for fixed `ell`, taking `N>=12ell^4` makes this power at
most `1/2`, uniformly over compatible larger periods. On any measurable
event where the actual connector satisfies `D<=bQ`, put `s=t b+eta<1/2`
in the capped-moment theorem to obtain

```text
E_Wilson(beta) exp(t beta (1_A D)^2)-1
  <= [2 t b^2 K(ell,s)/eta^2] beta^(-1/2).
```

Thus a beta-independent energy moment is stronger than this application
needs: a power strictly below one suffices. Together with the preceding
analytic coupled-frame and ribbon estimates, this controls the guarded
dispersion for the original Wilson input on sufficiently large compatible
tori. A fixed containing box can cover all relevant tag supports, but
its width and the corresponding period condition must be retained.
These are existence budgets with very large constants, not a verified
choice in the submitted history.

For **fixed geometry and a sufficiently small exponential coefficient**,
there is also an unguarded consequence covering all original frame tags.
The already proved `connector_transport_squared` and the reference
triangle bound used in `WilsonConnectorMoments.prediction_squared_le_cost`
give, for every sample and every actual frame branch,

```text
distance(Y(x),centerTransport)^2
  <= 400 (routeEnergy_source+routeEnergy_target) + 2 axialEnergy.
```

SU2 dispersion is the weighted quaternion variance, which is at most
the weighted squared distance to this reference. Choose the finitely
many configuration-independent fillings from `closed_squared_fill`
for these route and connector loops, and put their distinct plaquettes
in a common containing cell. A loop of length `k` contributes at most
`k^4 Q`: its filling has at most `k^2` entries, each squared chord is
at most `Q`, and the squared filling inequality contributes another
factor `k^2`. Consequently, globally and uniformly in the original tags,

```text
D <= min(1,b_fix Q),
b_fix = 800 routeGeometry + 2 connectorGeometry.
```

Set `eta=1/8` and take `0<=t<=1/(8 b_fix)`. The energy parameter is
then at most `1/4`, so the unguarded capped-moment excess, including its
original likelihood mixture, is at most
`128 t b_fix^2 K(ell,1/4) beta^(-1/2)` on the large tori above.
This does not require discarding a fallback-frame event. Its limitation
is explicit: `b_fix` grows rapidly with geometry. For example the safe
upper bound is `800*24*|Points|^2*(24R)^4+2*|Points|*(18R)^4`, of
order `R^12`; the corresponding allowed `t` shrinks accordingly.
This does not supply a scale-independent prescribed exponent, a
verified penalty schedule, or control under evolved laws. The sharper
coupled-frame estimate remains relevant to those tasks.

The diagnostic checks the leaf integrations on five free boxes, all
16 reflection signatures for four cell widths, 33 SU2 one-link integrals
against the independent Bessel formula, 24 period/width budgets, and
four fixed-patch coefficient budgets.
Gauge fixing, the integral factorization and the local-energy
specialization of chessboard reflection have **not** been formalized
in the local Lean modules. The estimate does not identify an evolved
law with a Wilson law, and gives no fallback-frame bound at a general prescribed exponent,
loop-direction estimate, contraction surviving iteration, or mass gap.

For general background on chi-square calculations in exponential families,
see [Nielsen and Nock](https://arxiv.org/abs/1309.3029); the matrix and kernel
bounds here are proved directly in Lean, without importing a paper's claim
as an axiom.

### Exponential energy through the actual blocking kernel

[BlockingEnergyMoment](BlockingEnergyMoment.lean) proves a one-step
exponential-moment transfer for **any input probability**, with the
original tag law and noise. For a finite set `A` of coarse plaquettes,
let `Q_A(V)=sum_(p in A) chord(V_p)^2`. Let `n_e` count the occurrences
of edge `e` in those plaquette boundaries, retaining multiplicity on
small tori. With `alpha=beta_fine*kappa` and
`z(v)=int_SU2 exp(-v price(g)) dg`, the result specializes to

```text
E_(pushed mu) exp(sigma Q_A)
  <= R_noise * E_mu sum_tags likelihood(U,tag)
                         exp(2 sigma Q_A(prediction(U,tag))),

R_noise = product_e z(alpha-16 sigma n_e)/z(alpha),  sigma>=0.
```

The Lean statement works for every gauge, using `penaltyZ` for its
normalization, and retains an integrable majorant for the source
mixture explicitly. Unused edges have `n_e=0` and contribute exactly
one. Shared edges are counted once with their full load. The proof
uses `Q_A(V)<=2 Q_A(prediction)+8 sum_e n_e noiseChord_e^2` and the
exact product-noise integral. No assumption that a pushed law is
Wilson, no conditional independence of the input field, and no new
tag distribution is introduced.

The ratio identity remains true when its tilted parameter is zero or
negative, but then it supplies no uniform weak-coupling bound. For
SU2 and a fixed fractional margin below zero shift, the one-link
bounds in the preceding subsection control each ratio uniformly in
large `alpha`. On a four-dimensional lattice, `n_e<=6`, including
counted repetitions; hence this particular comparison needs
`96 sigma<alpha` for a general plaquette set. A single nondegenerate
plaquette has `n_e=1` on its four edges.

There is a useful analytic refinement of the coefficient budget. For
`epsilon>0`, Young's inequality gives

```text
Q_A(V) <= (1+epsilon) Q_A(prediction)
           +4(1+1/epsilon) sum_e n_e noiseChord_e^2.
```

Suppose a pointwise estimate `Q_A(prediction)<=a Q_B(U)` holds for all
original tags and an input moment is known at `s_in beta_fine`.
Writing `sigma=s_out beta_coarse` and `k=max_e n_e`, the two coefficient
requirements are

```text
(1+epsilon) a sigma <= s_in beta_fine,
8(1+1/epsilon) k sigma < kappa beta_fine.
```

For positive `a,s_in,k`, optimizing over epsilon gives the strict
ceiling

```text
s_out < (beta_fine/beta_coarse) / (a/s_in+8k/kappa).
```

Indeed take `epsilon=(8k/kappa)/(a/s_in)`; the two denominators then
equal their sum. A fixed positive slack is needed to bound the noise
ratios. This optimization and the following asymptotic analysis are
written analytic calculations, not additional Lean endpoints. An
admissible coefficient alone does not bound the accumulated moment
prefactors or growing supports.

The [diagnostic](../../scripts/probe_yang_mills_blocking_energy.py) and
[record](../../data/yang_mills_blocking_energy_diagnostic.json) show why
lowering the penalty is not a free way to propagate the earlier
fixed-patch estimate. The actual SU2 link noise has density
`exp(-alpha price(g))/z(alpha)`. With a flat prediction on a
nondegenerate plaquette, its holonomy is a product of four independent
copies, allowing inverses since this law is inversion invariant.
For `lambda=sigma/alpha`, write its moment as `M_alpha(lambda)`.
The chord triangle inequality gives
`chord(g1 g2 g3 g4)^2<=8 sum_i price(gi)`, so

```text
M_alpha(lambda) <= [z((1-8lambda)alpha)/z(alpha)]^4,
                                      0<=lambda<1/8.
```

This gives a uniform bound for large alpha in that range. The threshold
cannot be increased for flat prediction. For a product with principal
SU2 angle `theta in [0,pi]`, the minimum sum of four link prices is
`4(1-cos(theta/4))`. To see this, the geodesic triangle inequality
requires the sum of link angles to be at least theta. Reduce those
angles until their sum is theta; each price decreases. Pairwise
averaging then decreases their total price, since every pair's sum is
at most pi and
`cos(u)+cos(v)=2 cos((u+v)/2) cos((u-v)/2)`.
Equal angles on one common axis attain the minimum.

Compactness, continuity and positive Haar measure of open sets now
give the exact exponential rate

```text
lim_(alpha->infinity) log M_alpha(lambda)/alpha
 = max_(0<=theta<=pi) [2lambda(1-cos theta)-4(1-cos(theta/4))].
```

The normalization has zero rate because `z(alpha)` is of order
`alpha^(-3/2)`. The rate is positive whenever `lambda>1/8`, as the
quadratic term at zero is `(lambda-1/8) theta^2`. At equality the
rate is zero but the moment is still unbounded: rescaled link
coordinates converge to independent standard three-dimensional
Gaussians, and the rescaled product has covariance `4I`. For
`lambda<1/8`, the limiting moment is `(1-8lambda)^(-3/2)`; a slightly
larger subcritical coefficient supplies uniform integrability.
Taking truncated expectations at the critical coefficient gives
divergence by this Gaussian limit. These are calculations for the
actual noise kernel with flat prediction, not counterexamples to a
selected interacting history.

The resulting sharp single-plaquette noise ceiling, in coarse units,
is `s_out<kappa beta_fine/(8 beta_coarse)`. Thus reducing kappa also
reduces the output law's energy-moment radius. It cannot be treated
as independent of the input estimate at the next blocking step.

The coefficient budget also identifies a failure of the crude route
majorant under repeated blocking. Write `tau_m=1/s_m`. Even ignoring
strict slack, the sufficient propagation budget is

```text
tau_m >= (beta_m/beta_(m+1))
          [a_m tau_(m+1)+8k_m/kappa].
```

If `a_m>=a0>1` eventually, it forces at least a factor
`a0^(N-m) beta_m/beta_N` across a long chain. In the pinned calendar,
`Gentle` implies successive scale ratios tend to one, hence
`log(hatBeta N)=o(N)`. The selected history's coupling band therefore
cannot compensate for this exponential loss. This rules out an
iteration-uniform coefficient obtained from that majorant, not an
iteration-uniform coefficient for the actual measures. Even a constant
amplification of one requires checking the accumulated noise budget;
it must not automatically be classified as divergent, since growth
of beta matters.

This applies concretely to the existing global route comparison.
Enclose the configuration-independent fillings for a coarse rectangle
and its four prediction errors in one fine energy `Q_B`. The already
proved `chord_face_control` and `prediction_squared_le_cost`, followed
by the same filling argument as above, give the single-plaquette
coefficient `a_route=2(4L)^4+32 predictionGeometry`. It exceeds one
even before the frame-error term is included. For multiple plaquettes,
support overlap also needs to be charged. No cancellation or favorable
averaging may be inferred from this coefficient alone.

The next useful target is consequently a bound on the **original
likelihood average of the predicted energy exponential**, retaining
spatial averaging and frame cancellation. The proved transfer theorem
accepts such a law-dependent bound directly; a pointwise route majorant
is not required. The diagnostic checks 4,000 noncommuting products,
1,024 aligned equality cases, 18 exact single-link tilts, five incidence
counts, 13 noise rates, 1,000 Young-budget optimizations and 40 model
recursions. It does not supply the missing predicted-energy moment,
a selected-history certificate, separation decay, or a mass gap.

### Balanced rectangle energy and linear blocking with noise

The [linear blocking diagnostic](../../scripts/probe_yang_mills_linearized_blocking.py)
and its [record](../../data/yang_mills_linearized_blocking_diagnostic.json)
accompany the analytic arguments below. These arguments add no Lean
endpoints. They distinguish an estimate for actual noncommuting rectangles,
a repeated linear model, and exact conditional plaquette-noise calculations.
None establishes a bound for the full nonlinear evolving law.

First, the original roll weight has an exact balance property. Write the
fine period as `L` times the coarse period. One centered uniform roll is
uniform modulo `L` in each of the four coordinates; convolving with any
further independent rolls preserves this property. Consequently, for
every function `f` on fine sites,

```text
sum_(X coarse) sum_y w_J(y) f(LX+y) = L^(-4) sum_(z fine) f(z).
```

For fixed remaining rolls, the first roll and the coarse root enumerate
every fine site once. This is the centered block decomposition represented
by upstream `Ratio.assemble_bijective`. The identity retains wrapping
multiplicities and needs no patch buffer or assumption about the field.

An `L` by `L` rectangle can be filled by `L^2` elementary plaquettes,
with conjugations retained. The group chord triangle inequality and
Cauchy--Schwarz give

```text
chord(rect_L(U,z,ij))^2
  <= L^2 sum_(0<=a,b<L) chord(U_(z+a e_i+b e_j,ij))^2.
```

One explicit proof first builds a width-one strip using `strip_succ` and
`strip_chord` from [ConnectorGradient](ConnectorGradient.lean), then
adds strips in the other direction. If `R(n,m,x)` is the rectangle with
those side lengths, the exact recurrence is
`R(n+1,m,x)=U(x,i) R(n,m,x+e_i) U(x,i)^(-1) strip(m,x)`.
Thus no commuting-field identity is used. Summing over translations and
the six face orientations, each elementary plaquette is counted `L^2`
times. The balance identity cancels both factors of `L^2`:

```text
sum_(q coarse) rectangleEnergy(U,q)
 = L^(-4) sum_(z fine, i<j) chord(rect_L(U,z,ij))^2
 <= sum_(p fine) chord(U_p)^2.
```

This gives constant **one** for the sum of the actual raw rectangle
energies. It does not give constant one for the predicted plaquette
energy. The latter still involves connector dispersions and nonlinear
averaging. The diagnostic tests the exact balance and energy inequality
on four noncommuting periodic fields, including wrapped roll supports.

For the first variation about the flat field, those nonlinear corrections
are second order. At fixed finite geometry take `U(t)=exp(t A)`.
`frame_reference_bound` relative to an axial frame puts every actual
frame at `1+O(t)`, uniformly over the finite tags. Each connector then has
dispersion `O(t^2)`. The positive fixed branch cutoffs imply that, for
sufficiently small `t`, the minimizing and best-predictor branches apply.
`best_four_mean_defect` bounds the difference between the predicted loop
and the shared-sample loop mean by `O(t^2)`. In the latter loop,
`connector_face_value` cancels the internal endpoint frames exactly.
Conjugation by the remaining `1+O(t)` frame does not change its first
variation. No differentiability of a selected minimizing frame is assumed.

Writing `F=dA`, the resulting linear curvature operator is therefore

```text
(T F)_ij(X) = sum_y w_J(y) sum_(0<=a,b<L) F_ij(LX+y+a e_i+b e_j).
```

Linearized link noise adds `d eta` on the coarse lattice. This derivation
is a fixed-geometry statement; it does not bound its remainder uniformly
in the patch size, roll depth, or number of blocking steps. The 24
quaternion first-variation tests use arbitrary near-identity endpoint
frames to check cancellation and quadratic error. They do not compute
the actual minimizing selections.

There is an operator estimate that keeps the spatial averaging instead
of replacing it by a route-energy majorant. Use counting `l2` norms and
unitary Fourier transforms on each torus. Define

```text
u_L(q) = L^(-1) sum_(h=-(L-1)/2)^((L-1)/2) exp(i q h),
S_L(q) = sum_(a=0)^(L-1) exp(i q a),
g_r(k) = sum_(a=0)^(L-1) |u_L((k+2pi a)/L)|^(2r).
```

For coarse momentum `K`, its fine aliases are
`q=(K+2pi a)/L`, with four-component alias index `a`. The multiplier
from each fine alias to face `ij` is
`L^(-2) [product_mu u_L(q_mu)^J] S_L(q_i) S_L(q_j)`.
The factor `L^(-2)` is the ratio of the square roots of the coarse and
fine site counts. It is essential to this calculation. Since
`|S_L(q)|=L|u_L(q)|`, `T T*` is diagonal in the six face components, with

```text
t_ij(K) = product_mu g_(J+1_{mu=i or mu=j})(K_mu).
```

Finite Fourier orthogonality gives the two exact alias identities

```text
g_1(k) = 1,
g_2(k) = 1 - [(1-L^(-2))/6] |exp(i k)-1|^2.
```

For completeness, the coefficients of `|u_L|^2` are
`(L-|h|)/L^2` for `|h|<L`. Squaring this Fourier polynomial leaves only
the frequencies `0,+L,-L` after the alias sum. Their coefficients are
`(2L^2+1)/(3L^3)` and `(L^2-1)/(6L^3)`, respectively, which give the
displayed formula for `g_2`. As `|u_L|<=1`, for every `r>=2` we have
`0<=g_r<=g_2<=1`.

Let `lambda(K)=sum_mu |exp(i K_mu)-1|^2`. For `L>=3` and `J>=2`,

```text
1-t_ij(K) >= max_mu [(1-L^(-2))/6] |exp(i K_mu)-1|^2
           >= lambda(K)/27.
```

The Fourier matrix of the coarse exterior derivative from links to
faces is wedge multiplication by `exp(i K_mu)-1`; hence
`d d*<=lambda(K) I`. It follows that

```text
T T* + (1/27) d d* <= I.
```

This estimate holds at every volume, including the zero mode, where
`T T*=I` and `d d*=0`. The actual patch assumptions `L>=3,J>=4` are
within its range. The diagnostic checks 17,796 mode matrices and checks
the Fourier normalization independently using two dense spatial
convolution matrices.

Consider the explicitly defined linear model
`F_coarse=T F_fine+d eta`, with independent centered Gaussian link
noise of covariance `I/(beta_fine kappa)`. Assume
`beta_coarse<=beta_fine`. If the input covariance is bounded by
`K I/beta_fine`, the operator estimate gives

```text
Cov(F_coarse)
 <= [K T T* + kappa^(-1) d d*]/beta_fine
 <= K I/beta_coarse,                         K>=27/kappa.
```

Starting from a free curvature Gaussian with
`beta_UV Cov(F_UV)<=K_UV I`, take `K=max(K_UV,27/kappa)`.
For the usual exact-curvature projection model `K_UV=1`.
The bound then holds at every depth and volume, for arbitrary stepwise
`L>=3,J>=2`, under the stated monotonicity of beta. Monotonicity is an
explicit model hypothesis here, not a claim about the entire selected
calendar. The three finite covariance chains check this result and
preservation of the exact-curvature subspace. Their small periods test
the periodic algebra and do not satisfy the original patch buffer.

In particular, for any `m` distinct scalar face/color coordinates,

```text
E exp(s beta sum_(a=1)^m F_a^2) <= (1-2sK)^(-m/2),  0<=s<1/(2K).
```

This controls joint energy, which separate one-coordinate tail bounds
would not do. For a single predicted face, the previously derived
one-dimensional roll-peak bound `p_*<=3/(L sqrt(J))` gives a smaller
row norm whenever the roll support does not wrap and accumulate:

```text
||T_(one face)||^2 <= L^4 ||w_J||_2^2 <= L^4 p_*^4 <= 81/J^2.
```

For three color components this implies

```text
E exp(t beta_fine |F_pred(p)|^2) <= (1-162tK/J^2)^(-3/2).
```

At the coefficient `t=4kappa` used in the linear part of the earlier
averaged-control moment, the denominator is `1-648kappa K/J^2`.
For example, when `K_UV=1`, `kappa<=27` and `J=256`, this upper bound is
about `1.594`, uniformly in the depth of this linear model. This is a
model calculation, not a bound on the original likelihood mixture.

### Exact compact noise and its nonlinear plaquette moment

The linear model need not use a Gaussian approximation for the link
noise. Identify SU2 with unit quaternions `q=(q_0,v)` and let
`alpha=beta_fine kappa>0`. The actual noise density is proportional to
`exp(alpha q_0)` relative to uniform measure on the three-sphere. Define

```text
H(r) = integral_(S^3) exp(r q_0) dq = 2 I_1(r)/r,  H(0)=1,
A(r) = H'(r)/H(r) = I_2(r)/I_1(r),                r>0.
```

The Bessel notation is only for numerical evaluation; the following
inequality follows directly from the spherical integral. Rotational
invariance gives
`E exp(h dot v)=H(sqrt(alpha^2+|h|^2))/H(alpha)`.
Since `d log H/dr=A(r)<=1`, this is at most
`exp(|h|^2/(2alpha))`. The imaginary noise is thus jointly subgaussian
with proxy `I/alpha` at **every** positive alpha. It is centered by
inversion symmetry. No asymptotic Gaussian replacement is needed.

More generally, assume the fine field satisfies the joint linear-MGF
bound `E exp(<h,F>)<=exp(K|h|^2/(2beta_fine))` for all real `h`.
Using independent copies of the exact noise imaginary part in the
linear update `F_coarse=T F_fine+d v`, the same operator estimate
propagates that bound with `K>=27/kappa` and decreasing beta.
Integrating this linear-MGF bound against an auxiliary standard
Gaussian proves the displayed quadratic-energy moments, including
the single-predicted-face estimate. This extends the linear model
to a non-Gaussian input and exact compact noise, but still adds the
curvature noise linearly. It is not the actual group update.

There is also a stronger centered estimate that *does* control the
actual nonlinear noise update of one plaquette. Here is a proof of
the needed global moment inequality. Integration by parts in
`H(r)=(2/pi) integral_0^pi exp(r cos theta) sin(theta)^2 dtheta` gives
`H''+3H'/r=H`. Thus, putting `b(r)=A(r)/r`,

```text
r b'(r) = 1-4b(r)-r^2 b(r)^2,
b(r) = 1/4-r^2/96+O(r^4) near zero.
```

The positive zero of the right side as a function of `b` is
`c(r)=1/(2+sqrt(4+r^2))=1/4-r^2/64+O(r^4)`.
Initially `b>c`. At a first contact, `b'=0` and `c'<0`, which
precludes a crossing from above. Therefore `b>c` and `b'<0` on
`r>0`. It follows that `s -> log H(sqrt(s))` is concave on
`s>=0`, with its continuous derivative at zero.

For any fixed unit quaternion `Q` and any four-dimensional real vector
`h`, rotational invariance and this concavity give

```text
E exp(<h,eta Q>)
 = H(sqrt(alpha^2+2alpha<h,Q>+|h|^2))/H(alpha)
 <= exp(A(alpha)<h,Q> + [A(alpha)/(2alpha)] |h|^2).
```

In particular `E(eta Q)=A(alpha) Q`, and the quaternion-valued
increment about this conditional mean is subgaussian with proxy
`A(alpha) I/alpha`. The estimate includes radial tilts through zero;
it is stronger than a bound only for the imaginary part. The diagnostic
checks 232 centered four-dimensional tilts by independent angular
quadrature, as well as 64 imaginary-part tilts.

On a plaquette whose four edges are distinct, the four blocking noises
are independent. Their law is conjugation and inversion invariant.
Moving the four deterministic predicted links to the right therefore
identifies the output holonomy in law with
`eta_1 eta_2 eta_3 eta_4 Q`, where `Q` is the predicted holonomy and
the `eta_i` have the original independent noise law. Applying the
preceding conditional MGF bound successively gives

```text
a = A(alpha)^4,
v_4 = [A(alpha)/alpha] [1+A(alpha)^2+A(alpha)^4+A(alpha)^6],
E exp(<h,Q_out-aQ>) <= exp(v_4 |h|^2/2).
```

For `0<=sigma<1/(2v_4)`, integrate against a four-dimensional
standard Gaussian to obtain the actual conditional energy bound

```text
E_noise exp(sigma chord(Q_out)^2)
 <= (1-2sigma v_4)^(-2)
    exp( sigma [a chord(Q)^2+(1-a)^2] / (1-2sigma v_4) ).
```

Here `|aQ-1|^2=a chord(Q)^2+(1-a)^2`. Thus the radial bias is
retained explicitly. Averaging this inequality over the original
input and tags requires only the corresponding predicted-energy
moment at coefficient `sigma a/(1-2sigma v_4)`; it makes no
assumption about the input law. This argument is analytic, not yet
a Lean extension of `pushed_energy_moment`.

As `alpha` grows, `A(alpha)=1-3/(2alpha)+O(alpha^(-2))`,
`a=1-6/alpha+O(alpha^(-2))` and `v_4=4/alpha+O(alpha^(-2))`.
At `sigma=lambda alpha`, for fixed `lambda<1/8`, the denominator
tends to `1-8lambda`, the extra bias exponent tends to zero, and
the flat-prediction bound remains uniform. Its exponent `-2` is
an upper bound; the exact flat limit derived above has exponent
`-3/2`. The admissible threshold approaches the sharp `alpha/8`
four-link threshold. The diagnostic checks 36 nonflat and flat
moments against the SU2 character expansion of the exact four-fold
noise convolution, using 90-digit arithmetic and comparing 150-
and 200-term sums. These numerical checks support the written proof;
they are not a formal error certificate for the infinite series.

The centered estimate also gives a **joint conditional noise bound**
with the shared edges retained. Let `B` be a nonempty set of `M`
plaquettes, each with four distinct edges, and let `k` be the maximum
number of these plaquettes incident to any one edge. In four dimensions
`k<=6`. Fix the predicted configuration. Reveal its independent link
noises in any deterministic order, and consider the Doob martingale of
`sum_(p in B) <h_p,Q_out,p>`, with `h_p` real four-dimensional vectors.

Each plaquette holonomy is linear in the four real coordinates of each
of its individual noises; inversion is quaternion conjugation and is
also real linear. Its conditional expectation replaces each unrevealed
noise by `A(alpha)` times the identity. At edge `e`, write `r_p(e)` for
the number of still-unrevealed edges of plaquette `p`, excluding `e`.
The martingale increment is consequently

```text
<b_e, eta_e-A(alpha)1>,
|b_e| <= sum_(p containing e) A(alpha)^(r_p(e)) |h_p|.
```

The coefficient depends only on already revealed noises. Products of
these unit quaternions and the predicted unit links act orthogonally,
which proves its norm bound. Apply the exact centered one-link MGF
conditionally, then iterate. Cauchy--Schwarz at each edge gives

```text
sum_e [sum_(p containing e) A^(r_p(e)) |h_p|]^2
 <= k sum_p [1+A^2+A^4+A^6] |h_p|^2.
```

For each face its four reveal ranks are exactly `0,1,2,3`, regardless
of the global edge order. Therefore the full `4M`-dimensional vector
`Q_out-a Q_pred` is conditionally subgaussian with proxy `k v_4 I`.
This conclusion uses the independent link noises, not independent
plaquettes. A torus of side at least two has the required distinct
edges within each face; degenerate faces with repeated edges are not
covered by this argument.

Set `D=1-2sigma k v_4>0`. Gaussian integration now gives the exact
nonlinear conditional energy estimate

```text
E_noise exp(sigma Q_B(V))
 <= D^(-2M) exp(sigma M(1-a)^2/D)
                  exp((sigma a/D) Q_B(prediction)).
```

Averaging with the original input measure and original tag likelihood
is legitimate because all terms are nonnegative and the configuration
spaces are compact. The actual pushed-law bound is thus

```text
E_pushed exp(sigma Q_B)
 <= D^(-2M) exp(sigma M(1-a)^2/D)
    E_input sum_tags likelihood(U,tag)
                 exp((sigma a/D) Q_B(prediction(U,tag))).
```

No evolved-law identification is assumed. The prediction coefficient,
the prefactor, and the shared-edge load are explicit. At weak coupling
the admissible noise ceiling approaches `alpha/(8k)`, while the earlier
fixed-factor energy comparison required `alpha/(16k)`. A strict margin
below the new ceiling is still needed for a uniform prefactor.
The diagnostic checks the exact martingale decomposition, its centering,
and its incidence budget in 18 single-face, sparse and full-face cases
on periods two and three. It uses arbitrary unit noise samples for this
algebra check; it is not a Monte Carlo estimate of a joint moment.
This joint conditional argument, like the single-face argument, is
analytic and has not been added to the Lean replay.

The bound reduces the remaining evolving-law question to the original
prediction mixture. It does not supply that source moment, control its
prefactor through many steps, or show that the nonlinear predictor
preserves the linear model's low-momentum damping.

There is a specific reason that a generic small nonlinear error does
not suffice for the operator argument. For fixed `L,J`, the retention
`t_ij(K)` tends to one as nonzero `K` tends to zero. Replacing `T` by
`(1+epsilon) T` violates the same covariance ceiling at unchanged beta
for any fixed positive epsilon. The diagnostic exhibits nine such
violations on exact-curvature modes, so removing the constant mode
does not fix this loss. When beta changes, the coupling ratio can
pay for some error; that budget must be checked rather than discarded.
The next calculation identifies one such budget explicitly.

### Nonlinear noise at zero momentum and the coupling budget

Take a flat prediction, independent original SU2 link noises, and a
periodic lattice of side at least three. Write `Z_p=Im(Q_out,p)`, using
the three imaginary quaternion coordinates. This is an actual
nonlinear noise calculation. Its covariance has an exact decomposition:

```text
b = A(alpha)/alpha,
s = b A(alpha)^6,
r = [1-(1-4b)^4]/4 - 4b A(alpha)^6,
Cov(Z) = s d d* + r I,                         r>0.
```

The matrices on plaquettes are tensored with the identity on the three
color coordinates. To verify the formula, a single noise has
`E(v_i v_j)=b delta_ij` and `E(q_0^2)=1-3b`.
Successive multiplication by independent central noises sends the
second scalar moment `x` to `b+(1-4b)x`. After four links, the variance
of each imaginary component is `[1-(1-4b)^4]/4`. Distinct faces on
the stated lattice share at most one edge. If they share edge `e`,
conditional expectation over their other links gives
`E(Z_p|eta_e)=sign(p,e) A^3 Im(eta_e)`.
Their cross covariance is therefore `s` times the signed incidence
product. Disjoint faces have zero covariance. The diagonal of `d d*`
is four, giving the displayed remainder.

Positivity of covariance at zero momentum shows `r>=0`. Strict
positivity follows because the total imaginary curvature in one
orientation is not identically zero: constant noncommuting link
quaternions give a nontrivial commutator with nonzero imaginary part.
Every neighborhood of that configuration has positive noise measure.
Color rotation invariance then gives strict positivity in each color.
Thus a pure bound `Cov(Z)<=C d d*` is false even for flat prediction
at any finite coupling. This is a concrete obstruction to imposing an
exact derivative-only noise bound; it is not an obstruction to a mass gap.

The remainder is quantitatively small:

```text
0<r<=36/alpha^2,       r=12/alpha^2+O(alpha^(-3)) as alpha grows.
```

For the upper bound, the Riccati equation for `A` above implies
`A(alpha)>=1-3/(2alpha)`. For `alpha<=3/2` this is immediate. For
larger alpha, comparison with `g(alpha)=1-3/(2alpha)` works because,
at a possible contact, `A'-g'=3/(4alpha^2)>0`, precluding a crossing
from above. Also `0<b<=1/4`, `b<=1/alpha`, and
`[1-(1-4b)^4]/4<=4b`. Hence
`r<=4b(1-A^6)<=24b(1-A)<=36/alpha^2`.
The diagnostic checks 81 coupling values and the asymptotic coefficient.

This identifies a way to absorb an isotropic second-order remainder
without a volume-dependent spectral gap. Consider the auxiliary
additive update `F_coarse=T F_fine+Z`, where `Z` is this independent
flat-prediction nonlinear noise field. Suppose
`beta_fine-beta_coarse>=delta>0`, and take

```text
K >= max(K_UV, 27/kappa, 36/(kappa^2 delta)).
```

Then the operator balance and the exact noise covariance give

```text
Cov(F_coarse)
 <= K I/beta_fine + 36 I/(kappa^2 beta_fine^2)
 <= K I/beta_coarse.
```

Indeed `1/beta_coarse-1/beta_fine` is at least
`delta/beta_fine^2`. The diagnostic checks nine such budgets with
the exact Fourier covariance, including the constant mode. This is
a covariance theorem for the stated additive model, not a joint
exponential-moment theorem or the actual predictor-plus-noise update.
It shows why a remainder of order `beta^(-2)` need not accumulate
without control: a positive coupling drop supplies the needed margin.

For the full construction one would still need the corresponding
joint moment estimates for the original predictor and its nonlinear
remainder, with constants compatible with the actual calendar.
The coupling-drop condition has not been instantiated for an entire
selected history here. Neither the covariance bounds nor the new
conditional noise moments establish spectral contraction, exponential
decay in physical imaginary time, or a mass gap.

### Covariant noise structure at an arbitrary predicted configuration

The [covariant-noise diagnostic](../../scripts/probe_yang_mills_covariant_noise.py)
and its [record](../../data/yang_mills_covariant_noise_diagnostic.json)
extend the preceding calculation to arbitrary deterministic predicted
links. The results below concern the actual compact nonlinear noise
update, not a replacement by additive Gaussian noise. They remain
analytic arguments, separate from the Lean replay.

Fix predicted links `P_e` and write `V_e=eta_e P_e`, with the original
independent SU2 noises at `alpha=beta_fine kappa`. Around a plaquette,
let the positive stored links be `P1,P2,P3,P4`, with the last two
traversed backwards, and set `H=P1 P2 P3^-1 P4^-1`. Put

```text
Y_p = Im(H_out,p H_p^-1),
(D_P xi)_p = xi_1 + Ad(P1) xi_2
             - Ad(P1 P2 P3^-1) xi_3 - Ad(H) xi_4.
```

This is the derivative of the plaquette holonomy under left link
perturbations, expressed relative to the predicted holonomy. Each
nonzero block is a signed orthogonal matrix. The formula retains
all ordered products. Under a site gauge transformation, its output
transforms at the plaquette root and its input at the source of each
stored edge. Thus it does not assume that the predicted links can
be put close to the identity in a single global gauge.

Write `A=A(alpha)`, `b=A/alpha`, and use the same `r` as in the flat
noise calculation. On a torus of side at least three,

```text
Cov(Y | P) = b A^6 D_P D_P* + r I,       0<r<=36/alpha^2.
```

To prove this, hold one noise `eta_e` fixed and average the other three
around a face. Its relative imaginary holonomy has conditional mean
`A^3 (D_P)_(p,e) Im(eta_e)`. Different plaquettes sharing just that edge
are independent conditional on its noise. Their cross covariance is
therefore the corresponding block of `b A^6 D_P D_P*`. Disjoint faces
are independent. A single relative holonomy has the same central
four-noise law as in the flat case, so its imaginary covariance is
`[1-(1-4b)^4] I/4`. Since the diagonal block of `D_P D_P*` is `4I`,
the diagonal difference is exactly `rI`. The side-length restriction
ensures that two distinct faces share at most one edge.

Equivalently, the exact decomposition

```text
Y = A^3 D_P Im(eta) + R
```

has `E(R|P)=0`, `E(R Im(eta_e)^T|P)=0` for every edge, and
`Cov(R|P)=rI` on the stated geometry. This is orthogonality, not
independence between `R` and the linear term. In fact
`E(R_p|eta_e,P)=0` for any one edge in that face. Expanding in the
centered quaternion noises `delta_e=eta_e-A1` identifies `R` as the
imaginary part of terms containing at least two distinct centered
noises. This explains the second-order covariance remainder.

The diagnostic verifies 12 local covariance calculations, 120 shared-edge
cross covariances and 144 gauge-transformed derivative blocks. Its
12-point one-link cubature matches the exact first and second quaternion
moments. Tensoring it over four noises therefore integrates these
multiaffine-loop means and covariances exactly, apart from floating-point
error. It does **not** integrate exponential moments exactly.

### Joint exponential control of the nonlinear noise remainder

There is also an unconditional-in-noise tail estimate for `R`, with
the prediction still fixed but arbitrary. For one face define
`Q=sum_(four edges) price(eta_e)` and `u=1-A`. The unit-quaternion
product expansion gives the deterministic bounds

```text
|R_p|<=5,
|R_p| <= (3/2) sum_e |eta_e-A1|^2
      <= 3 [Q+2u^2].
```

Here is a noncommutative second-order identity that avoids a loss in
the coefficient. For contractions `a,b,c,d,p,q,r,s`, put
`x=a-p,y=b-q,z=c-r,w=d-s`. The product minus its constant and
first-order parts is exactly

```text
abcd-pqrs-[xqrs+pyrs+pqzs+pqrw]
 = xycd+xqzd+xqrw+pyzd+pyrw+pqzw.
```

Its norm is at most the sum of the six pair products of
`|x|,|y|,|z|,|w|`, hence at most `3/2` of their squared-norm sum.
No factors are commuted. In a relative noisy holonomy the four
noises are conjugated or inverted unit quaternions; choose all four
base factors equal to `A1`. The displayed bound follows, since the
imaginary part removes the constant and radial first-order terms.
The diagnostic checks this identity on 1,000 noncommuting examples.
Also `|eta-A1|^2=2A price(eta)+u^2`. The cap five follows directly
from `|Y_p|<=1` and the four linear noise terms of norm at most one.

For `0<=t<=1/60`, set `Qtilde=Q+2u^2`. The cap and the quadratic
bound yield

```text
exp(t alpha |R_p|^2)-1
 <= [288 t/alpha] exp((15t+1/4) alpha Qtilde).
```

Indeed `|R|^2<=15 Qtilde` controls the exponential, while
`|R|^2<=9 Qtilde^2` controls its prefactor; use
`exp(x)-1<=x exp(x)` and
`Qtilde^2<=32 exp(alpha Qtilde/4)/alpha^2`.
This is the same capped-moment mechanism already formalized in
[CappedDispersionMoment](CappedDispersionMoment.lean), here applied
analytically to the explicit noise remainder.

For these noise integrals a sharp partition-ratio estimate is available:

```text
z(c alpha)/z(alpha) <= c^(-3/2),          alpha>0, 0<c<=1.
```

For a direct proof, SU2 Haar price `q` has density proportional to
`q^(1/2)(2-q)^(1/2)` on `[0,2]`. Substitute `x=cq` into `z(c alpha)`.
The remaining factor `sqrt(2-x/c)` and its support are both bounded
by those in `z(alpha)`, leaving the factor `c^(-3/2)`. Alternatively,
integrate the earlier inequality `1-A(alpha)<=3/(2alpha)`.
Thus, for `s=15t+1/4<=1/2`,

```text
E exp(s alpha Qtilde)
 = exp(2s alpha u^2) [z((1-s)alpha)/z(alpha)]^4
 <= 64 exp(9/(4alpha)),                  alpha>=1.
```

It follows that

```text
E exp(t alpha |R_p|^2) <= 1+C_R t/alpha,
C_R = 18432 exp(9/4),                    0<=t<=1/60, alpha>=1.
```

The constant is deliberately conservative. Its useful feature is the
inverse-alpha excess, with no small-noise event discarded and no
assumption on the predicted field.

This estimate extends to a set `B` of `M` plaquettes with the original
shared noises. Each edge belongs to at most six faces; a face therefore
has at most twenty other faces sharing one of its edges. Color the face
dependency graph using at most 21 colors. Within a color the noise sets
are disjoint, so the remainders are independent conditional on the
prediction. Holder's inequality across the colors gives

```text
E_noise exp(t alpha sum_(p in B) |R_p|^2)
 <= (1+21 C_R t/alpha)^(M/21)
 <= exp(C_R t M/alpha),                  0<=t<=1/1260, alpha>=1.
```

Using empty classes makes the 21-color expression valid even if fewer
colors suffice. This moment argument needs only four distinct edges
within each face, so it holds on side lengths at least two. The
diagnostic checks disjointness within the constructed color classes
on periods two, three and four. Its 25,000 noncommuting samples check
the pointwise remainder and capped-exponential inequalities. Its exact
one-link ratio checks justify the scalar integral budget; they are
separate from the covariance cubature.

### The full quaternion update and the remaining prediction estimate

The imaginary relative coordinate alone would not control every large
holonomy: in particular it vanishes at minus the identity. The same
expansion also controls the **full** quaternion update, retaining its
radial component. Define `Dtilde_P xi` facewise by
`(0,(D_P xi)_p) H_p`. Then, exactly,

```text
H_out = A^4 H + A^3 Dtilde_P Im(eta) + E.
```

The remainder is conditionally centered and orthogonal to the displayed
linear term. In relative coordinates it is
`H_out H^-1-A^4 1-A^3(0,D_P Im(eta))`. The previous higher-order
product bound now has one additional first-order radial term,
`A^3 sum_e (eta_(e,0)-A)`. With `u=1-A`, its absolute value is at
most `Q+4u`. Therefore

```text
|E_p|<=6,
|E_p| <= 4 Q+4u+6u^2 = 4 Qhat,
Qhat = Q+u+(3/2)u^2.
```

For `t<=1/96`, use the cap to bound `|E|^2<=24 Qhat`, and the
other bound to obtain `|E|^2<=16 Qhat^2`. The same scalar argument
gives an excess at most
`[512t/alpha] E exp((24t+1/4) alpha Qhat)`.
Since `u^2<=u` and `alpha u<=3/2`, its source moment is at most
`64 exp(15/8)` for `alpha>=1`. The 21-color argument consequently gives

```text
E_noise exp(t alpha sum_(p in B) |E_p|^2)
 <= exp(C_E t M/alpha),
C_E = 32768 exp(15/8),                  0<=t<=1/2016, alpha>=1.
```

This includes rare large errors and is uniform over the prediction.
It is a bound for the actual nonlinear kernel remainder, not a
claim that a covariance estimate determines exponential tails.
The diagnostic separately checks the full remainder's covariance,
pointwise bounds and exact scalar source moments.

There is a useful operator form of the resulting one-step energy
estimate. Stack the quaternion coordinates on `B`, and write

```text
h = A^4 H-1,
Sigma_P = b A^6 Dtilde_P Dtilde_P*.
```

The linear term has joint MGF bounded by the centered Gaussian with
covariance `Sigma_P`, by the exact one-link imaginary-noise bound.
Let `p,q>1` satisfy `1/p+1/q=1`, choose `epsilon>0`, and put
`v=p sigma(1+epsilon)`. If

```text
I-2v Sigma_P is positive definite,
q sigma(1+1/epsilon)/alpha <= 1/2016,
```

Young's inequality, Holder's inequality and Gaussian integration imply

```text
E_noise exp(sigma sum_(p in B) chord(H_out,p)^2)
 <= det(I-2v Sigma_P)^(-1/(2p))
    * exp(sigma(1+epsilon)
                 <h,(I-2v Sigma_P)^(-1)h>)
    * exp(C_E sigma(1+1/epsilon) M/alpha^2).
```

Here the letters `p,q` in the inequalities are Holder exponents, not
plaquettes. No independence between the linear noise and its remainder
was assumed. The determinant and quadratic form retain the covariant
spatial derivative, while the nonlinear remainder contributes an
explicit `M/alpha^2` cost at fixed sigma. This estimate has a smaller
exponent range than the earlier isotropic noise estimate; its purpose
is to preserve the spatial structure needed for iteration.

The unresolved step is now precise: control the original predictor's
joint moments together with this prediction-dependent derivative and
the accumulating prefactors. The flat Fourier inequality does not
automatically hold with `D_P`, and covariance orthogonality does not
permit factoring the two noise terms' exponential moments. No bound
for the full evolved law, physical-time decay, or mass gap follows yet.

One earlier auxiliary hypothesis can now be checked on the actual
selected-history tail. Let `b0=G.slopeConstant>0`; upstream
`Gauge.slopeConstant_pos` gives this for a simple gauge group. For any
`History.Selected` trajectory and `m<N`, `Transfer` and `Fits.driftSmall`
give, with `L=block m` and `j=J(m+1)`,

```text
beta_(m+1)-beta_m >= b0 log L-drift_(m+1)
                    >= (b0-j^(-2)) log L.
```

`Fits.deep` supplies a level `m0`, independent of the ultraviolet depth
`N` and period index, after which `j^(-2)<=b0/2`. Since `L>=3`,

```text
beta_(m+1)-beta_m >= delta = (b0/2) log 3 > 0
                                      for m0<=m<N.
```

This is a direct consequence of the represented history's existing
contracts; it does not invoke a beta-function interpretation or infer
increments from `Running` alone. It supplies the positive tail drop
used in the earlier additive covariance model. For example,

```text
sum_(j=m+1)^N beta_j^(-2) <= 1/(delta beta_m),    m>=m0,
```

by summing
`beta_j^(-2)<=(beta_(j-1)^(-1)-beta_j^(-1))/delta`.
It does not similarly bound the sum of inverse first powers, and does
not control growth of the number of plaquettes in a pulled-back support.
Those distinctions matter: the nonlinear-remainder moment has exponent
`C_E t M/alpha`, whereas covariance alone has a remainder of order
`alpha^(-2)`. The selected-history tail drop therefore resolves a
covariance budget, not the outstanding joint exponential-moment iteration.

### Actual predictor normalization and endpoint gauge response

[PredictorRadialResponse](PredictorRadialResponse.lean) adds finite
comparisons for the actual best predictor. Let `M_Y=sum_y w_y encode(Y_y)`,
`r=|M_Y|`, and define `M_Z,s` similarly. The existing exact identity
`M_Y=r encode(best Y)` now gives the formal radial subtraction formula

```text
|M_Y-M_Z|^2 = (r-s)^2 + r s distance(best Y,best Z)^2
             <= sum_y w_y distance(Y_y,Z_y)^2.
```

The inequality on the second line applies to the entire preceding
expression. These are the original roll weights. No normalization of
the input field or replacement of the tag law is made. The module also
proves `bondCost(Y,best Y)=1-r`, so `usesBest` implies
`r>1-predictor_cut`. In particular, if both inputs use the best branch
and `predictor_cut<=1`,

```text
(1-predictor_cut)^2 distance(best Y,best Z)^2
 <= sum_y w_y distance(Y_y,Z_y)^2.
```

The exact formula retains both radii and their radial difference;
replacing them by the cutoff gives only a coarser consequence. These
finite identities do not assert that normalizing a mean is nonexpansive.

There is a more informative analytic derivative formula on a nonzero
mean. Write `P=M_Y/r` and `Y_y P^-1=(s_y,v_y)` as a unit quaternion,
and vary the inputs by `Y_y(t)=exp(t xi_y)Y_y`, with imaginary
quaternion generators identified with vectors in three dimensions.
The left generator of the predicted link is

```text
B_Y xi = (1/r) sum_y w_y [s_y xi_y + xi_y cross v_y].
```

Here `sum w_y s_y=r` and `sum w_y v_y=0`. Consequently common left
rotations pass through exactly: `B_Y(constant xi)=xi`. Common right
rotations also pass through exactly:

```text
B_Y(-Ad(Y_y) zeta) = -Ad(P) zeta.
```

Both statements follow directly by differentiating the equivariance of
the nonzero normalized mean. They can also be verified in the displayed
formula. In particular, if `D=1-r^2` is connector dispersion, then

```text
|B_Y xi-sum_y w_y xi_y|
 <= sqrt(D/(1-D)) sqrt(Var_w(xi)).
```

To see the bound, subtract the weighted mean of `xi` first. The linear
matrix `s_y I-[v_y]_cross-rI` has squared operator norm
`(s_y-r)^2+|v_y|^2`; its weighted average is `D`. Weighted
Cauchy--Schwarz gives the result. This controls a fluctuation of the
input variation, rather than charging a common gauge rotation as an
error in curvature.

The derivative's exact Gram matrix, when the input uses the weighted
norm `sum w_y |xi_y|^2`, is

```text
B_Y B_Y* = [I-sum_y w_y v_y v_y^T]/r^2.
```

It lies between `I` and `I/(1-D)`. For `D>0` its trace is strictly
larger than three, so there are amplified directions even though
common left rotations pass isometrically. In the unweighted counting
input norm, the numerator instead contains `sum w_y^2 I` and
`sum w_y^2 v_y v_y^T`. Spatial averaging is retained in that norm.
Thus this calculation supplies an explicit dispersion-dependent
response cost, not a contraction theorem for the spatial predictor.

It also gives a finite-update remainder bound. For any two nonzero
vectors `M,N`, with radii `r,s`, directions `u,v`, and `delta=N-M`,

```text
|v-u-r^(-1) Pi_(u perpendicular) delta|
 <= (3/(2rs)) |delta|^2.
```

Its tangential error is at most `|delta| |r-s|/(rs)`, and its radial
error is `1-<u,v><=|delta|^2/(2rs)` by radial subtraction. For unit
connector inputs put `g_y=Z_y Y_y^-1`, `v_y=Im(g_y)` and
`Q=sum w_y price(g_y)`. Separating the real part of `g_y-1` gives

```text
|best(Z) best(Y)^(-1)-1-(0,B_Y v)| <= [3/(rs)+1/r] Q.
```

Here the notation `v_y` denotes the finite change, not the preceding
baseline coordinates. The estimate uses
`|M_Z-M_Y|^2<=2Q` and retains both mean radii. It holds without a
small-increment assumption as long as the means are nonzero. On a
best-branch region with cutoff less than one, the radii are bounded
away from zero by the actual branch condition. These derivative and
finite Taylor remainder arguments have not yet been formalized.

### Uniform response of a minimizing frame

The second analytic ingredient concerns the actual minimizing-frame
score. At a minimizing frame, change coordinates so that this frame
is the constant identity, and call its framed path transports
`K_xyk`. Assume `chord(K_xyk)<=delta<=1/8`, as supplied on the
minimizing branch by `actual_via_small` for the compatible kernel
choice `frame_cut<=1/168`. Let `xi_x` be left frame generators.
Use uniform averages over patch points and path orders, exactly as
in the original score.

For a single path write `K=(s,v)`. Differentiating the actual
quaternion price gives

```text
d^2/dt^2 price(exp(t xi_x) K exp(-t xi_y)) at t=0
 = s |xi_x-xi_y|^2 + 2 v dot (xi_x cross xi_y).
```

At a stationary frame the full Hessian annihilates common left
generators, by global conjugation invariance. Subtract the uniform
mean of `xi`. Since `s>=1-delta^2/2` and `|v|<=delta`, averaging the
identity and applying Cauchy--Schwarz give

```text
Hess(score)[xi,xi] >= c_delta Var(xi),
c_delta = 2-2delta-delta^2 > 0.
```

There is no factor depending on the number of patch points. In the
center-pinned coordinates of the original minimizer, a nonzero tangent
vector has positive variance; hence this Hessian is invertible. The
score and finite route transports are smooth, so the finite-dimensional
implicit-function theorem gives a smooth local critical frame. The
actual branch's uniqueness and compactness identify this frame with
the selected minimizer locally: unique minimizers are continuous under
these finite compact perturbations and must enter that neighborhood.
This supplies a local differentiability argument on the open minimizing
branch; it asserts nothing about a cutoff crossing.

Now vary the frozen-frame path transports with left generators
`eta_xyk`, and let `xi` be the derivative of the selected frame.
The mixed derivative acting on a test frame generator `zeta` is

```text
-average_(x,y,k) Re[(zeta_x-zeta_y) eta_xyk K_xyk].
```

Its absolute value is at most `sqrt(2 Var(zeta)) sqrt(E)`, where
`E=average_(x,y,k) |eta_xyk|^2`. Differentiating stationarity, testing
with `xi` and using the Hessian lower bound gives

```text
Var(xi) <= 2 E/c_delta^2.
```

The source is the derivative of the actual route transports with the
frame frozen. It is not a bare independent link fluctuation. Its
geometry and its moment under an evolving field law remain to be
controlled.

The estimate also works with arbitrary output sampling weights, without
the large comparison factor between roll and uniform weights. Define

```text
E_x = (1/2) average_(y,k) [|eta_xyk|^2+|eta_yxk|^2],
E_w = sum_x w_x E_x,                  sum_x w_x=1, w_x>=0.
```

Differentiate the exact row-alignment equation from
[MinimizingFrameRows](MinimizingFrameRows.lean). After subtracting the
uniform mean of `xi`, its row coefficient obeys
`lambda_x>=lambda0=1-delta^2/2`. The remaining frame term has norm
at most `delta sqrt(Var(xi))`; the incoming/outgoing transport term
has norm at most `sqrt(E_x)`. Therefore

```text
sum_x w_x |xi_x-average(xi)|^2
 <= [4delta^2/(lambda0^2 c_delta^2)] E + [2/lambda0^2] E_w
 <= E/16 + 3 E_w,                         delta<=1/8.
```

This includes the original roll law, point masses, and weights with
zeros. It does not require a bounded ratio of roll weight to uniform
weight. The only source quantities are the uniform and weighted row
energies of the actual path variation.

### Composing the frame and predictor responses

For an actual connector `Y_y=h_s(y) p_y h_t(y)^(-1)`, let `xi_s,xi_t`
be the left frame generators and `omega_y` the left generator of the
intervening segment. Its left generator is exactly

```text
zeta_y = xi_s(y)+Ad(h_s(y)) omega_y-Ad(Y_y) xi_t(y).
```

Choose the uniform frame averages `a_s=average(xi_s)` and
`a_t=average(xi_t)`, and let a superscript zero denote subtraction of
these constants. The best predictor responds as

```text
B_Y zeta = a_s-Ad(P) a_t
            + B_Y [xi_s^0+Ad(h_s) omega-Ad(Y) xi_t^0].
```

The first two terms are exactly a coarse-site gauge variation. Around
the coarse plaquette their generator is `a_root-Ad(H)a_root`; the
resulting holonomy variation is a conjugation and its chord-energy
derivative is zero. Only the centered frame variations and segment
variation need a physical estimate. The preceding weighted row bound
controls the centered frame contribution with the actual roll weights.
No site or bond tag was resampled to obtain this cancellation.

The [predictor-response diagnostic](../../scripts/probe_yang_mills_predictor_response.py)
and [record](../../data/yang_mills_predictor_response_diagnostic.json)
check nine weighted means, nine finite frame arrays, 27 weighted frame
response budgets, and 100 noncommuting loop gauge cancellations. The
frame arrays have exactly stationary constant baselines, constructed
from divergence-free imaginary transports. The perturbed frames are
numerically stationary solutions, not certified original selected
patch frames. Finite differences check the predicted derivative and
Hessian, but do not replace the analytic argument or constitute a
Lean proof of differentiability.

The remaining work is to combine these response estimates with the
route geometry and joint source-law bounds, retaining the spatial
averaging needed for a uniform nonlinear iteration. Fallback branches
and changes in the original tag probabilities remain outside this
derivative argument. These estimates do not establish exponential
correlation decay or the physical mass gap.

### Original tag means and the predictor cutoff

The hard cutoff needs separate treatment from the local derivative.
This can be seen exactly, without changing the original tag law. For a
connector `Y`, write `M=sum w_y encode(Y_y)=r P`, with
`P=encode(best Y)`, `0<=r<=1`, and `c=predictor_cut`. The quaternion
mean over the original bond tags is

```text
m(Y) = P       if 1-r<c,
       r P     if 1-r>=c.
```

On the first branch the uniformly sampled unused tag always outputs
`best Y`; on fallback, `predictorMass` is exactly the original roll
weight. The identity also holds at `r=0`, where `r P=0` regardless of
the chosen best direction. Independent original link noise with
`alpha=beta*penalty>0` multiplies this mean by
`A=I_2(alpha)/I_1(alpha)>0`.

For `0<c<1`, a continuous family of connectors crossing `r=1-c`
therefore has a noisy mean jump of size **`A c`**. For a concrete
connector-input family using the original roll weights, let the values
be `exp(theta v)` on the negative first-coordinate halfspace and
`exp(-theta v)` elsewhere, with `|v|=1`. If the first set has roll
mass `p`, then

```text
r(theta)^2 = 1-4p(1-p) sin(theta)^2.
```

Whenever `4p(1-p)>2c-c^2`, the family crosses the cutoff at a nonzero
radius. The scalar observable given by inner product with the limiting
best quaternion is bounded by one and is 1-Lipschitz for chord distance.
Its mean jumps by `A c`. Thus noise does not make this connector-input
kernel continuous at that cutoff; a global derivative or Lipschitz
estimate through the cutoff is false. The corresponding total-variation
distance between the two limiting output laws is at least `A c/2`.
This example has **not** been realized as connectors of the selected
frames of a single fine configuration, so it is not asserted as a
discontinuity theorem for the entire fine-to-coarse kernel.

Finite couplings remain available. With nonzero means `r P` and `s Q`,
the natural coupling of two best branches has mean squared chord cost
`|P-Q|^2`. For two fallback branches, couple the same original roll
index; its cost is `sum w_y |Y_y-Z_y|^2`. Across branches, with `Y`
using best and `Z` using fallback, the exact cost is

```text
sum_y w_y |P-Z_y|^2
 = 2(1-s)+s|P-Q|^2
 <= 2(1-s)+|M_Y-M_Z|^2/r.
```

The last inequality is radial subtraction. Multiplying both coupled
outputs by the same original noise preserves these chord costs. The
nonvanishing first term is an explicit boundary cost, not a derivative
error that tends to zero with the input change.

There is also an exact gauge-invariant first-moment formula. Condition
on the fine field and the original site-frame tags. On a plaquette
with four distinct links, let `P_e=best(Y_e)`, `r_e=|M_e|`, and set
`rho_e=1` on best and `rho_e=r_e` on fallback. Put
`R=product_e rho_e` and `H=P_1 P_2 P_3^-1 P_4^-1`. Independence of
the original bond tags and noises, after this conditioning, gives

```text
E_(bond tags, noise) H_out = A^4 R H,
E_(bond tags, noise) chord(H_out)^2 = 2(1-A^4 R Re(H)).
```

In particular the difference from using best on all four bonds is
`2 A^4 (1-R) Re(H)`, whose absolute value is bounded by
`2 A^4 sum_(fallback e) (1-r_e)`. If `D_e=1-r_e^2` and
`d_c=2c-c^2`, fallback implies `D_e>=d_c`, so this sum is at most
`sum_(fallback e) D_e^2/d_c`. The original site-tag mixture can be
integrated afterward. This first-moment identity does not imply a
joint exponential moment or covariance contraction.

### Neighboring minimizing frames exclude the predictor cutoff

For an important region of the actual fine field, the cutoff issue can
be excluded geometrically. Let both endpoint patches of a coarse bond
use their minimizing frames, write `gamma=frame_cut`, and put
`delta=21 gamma`. The existing Lean theorem `actual_via_small` bounds
every framed coordinate-route transport in each patch by `delta`.

Use source-cover coordinates, let `a=L e_i` be the displacement to the
target center, and denote the two actual frames by `h_s,h_t`. Every
point of positive roll weight satisfies
`|y_j|<=J floor(L/2)`. Thus `a`, `y`, and `y+a` all belong to the
source patch of radius `(J+3)L`. This uses the roll support, rather
than asserting the shifted inclusion for every point of the patch.

Let `p_y` be the straight transport from `y` to `y+a`. Choose any
coordinate order and let `T_y` be the transport from `y+a` to `a`.
It is also the target-cover transport from `y` to its center. Define

```text
K_1(y)=h_s(y) p_y h_s(y+a)^-1,
K_2(y)=h_s(y+a) T_y h_s(a)^-1,
K_3(y)=h_t(y) T_y.
```

These are three of the actual framed coordinate-route transports;
`h_t(0)=1` by the original pinning. Direct multiplication gives the
noncommutative overlap identity

```text
Y_y = K_1(y) K_2(y) h_s(a) K_3(y)^-1.
```

Consequently `distance(Y_y,h_s(a))<=3 delta` on the entire roll
support. Minimization of the original bond cost and its weighted
chord formula yield

```text
bondCost(Y,best Y) <= (3 delta)^2/2 = (63 gamma)^2/2.
```

In particular, one can fix a viable kernel with `0<c<=1/4` and

```text
gamma <= min(1/168, sqrt(2c)/126).
```

It then satisfies `bondCost(Y,best Y)<=c/4<c`, and the best radius is
at least `1-c/4`. Such compatibility can be arranged once: first
shrink a viable predictor cutoff to at most `1/4`, then shrink the
frame cutoff as displayed. Shrinking these cutoffs preserves the
upstream uniqueness implications and leaves axial eligibility
unchanged. This is a choice of a fixed compatible kernel, not a
change of cutoff during iteration or a claim about every viable
kernel already chosen.

On the open region where all four plaquette-vertex frames use their
minimizing branch, all four predictors therefore use best with margin
at least `3c/4`. The relevant site and bond tags have no effect on
the predictions, and their probabilities are locally constant.
The preceding frame and predictor derivative arguments apply there
without a separate predictor-boundary term. For this compatible
kernel, a fallback predictor bond requires a fallback frame at one
of its endpoints. This overlap argument and its consequences have
not yet been formalized in Lean.

### Joint rarity needed to pay the boundary cost

There is a precise sufficient estimate for the exceptional region.
On the original joint law of input field and site tags, suppose for
every finite set `S` of bonds that

```text
E exp(tau beta sum_(e in S) D_e^2) <= exp(C |S|),
tau>0, beta>0.
```

Write `B_e=1{predictor fallback}`. Markov's inequality gives
`P(B_e=1 for all e in S)<=exp((C-tau beta d_c^2)|S|)`.
Expanding the finite product for the counting MGF, rather than
assuming independence, gives for a set of `M` bonds and `s>=0`

```text
E exp(s beta sum_e B_e)
 <= [1+(exp(s beta)-1) exp(C-tau beta d_c^2)]^M
 <= exp(M exp(C-(tau d_c^2-s) beta)).
```

Thus a uniform subset source bound with `tau d_c^2>s` would pay an
exponential penalty per fallback bond at an exponentially small cost
per bond. The key hypothesis is a bound for **every subset**. Bounds
on single-bond tails do not suffice: if all `M` indicators equal the
same Bernoulli variable of probability `exp(-a beta)`, then

```text
E exp(s beta sum_e B_e)
 = 1-exp(-a beta)+exp((s M-a) beta).
```

Each bond can be exponentially rare while this quantity grows rapidly.

For the compatible kernel above, one can instead target frame
fallback. Let `G_x` be the maximum chord in the definition of
`usesMin` at site `x`. Then frame fallback is exactly `G_x>=gamma`.
A subset estimate `E exp(tau beta sum_(x in S) G_x^2)<=exp(C |S|)`
gives the same counting bound with `d_c^2` replaced by `gamma^2`.
In four dimensions each site lies on at most 24 positive plaquettes
(for period at least two). Hence the number of faces with a fallback
vertex is at most 24 times the number of fallback sites in their
vertex set. The squared chord cap of four would pay an energy weight
`sigma beta` on these bad faces if `tau gamma^2>96 sigma`, with the
same exponentially small counting cost per site. This statement
bounds the bad-face contribution; it does not supply the good-region
nonlinear iteration.

Neither proposed subset source estimate has been proved for the
evolving Yang--Mills law. In particular, maxima over growing patch
routes cannot be replaced by fixed-size local quantities without a
new geometric and probabilistic estimate. The compatible good region
has not been proved sufficiently probable uniformly across scales.

The [branch diagnostic](../../scripts/probe_yang_mills_predictor_branch.py)
and [record](../../data/yang_mills_predictor_branch_diagnostic.json)
check 27 cutoff families, 300 finite couplings, 48 noncommuting
plaquette tag means, shifted roll-support geometry, and 300 overlap
identities and radius budgets. The overlap group data are not full
selected patch configurations. The conditional counting estimate is
checked in finite examples, including the correlated rare-event
counterexample; the evolving-law hypothesis remains explicit. All
results in these three subsections are analytic and diagnostic,
separate from the following Lean replay.

### Joint fallback-frame control for the Wilson input measure

For fixed patch geometry, the preceding subset-rarity requirement can
be obtained for the **actual SU2 Wilson input law** on compatible tori.
This strengthens the earlier one-patch tail and energy estimates. It
does not establish the estimate for a blocked law or verify the needed
thresholds along the selected history. The argument here is analytic;
it uses the pinned upstream chessboard theorem, but its geometric
specialization and the resulting bounds have not been replayed in Lean.

Fix odd `L>=3`, `J>=4`, `R=(J+3)L`, and frame cutoff `gamma>0`.
Let `G_x` be exactly the maximum of the axial-reference loop chords
in `Patch.usesMin` at coarse site `x`, and let
`B_x=1{G_x>=gamma}`. This event depends only on the input field, not
the chosen site tag. Put

```text
M=2J+7,       ell=L M,       q=M^4,
b=2304 R^3 (2R+1)^3.
```

Suppose the fine period is `N`, the coarse period is `N/L`, and
`N/ell` is an even positive integer. Thus each patch embeds in a
cell of `ell` sites per coordinate. The eventual coupling threshold
below is independent of `N` within this class of periods.

First there is a deterministic local estimate. Write `Q_x` for the
sum of squared plaquette chords inside the patch `[-R,R]^4` at `Lx`.
The coordinate-tree gauge on this box has

```text
Q_link <= C_tree Q_x,
C_tree = 3d E_box,      d=2R,      E_box=4d(d+1)^3.
```

For completeness, a positive link in direction `i` is brought into
tree order by commuting it across the later coordinate segments.
This uses at most `3d` distinct plaquettes, all inside the same box.
Squared chord subadditivity bounds each gauged link by `3d Q_x`;
summing over `E_box` links gives the estimate. Each loop in `G_x`
consists of the center-to-first-point route, a point-to-point route,
and the reverse center-to-second-point route. Its length is at most
`16R`, and it uses any unoriented edge at most three times. Hence

```text
G_x^2 <= 48R Q_link <= b Q_x.
```

This controls the original branch test itself. No property of a
selected minimizer, Gaussian approximation, or small-field assumption
enters this bound. The loop chords and the branch event are gauge
invariant, so the tree gauge does not change them.

Choose `0<s<1/2`. Use the constants from the one-link partition bounds,

```text
c_*=8 exp(-1/2)/(3 pi^3),       C_*=(pi/2)^(5/2),
kappa(s)=3[log C_*-(3/2)log(1-2s)]
           +4[(3/2)log 24-log c_*],
C0=L^4 kappa(s),               D0=3L^3/M,
tau=s/(q b),                  a=tau gamma^2.
```

Then for every subset `S` of the coarse sites and every `beta>=1`,

```text
E_Wilson(beta) exp(tau beta sum_(x in S) G_x^2)
 <= exp([C0+(6 L^4/N)log beta] |S|).
```

Here is the joint-measure step. Color coarse sites by their four
residues modulo `M`. For a fixed color, use cells with lower corners
`Lr-R+ell z`, where `r` is that residue vector. The patch about
`Lr+ell z` lies entirely in its cell. Apply Holder with all `q` colors,
so each color's test has source coefficient `q tau beta`.
For the roots of that color in `S`, apply the chessboard inequality
to their local exponentials and put the constant one in other cells.

The base-cell observable must be pulled back by the **actual** copy
map, including its reflection. Its center can depend on cell parity.
The proof does not identify it with an unreflected translate. Each
such pulled-back statistic is bounded by `b` times the entire
base-cell plaquette energy. When one test is disseminated to every
cell, its reflected plaquette sets are disjoint. The total squared
chord energy is at most twice the full Wilson action. Consequently
each chessboard root is bounded by

```text
[Z_N((1-2s)beta)/Z_N(beta)]^(1/(N/ell)^4)
 <= K(ell,s) beta^(6ell^4/N),
log K(ell,s)=ell^4 kappa(s).
```

This is exactly the earlier Wilson partition-ratio estimate. Each
root is then raised to `1/q` by Holder. Both `ell^4/q=L^4` and
`6ell^4/(Nq)=6L^4/N`, giving the displayed subset bound.
The finite maxima in `G_x` are continuous, gauge invariant, and local;
their exponentials are bounded on the compact configuration space.
They therefore satisfy the upstream `Interior` hypotheses. There is
no independence assumption between colors or between patches.

Markov's inequality now gives

```text
P_Wilson(B_x=1 for every x in S)
 <= exp([C0+(6L^4/N)log beta-a beta] |S|).
```

Since `N>=2ell`, the coefficient of `log beta` is at most `D0`.
An explicit threshold that absorbs the whole prefactor is

```text
H=max(e,8D0/a),
beta0=max(e,4C0/a,H log H).
```

Indeed `C0<=a beta/4` above this threshold. The function
`log beta/beta` decreases for `beta>=e`, and
`log(H log H)<=2log H`; these imply `D0 log beta<=a beta/4`.
Thus, uniformly in all the allowed periods,

```text
P_Wilson(B_x=1 for every x in S)
 <= exp(-(a/2) beta |S|),                  beta>=beta0.
```

This is the required type of joint rare-event estimate. Expanding
the counting exponential as a product over sites proves, for `t>=0`,

```text
E_Wilson exp(t beta sum_(x in S) B_x)
 <= [1+(exp(t beta)-1)exp(-(a/2)beta)]^|S|
 <= exp(|S| exp(-(a/2-t)beta)).
```

The second bound is useful for `t<a/2`. These inequalities are
moment bounds; they do not assert conditional independence or a
stochastic-domination coupling.

There is an immediate nonlinear bad-face estimate. For a set `A`
of coarse faces, let `V(A)` be its vertices, and call a face bad
when one of those vertices has `B_x=1`. For every original tag,

```text
Q_bad = sum_(p in A) 1{p bad} chord(H_pred,p)^2
      <= 96 sum_(x in V(A)) B_x.
```

Each chord squared is at most four, and each site meets at most 24
positive faces on these tori. Therefore, for `0<=sigma<a/192`,

```text
E_(Wilson and original tags) exp(sigma beta Q_bad)
 <= exp(|V(A)| exp(-(a/2-96sigma)beta))
 <= exp(4|A| exp(-(a/2-96sigma)beta)).
```

The tag law is unchanged and sums to one; the pointwise cap is
uniform in tags. With the previously chosen compatible frame and
predictor cutoffs, every predictor-fallback face is included in
this bad region. This pays the bad-region energy for a Wilson input.
It supplies no estimate for the nonlinear predictor on the retained
good region or for the next level's input measure.

The [geometry and budget diagnostic](../../scripts/probe_yang_mills_wilson_branch_count.py)
and [record](../../data/yang_mills_wilson_branch_count_diagnostic.json)
check every tree-link filling in three small four-dimensional boxes,
2,000 original frame-route loops, all one-dimensional residue/parity
placements in four geometries, and the explicit coefficient thresholds.
They do not numerically integrate the Wilson law or replace the
chessboard proof. The constants are deliberately conservative and
yield extremely large coupling thresholds and very small admissible
energy coefficients. No claim is made that the submitted history
meets these budgets as its geometry grows. Propagation under its
actual blocked laws, retained-region nonlinear control, separation
decay, and the mass gap remain open.

### A finite remainder bound retaining the linear curvature average

[PredictionLoopRemainder](PredictionLoopRemainder.lean) supplies an
all-branch interface that retains the signed shared-sample loop mean.
Write `H` for the actual predicted plaquette quaternion, `M` for the
original weighted mean of its shared-sample connector loops, and
`D_e=1-|mean(Y_e)|^2` for each of the four connector dispersions. Then

```text
|H-M| <= K_c sum_e D_e,      K_c=max(5/2,2/c), c=predictor_cut>0.
```

On the four best branches this is the earlier six-covariance expansion
with constant `5/2`. If any predictor uses fallback, its dispersion is
at least `c`, while `|H-M|<=2`; this proves the other case for every
original bond and site tag. No probability of a cutoff event enters
this deterministic statement. The module additionally proves the
sharper fallback threshold `D_e>=c(2-c)` for `c<=1` and the
quadratic conjugation estimate

```text
|a h a^-1-h| <= 2 |a-1| |h-1|,             |a|=1.
```

The latter follows by writing the difference as
`[(a-1)(h-1)-(h-1)(a-1)]a^-1`. A formal transfer theorem combines any
supplied bound `|M-1-F|<=E` with the all-branch estimate to give
`|H-1-F|<=K_c sum D_e+E`. It does not assume or prove a bound on the
input law.

Here is an explicit analytic application to the actual predictor.
Fix one coarse face and use fine cover coordinates based at its root.
Put `R=(J+3)L`, and let `B=[-R,R+L]^4` contain all four endpoint
patches, their coordinate routes, and the intervening segments. Let

```text
Q_link = sum_(positive edges internal to B) chord(U_e)^2,
A_R = 10 sqrt(8R),
B_R = 2 A_R+sqrt(L).
```

The cover sum retains multiplicities if the box wraps on the physical
torus. A coordinate route has length at most `8R` and repeats no
cover edge, so its chord is at most `sqrt(8R Q_link)`. Apply the
already proved `frame_reference_bound` with the constant identity
reference. On either original frame branch, every frame value has
chord at most `A_R sqrt(Q_link)`. A straight length-`L` segment has
chord at most `sqrt(L Q_link)`, so each connector has chord at most
`B_R sqrt(Q_link)`. Weighted quaternion variance consequently gives

```text
D_e <= B_R^2 Q_link.
```

For unit quaternions `q_1,...,q_n`, telescoping the ordered product
and retaining the real part of each increment gives

```text
|product_j q_j-1-(0,sum_j Im(q_j))|
 <= (n/2) sum_j |q_j-1|^2.
```

Indeed, the error from replacing the product by `1+sum(q_j-1)` is
at most `sum_(i<j)|q_i-1||q_j-1|`; the omitted real parts contribute
`(1/2)sum |q_j-1|^2`. This argument works for large increments too.

Put `a_e=Im(U_e)` in this one common gauge. A length-`4L` rectangle
has full quaternion error at most `2L Q_link` from its oriented
linear circulation of `a`. For a single unit plaquette,
`|Im(U_p)-(d a)_p|<=2 sum_(e on p)|U_e-1|^2`. Summing over the
rectangle's `L^2` tiles counts each edge at most twice, so the
difference between its linear circulation and the sum of its actual
imaginary plaquette quaternions is at most `4 Q_link`.

Let `F_p=Im(U_p)` in this common gauge and use the original linear
roll operator

```text
(T F)_ij(X)=sum_y w_J(y) sum_(0<=a,b<L) F_ij(LX+y+a e_i+b e_j).
```

The shared-sample loop cancels all internal frames and conjugates its
raw rectangle only by the root frame. Its conjugation error is at
most `4 A_R sqrt(L) Q_link`. Averaging preserves these bounds.
Combining with the all-branch interface proves analytically

```text
H_pred-1 = (0,T F)+R_pred,
|R_pred| <= C_(L,J,c) Q_link,
C_(L,J,c) = 4 K_c B_R^2+4 A_R sqrt(L)+2L+4.
```

This is a global finite-geometry estimate for every original tag and
branch. It requires neither a derivative of a selected frame nor an
event on which all predictors use best. Its constant grows with
geometry and with the inverse predictor cutoff. The full path-counting
and Taylor application in this paragraph is **not** a Lean theorem;
the formal interface and conjugation estimate are narrower results.

### Converting link energy to curvature retains a geometric cost

The dependence of `Q_link` on a gauge cannot be ignored. If `B` embeds
in the fine torus, choose the coordinate-tree gauge rooted at its lower
corner. For `d_B=2R+L`, a gauged positive link can be filled by at most
`3d_B` elementary plaquettes: commute that link across the later
coordinate segments of the tree route. Chord subadditivity and
Cauchy--Schwarz give a finite bound

```text
Q_link(gauged U) <= C_tree Q_curv,
Q_curv=sum_(plaquettes internal to B) chord(U_p)^2,
C_tree=3d_B E_B,       E_B=4d_B(d_B+1)^3.
```

Here `E_B` counts internal positive edges. Multiplying the gauge by
one constant can set its value at the coarse-face root to identity.
For a viable original kernel, gauge covariance then preserves the
predicted holonomy at that root without changing any original tag.
The expansion has remainder at most
`C_geom Q_curv`, where `C_geom=C_(L,J,c) C_tree`.

The leading field is now the imaginary plaquette array **transported
by this input-dependent tree gauge**. It cannot be replaced by the
ungauged array in a source-law estimate. Different output faces can
also use different local tree gauges. These issues matter for joint
moments and for the Fourier operator balance; the deterministic
identity has not settled them.

The finite remainder does give polynomial-moment estimates under a
clearly stated source hypothesis. If
`E exp(tau beta Q_curv)<=M_0`, then for each positive integer `k`,

```text
E |R_pred|^k <= C_geom^k k! M_0/(tau beta)^k.
```

An exponential-square estimate needs more. Since `|Im(U_p)|<=1` and
the row mass of `T` is `L^2`, we also have
`|R_pred|<=M_cap=2+L^2`. Hence, for `eta>0`,

```text
exp(t beta |R_pred|^2)-1
 <= [2t C_geom^2/(beta eta^2)]
        exp((t M_cap C_geom+eta) beta Q_curv).
```

The admissible source coefficient must exceed
`t M_cap C_geom`. Increasing an advance beta threshold can pay a
large fixed prefactor, but cannot repair a loss of this exponent
range. This is the same distinction identified in the earlier capped
moment analysis, now attached to an explicit remainder of the actual
predictor.

In particular, even one Gaussian coordinate demonstrates the problem.
For `Z` standard normal, set
`R_beta=M_cap min(1,(C_geom/M_cap) Z^2/beta)`. It obeys the same cap
and quadratic bound, and all fixed polynomial moments become small.
Nevertheless the exact Gaussian tail calculation gives

```text
lim_(beta -> infinity) (1/beta) log E exp(t beta R_beta^2)
 = max(0,t M_cap^2-M_cap/(2 C_geom)).
```

Thus polynomial remainder control and arbitrarily large beta do not
imply the desired exponential moment at a fixed coefficient. This is
a countermodel to that inference, not a counterexample for the actual
predictor or the mass gap.

The [remainder diagnostic](../../scripts/probe_yang_mills_prediction_remainder.py)
and [record](../../data/yang_mills_prediction_remainder_diagnostic.json)
check 720 ordered-product bounds, 720 conjugation bounds, and six
patch-predictor cases. The patch has the original `L=3,J=4,R=21`
geometry, compatible fine/coarse periods 93/31, and its original roll
law. Fields with two active coordinates reduce the score on lifted
frames exactly from `43^4` points and 24 path orders to `43^2` points
and two equally weighted path orders. Direct small-array sums check
this reduction independently of the fast row formula. The computed
frames satisfy the lifted score's stationarity equation, but have no
interval or Lean certificate of equality to the selected global
minimizer. On the best branch, halving the input amplitude divides
the full quaternion remainder by approximately four. Tests with a
much smaller fixed predictor cutoff retain actual sampled fallback
tags and show substantially larger remainders.

### Joint all-branch nonlinear remainder control under Wilson

The joint chessboard argument also supplies an unconditional source
estimate for the full finite-geometry remainder, under the **original
Wilson input law**. It is unnecessary to discard a bad-branch event
for this estimate. All original frame and bond tags are retained.
The result remains analytic, relying on the finite-remainder and
chessboard applications above; it is not a new Lean endpoint.

Fix `L,J` and a viable kernel, and abbreviate the preceding constants
by `C=C_geom` and `M_cap=2+L^2`. For each coarse face `p`, use its
deterministic coordinate-tree gauge on the box `B_p=[-R,R+L]^4`
translated to that face's root and adjusted to equal one at the root.
Let `Q_p` be the sum of squared fine plaquette chords internal to
that box. The actual remainder obeys, for every tag,

```text
H_pred,p-1 = (0,Flead_p)+R_p,
|R_p| <= min(M_cap,C Q_p).
```

Here `Flead_p` is the original roll/tile average of the imaginary
fine plaquettes in **that face's tree gauge**. This notation does
not identify all these fields with a single common-gauge array.

Set

```text
M=2J+9,        ell=L M,        q=6M^4,
0<s<1/2,       lambda=s/q,
C0=L^4 kappa(s)/6,            delta_N=L^4/N,
K_R=8 C^2 exp(C0)/lambda^2,
```

where `kappa(s)` is the partition-bound constant defined in the
preceding joint-fallback calculation. Assume `N/ell` is an even
positive integer and `beta>=1`. Color faces by their six orientations
and the four residues of their coarse root modulo `M`. Every color
has at most one face per cell of the shifted tiling. Its entire box
fits inside that cell, because `2R+L<ell`.
The same reflected-cell proof, now with `Q_p` itself as the local
energy, gives for every face subset `S`

```text
E_Wilson exp(lambda beta sum_(p in S) Q_p)
 <= exp([C0+delta_N log beta] |S|).
```

The factor six is included in Holder's exponent `q`. Thus the
partition-root costs are divided by `6M^4`, yielding exactly
`ell^4 kappa(s)/q=C0` and `6ell^4/(Nq)=delta_N`.
As before, the base tests are pulled back by the actual reflected
copy maps; overlapping original boxes are not assumed independent.

For every finite face set `A` and

```text
0<=sigma<=lambda beta/(2 M_cap C),
```

the joint nonlinear remainder satisfies

```text
E_(Wilson and original tags) exp(sigma sum_(p in A) |R_p|^2)
 <= [1+K_R sigma beta^(delta_N-2)]^|A|
 <= exp(K_R sigma |A| beta^(delta_N-2)).
```

To see this, choose `eta=lambda/2` and use the capped pointwise bound
for each factor:

```text
exp(sigma |R_p|^2)-1
 <= [2 sigma C^2/(beta^2 eta^2)]
       exp((sigma M_cap C/beta+eta) beta Q_p).
```

The coefficient in the last exponential is at most `lambda`.
Multiply this inequality over an arbitrary subset of faces, apply
the joint source estimate to that subset, and expand
`product_(p in A) [1+(exp(sigma |R_p|^2)-1)]`.
The tag-dependent factors have already been bounded pointwise by
functions of `U`; the original tag likelihood then sums to one.
No noise, frame, face, or tag independence is used in this reduction.

The distinction between fixed and coupling-scaled exponents matters:

```text
fixed sigma:    log E exp(sigma sum |R_p|^2)
                   <= K_R sigma |A| beta^(delta_N-2),
sigma=t beta:  log E exp(t beta sum |R_p|^2)
                   <= K_R t |A| beta^(delta_N-1),
                   0<=t<=lambda/(2 M_cap C).
```

For `N>=2L^4`, the powers are at most `-3/2` and `-1/2`,
respectively. If also `N>=L^4 log beta`, the respective costs are
at most `e K_R sigma |A|/beta^2` and `e K_R t |A|/beta`.
Thus the per-face error at a fixed exponential coefficient has a
summable rate along a linearly increasing coupling, at fixed
geometry. This does not establish summability when the geometry,
constants, or pulled-back support sizes grow, or establish the
source hypothesis for each evolved input measure.

The [joint-remainder diagnostic](../../scripts/probe_yang_mills_wilson_joint_remainder.py)
and [record](../../data/yang_mills_wilson_joint_remainder_diagnostic.json)
check the face-cell placement and coefficient budgets in four
geometries. They also test the product reduction on dependent finite
probability laws by evaluating every nonempty subset source moment.
Those artificial laws test the reduction, not the Wilson integral.
The actual-law conclusion is the analytic consequence above.

### Mixed moments remain a separate obstruction

A summable remainder moment alone is insufficient to propagate the
linear covariance estimate. If the centered leading field is `F`
and the centered error is `R`, then

```text
E |F+R|^2 = E |F|^2 + 2 E <F,R> + E |R|^2.
```

Bounds `E|F|^2=O(beta^-1)` and `E|R|^2=O(beta^-2)` control the
mixed term only by `O(beta^(-3/2))`. A constant decrement in the
coupling supplies only an `O(beta^-2)` change in the reference
covariance. The gap between these two powers cannot be discarded.

There is a bounded, color-rotation-invariant countermodel to that
inference, even with a genuinely quadratic error. Choose a Haar
rotation `O` in `SO(3)` and put

```text
A=O e_3,       B=O e_1,       C=O e_2,
F_beta=A/sqrt(beta),
R_beta=(B cross C)/beta=A/beta.
```

All three input vectors have zero mean, individual covariance
`I/3`, and pairwise cross-covariance zero. Their joint law is invariant
under simultaneous color rotations, as in the SU2 adjoint action.
Nevertheless their orientation gives the nonzero third tensor
`E[A_a B_b C_c]=epsilon_abc/6`, and hence

```text
E |F_beta|^2 = beta^-1,
E |R_beta|^2 = beta^-2,
E <F_beta,R_beta> = beta^(-3/2),
E |F_beta+R_beta|^2 = beta^-1+2 beta^(-3/2)+beta^-2.
```

The inputs `B/sqrt(beta),C/sqrt(beta)` make `R_beta` a quadratic
polynomial. The residual has mean zero, is bounded for `beta>=1`,
and even obeys the exact joint exponential identity
`E exp(sigma sum_(p in S)|R_beta,p|^2)=exp(sigma |S|/beta^2)`
for any number of copies. Its three-input energy is deterministically
`3/beta`, so it also has joint exponential source bounds at every
coefficient. None of those bounds forces the mixed moment down to
order `beta^-2`.

For `beta=n^2`, fitting this output below `1/(beta-d)` requires

```text
d >= n^2(2n+1)/(n+1)^2 ~ 2 sqrt(beta).
```

Thus no fixed positive coupling decrement pays the extra term.
The diagnostic checks the moments exactly on the 24 proper signed
permutation rotations and checks these variance comparisons with
rational arithmetic. That discrete ensemble is not itself invariant
under all of `SO(3)`; the analytic Haar construction is. The identities
also follow directly from `B cross C=A` and rotational invariance.
This is a countermodel to a proposed use of moment bounds, not a
Yang--Mills configuration law or a counterexample to the mass gap.

The corresponding Young-inequality loss is consistent with the same
problem. Preserving a linear covariance budget whose relative slack
is `O(1/beta)` forces the Young parameter to that order. A fixed
coefficient on `|F+R|^2` then puts a coefficient of order `beta` on
`|R|^2`. Even the large-volume remainder estimate above gives only
an `O(1/beta)` per-face logarithmic cost at that coefficient, not
the summable `O(1/beta^2)` cost at a fixed coefficient.

One possible way to close this loss is signed joint control, such as
an `O(beta^-2)` bound on the leading-field/remainder covariance,
together with its source-tilted analogue for exponential estimates.
Gaussian third-moment cancellation provides this at quadratic order
in the Gaussian comparison, but pairwise covariance information and
color symmetry alone do not transfer it to the true law. Common-gauge
control, propagation under blocking, growing-support costs, and
physical-time decay are still unresolved.

### An exact nonzero mixed term for the actual predictor

The preceding abstract countermodel is not the only reason to retain
mixed moments. The original predictor itself has a nonzero cubic
mixed coefficient on a transverse periodic field, including after
the relevant lattice symmetries are averaged. This rules out a
universal algebraic cancellation. It does **not** determine the
coefficient's expectation under the Wilson measure.

Take `L=3`, `J=4`, `R=21`, and `theta=pi/6`. Only fine directions
0 and 1 are active. For colors `a=1,2,3`, respectively, use

```text
k_1=(theta,0),   k_2=(0,theta),   k_3=(-theta,-theta),
d_i(k)=exp(i k_i)-1,
v(k)=(-conj(d_1(k)),conj(d_0(k))),
A_i(x)=sum_(a=1)^3 e_a Re(v_i(k_a) exp(i k_a.x)).
```

The other two link directions vanish, and the field is independent
of the other two coordinates. Every color is transverse for the
actual lattice divergence: `sum_i conj(d_i(k)) v_i(k)=0`.
There is no constant input mode. The fundamental fine period is 12;
the coarse coefficient pattern has period four. The same pattern
can be repeated on fine period `N=3060`, with coarse period 1020.
Then the face box embeds, `100(R+1)<=N`, and both cell divisibilities
used in the preceding Wilson estimates hold. This checks those
geometric conditions, not every condition of a selected history.

Put `U_e(t)=exp(t A_e)`. At fixed geometry, the earlier smooth-branch
argument gives

```text
H_pred,p(t)=1+t(0,F1_p)+t^2 H2_p+O(t^3).
```

For the face-specific tree-gauge remainder, write its imaginary
second coefficient as `R2_tree,p`. Recentring the coarse frame changes
the second imaginary output by `2 psi_p cross F1_p`; its inner product
with `F1_p` is zero. Thus this cubic energy calculation is the same
for the original predictor and its recentered representative.

The fine tree gauge must also be included. Its first generator is
the tree-route sum from the lower corner to the fine point, minus
the tree-route sum to the coarse-face root. If this generator is
`chi(z)`, then the transported fine imaginary curvature has second
coefficient

```text
B_fine(z)+2 chi(z) cross (dA)(z).
```

Consequently `R2_tree` differs from the common-gauge remainder by
`-2 T(chi cross dA)`. The checks retain this term explicitly. For a
single plane wave `v exp(i k.z)`, the tree generator before subtracting
its value at zero is

```text
v_0 exp(-iR(k_0+k_1)) S_(z_0+R)(k_0)
  +v_1 exp(i k_0 z_0-iR k_1) S_(z_1+R)(k_1).
```

All inputs to the coefficient are finite sums in `Q(sqrt(3),i)`:
`exp(i theta)=(sqrt(3)+i)/2`, the one-coordinate roll weights are
`(1,4,10,16,19,16,10,4,1)/81`, and each patch coordinate has 43 points.
The original 24 route orders reduce exactly to the two active-coordinate
orders, each with multiplicity 12. The inactive roll coordinates integrate
to one.

Average over the coarse roots and the eight signed coordinate changes
of the active plane, including coordinate interchange. The exact results
are

```text
average sum_(faces p at the root) <F1_p,Im H2_p>
 = -(10106013824+5799369600 sqrt(3))/79593387129
 = -0.253171995186...,

average sum_(faces p at the root) <F1_p,R2_tree,p>
 = -(151197723388+79185702558 sqrt(3))/79593387129
 = -3.622805786417....
```

Both signs follow directly from the displayed positive numerators and
denominator. The cubic coefficient of the output squared chord is twice
the first line. Replacing the entire field by `-A` reverses both cubic
coefficients, so the mixed term can have the positive sign relevant to
an upper-bound problem.

The [Fourier and position diagnostic](../../scripts/probe_yang_mills_predictor_cubic.py)
and [record](../../data/yang_mills_predictor_cubic_diagnostic.json)
compute the coefficient in two ways. The position calculation forms
the original frame first response, normalized connector quaternion jets,
fine tile coefficients, and the explicit tree correction at all 16 active
coarse roots. The Fourier calculation contracts the original full frame
kernel with the raw segment kernel and the same tree correction. Their
base-field mixed coefficients agree within `2e-14`. The unsymmetrized
tree-gauge value is approximately `-8.207388169339`; it must not be
confused with the signed-coordinate average above.

The separate [exact certificate](../../scripts/certify_yang_mills_predictor_cubic.py)
and [record](../../data/yang_mills_predictor_cubic_certificate.json)
evaluate all eight cases using rational coefficients in
`Q(sqrt(3),i)`. Integer-square bounds on `sqrt(3)` additionally enclose
the results. The arithmetic certifies the finite coefficient sums;
the analytical selected-frame Taylor application retains its earlier
scope and has not become a Lean theorem.

This also gives a test probability law on the **actual finite lattice
configuration space**. Start with `exp(-A/sqrt(beta))`, average its fine
translations and signed coordinate permutations, and then apply an
independent Haar gauge transformation at every fine site. Only one
coordinate plane is active in each transformed pattern. The 384 signed
four-dimensional permutations reduce to the six plane placements and
the eight active-plane cases, with equal multiplicities. Fine-translation
and coarse-root averages agree at cubic order: every component of a
sum of three signed mode indices lies between `-3` and `3`, so no
extra alias survives the coarse period-four average.

The tree-transported fine curvature and the predicted holonomy transform
by the same conjugation at the coarse root. Their mixed inner product is
therefore gauge invariant, and the Haar gauge average gives zero means
for their imaginary parts. The resulting law is gauge invariant,
translation invariant, and invariant under signed coordinate permutations.
For sufficiently large `beta`, it lies entirely on the original smooth
minimizing/best branches. Its local curvature energies are bounded by
`C/beta`, and its actual remainders by `C/beta`, uniformly over this finite
symmetry orbit. Hence it has joint exponential source and remainder
bounds of the same orders discussed above. Nevertheless,

```text
sum_(faces p at the root) E <Flead_p,R_pred,p,imag>
 = [(151197723388+79185702558 sqrt(3))/79593387129]
       beta^(-3/2) + O(beta^-2).
```

This test law is **not** Wilson, is not claimed to arise in the selected
history, and need not have a density against the lattice Haar prior.
The conclusion is limited: the actual predictor formula, moment bounds,
and these symmetries do not by themselves force an `O(beta^-2)` mixed
term. A Wilson-weighted estimate requires additional information.

### Wilson-weighted odd pairing about a stationary configuration

The nonzero cubic witness does not rule out a Wilson-weighted cancellation.
There is an exact identity that uses the action's change under reflection,
without assuming that the Wilson probability is reflection invariant. It
also identifies a centered-moment hypothesis that still needs gauge control.

**An identity for the original conditional probability.** Fix the links
outside a finite set B of active links. Its Wilson conditional probability
is the product Haar prior on B, with density proportional to
`exp(-beta S_B)`, where S_B is the sum of the original touched plaquette
prices. Let T be an involution preserving this prior, and put
`Delta S=S_B(TU)-S_B(U)`. If `G(TU)=-G(U)` and `W(TU)=W(U)>=0`, then

```text
E_mu [G W] = E_mu [G W tanh(beta Delta S/2)],
|E_mu [G W]| <= (beta/2) E_mu [|G| W |Delta S|].
```

Both expectations on the right use the same normalized conditional Wilson
law. To prove the identity, pair U and TU in the Haar integral. Their
density difference divided by their density sum is exactly the displayed
hyperbolic tangent. The product of G with this tangent is even, so its
expectation under the symmetrized probability equals its expectation under
mu. The inequality follows from `|tanh x|<=|x|`. No supremum bound on a
density ratio and no Gaussian substitution is used.

**Stationarity removes the linear action difference even with an exterior.**
For the fixed exterior, choose a stationary configuration U* of S_B; a
global minimum exists by compactness. Write each active link as
`U_e=exp(A_e) U*_e`, with imaginary-quaternion principal logarithm A_e.
The cut locus has Haar measure zero. The linkwise reflection

```text
T(U)_e=U*_e U_e^(-1) U*_e
```

is an involution preserving product Haar and sends A to -A. It retains the
fixed exterior. Set `E=sum_(e in B) |A_e|^2`. The exact action satisfies

```text
|Delta S| <=32 sum_(e in B) |A_e|^3 <=32 E^(3/2).
```

Here the constant is independent of B and of the exterior configuration.
Indeed, along `U_e(t)=exp(t A_e)U*_e`, the absolute third derivative of a
plaquette price is at most `(sum_(occurrences e in p) |A_e|)^3`. Each
plaquette has four edge occurrences, so this is at most
`16 sum_(occurrences e in p) |A_e|^3`. Each positive link has six plaquette
occurrences in four dimensions. Thus `|S_B'''(t)|<=96 sum_e |A_e|^3`.
Taylor's formula at both +1 and -1 cancels the constant and quadratic
terms; stationarity cancels the linear term, leaving the factor `96/3=32`.
This proof retains boundary plaquettes and arbitrary noncommuting U*.

Consequently, if a cubic odd observable satisfies `|G|<=K E^(3/2)` and the
actual conditional law supplies

```text
E_mu exp(t beta E)<=M,       0<=s<t,       beta>0,
```

then its even-source-weighted expectation obeys

```text
|E_mu [G exp(s beta E)]|
 <= [432 K M/(e^3 (t-s)^3)] beta^(-2).
```

Use the pairing inequality and
`x^3 exp(-(t-s)beta x)<=[3/(e(t-s)beta)]^3`. The same bound holds for
the normalized source-tilted expectation, since its normalizer is at least
one. This supplies an exact Wilson-specific way to gain the extra half
power missing from the generic moment argument. Its centered moment M is
an explicit hypothesis, not a consequence of stationarity or of the
earlier plaquette-energy estimates.

**A specified Wilson conditional law where the moment is available.**
On a four-dimensional torus of side at least four, leave three consecutive
oriented links of one elementary plaquette free and fix every other link
to the identity. Write their oriented quaternions as q1,q2,q3. Besides
their common plaquette, each belongs to five one-active-link plaquettes.
The original conditional action is therefore exactly

```text
S(q)=5 sum_(i=1)^3 (1-Re q_i)+1-Re(q1 q2 q3).
```

The three-link prior is product SU2 Haar. Put `v_i=Im q_i`,
`G=det(v1,v2,v3)`, and `E=sum_i |v_i|^2`. Simultaneous quaternion inversion
gives `S(q)-S(q^(-1))=2G`, so for every nonnegative even W,

```text
E_mu [G W]=-E_mu [G W tanh(beta G)],
|E_mu [G W]|<=beta E_mu [G^2 W].
```

This is a nonzero signed cubic, not an observable that vanishes by an
exact symmetry of the probability. The identity proves its expectation
is negative when W is strictly positive.

Writing `P=sum_i (1-Re q_i)`, the chord triangle inequality gives
`5P<=S<=8P` and `E<=2P`. Hence, for `0<=t<5/2`,

```text
E_mu exp(t beta E)
 <=[z((5-2t)beta)/z(8beta)]^3
 <=[8/(5-2t)]^(9/2),
```

using the existing exact SU2 partition-ratio bound. Thus the required
moment is proved for this conditional law, uniformly for every beta>0.
For the logarithmic energy of the general reduction, the principal-angle
bound `theta^2<=(pi^2/2)(1-cos theta)` likewise gives
`E_mu exp(t beta sum_i |log q_i|^2)<=[8/(5-pi^2 t/2)]^(9/2)` for
`0<=t<10/pi^2`. The imaginary-part energy E gives the sharper benchmark
below.
Hadamard's inequality gives `G^2<=(E/3)^3`; taking t=1 yields

```text
|E_mu [G exp(s beta E)]|
 <=[(8/3)^(9/2)/(e^3(1-s)^3)] beta^(-2),       0<=s<1.
```

The rate is sharp. With `x_i=sqrt(beta) Im q_i`, the unique minimum at
the identity has quadratic action
`(5 sum_i |x_i|^2+|x1+x2+x3|^2)/2`. For each color its kinetic matrix is
`K=5 I_3+1 1^T`, with determinant 200. The action bounds above give
concentration at this minimum and uniform integrability for the rescaled
moments. The pairing identity and the finite-dimensional Gaussian limit
therefore imply

```text
lim_(beta->infinity) beta^2 E_mu G
 =-E_Gaussian det(x1,x2,x3)^2=-6/det K=-3/100.
```

The source moment controls the sixth and higher moments needed for this
limit. This proves cubic suppression in a genuine, explicitly specified
Wilson conditional probability. It does not average over its exterior
under the full Wilson measure, or identify G with the full predictor's
mixed observable.

**Why the general centered-moment hypothesis cannot be assumed.**
Take B to contain all eight links incident to an interior vertex and
condition on the remaining links. A gauge transformation at this vertex
preserves both S_B and the exterior. Each incident link consequently has
an exactly Haar marginal for every beta. Relative to any fixed reference
link U*_e, its principal angle is at least pi/2 with probability one half.
Thus the centered logarithmic energy in the general reduction satisfies

```text
E_mu exp(t beta E)>=(1/2) exp(t beta pi^2/4),       t>0.
```

There is no beta-uniform centered-link moment before removing this gauge
direction. Plaquette energies can be small while this link displacement
remains large. A useful application must work in suitable gauge-fixed
conditional coordinates and retain the background modes. Choosing a
configuration-dependent center does not automatically preserve the Haar
reflection identity. The centered moments, the original predictor's
expansion about that background, the source weights, and uniformity along
the selected history all remain to be proved.

**The gauge quotient closes the centered moment for a near-flat star.**
For this particular eight-link block the gauge direction can be removed
exactly, and the remaining bound allows nonidentity exterior transports.
Label the eight outgoing oriented spokes by `a=(axis,sign)`. The 24 touched
plaquettes pair spokes on different axes. Each exterior two-link path
between their endpoints has a fixed transport B_ab, and the conditional
action is

```text
S_B(q)=sum_(a<b, axes different) [1-Re(q_a B_ab q_b^(-1))].
```

Write `q_a=q_0 r_a` with `r_0=1`. Product Haar factors exactly as Haar on
q0 times product Haar on the seven r variables. The action is independent
of q0. This is an exact coordinate decomposition of the conditional law;
no probability is conditioned on a Haar-null gauge slice.

Assume, in the chosen exterior frames,

```text
|B_ab-1|<=epsilon<=2^(-14)  for every one of the 24 paths.
```

The seven-variable action has a unique minimum z, and for every r its
excess has an exact quadratic representation

```text
S_B(r)-S_B(z)=(r-z)^T H_B(r-z),
(1/4) I <=H_B<=7 I.
```

Here all seven unit quaternions are regarded as real four-vectors. To
verify the global statement, first set every B_ab to one. The graph is
the complete four-partite graph with two vertices in each part. Root one
vertex. If `P=sum_(a!=0) (1-Re r_a)`, its action satisfies
`S_0>=3P/4`. In fact the root is joined directly to six vertices; the
remaining vertex can reach it through each of those six. Applying the
two-segment chord bound and averaging the six paths proves this inequality.
The same Euclidean path calculation gives
`(3/8)I<=H_0<=6I` for half the rooted graph Laplacian.

Each of the 24 action terms changes by at most epsilon. At a minimizing
z, comparison with the all-identity configuration therefore gives
`S_0(z)<=48epsilon`, hence
`sum_(a!=0)|z_a-1|^2<=128epsilon`. Put `d=sqrt(128epsilon)`.
The off-diagonal quaternion transport matrices perturb H0 by operator
norm at most `3epsilon`. Stationarity supplies the diagonal multiplier
`lambda_a=(1/2)z_a dot h_a`, where h_a is the sum of six transported
unit neighbors, including the root when adjacent. Thus

```text
|lambda_a-3| <=(3/2)(2d+epsilon)^2
             <=1536epsilon+3epsilon^2,
||H_B-H_0|| <=1542epsilon <1/8.
```

The quadratic identity follows by subtracting the action at z and using
`z_a dot(r_a-z_a)=-|r_a-z_a|^2/2` in its stationary linear term. These
bounds prove the stated inequalities and uniqueness globally on the
product of spheres; they do not merely assert a positive local Hessian.

For `E_*=sum_(a!=0)|log(r_a z_a^(-1))|^2`, the principal-angle inequality
and the product Haar partition comparison now give, for every beta>0,

```text
E_(conditional quotient) exp(t beta E_*)
 <=[7/(1/4-pi^2 t/4)]^(21/2),       0<=t<1/pi^2.
```

In particular `t=1/(2pi^2)` gives the uniform ceiling `56^(21/2)`.
The numerator is bounded by seven one-link integrals at the lower
quadratic coefficient, and the denominator from below by seven at the
upper coefficient. The exact SU2 partition-ratio bound applies to each.
The minimum z is fixed by the exterior, so reflection about it still
preserves the quotient's product Haar prior.

Each term of the quotient action has only two varying factors. The same
third-derivative proof therefore improves `|Delta S|` to `8 E_*^(3/2)`.
For an odd cubic `|G|<=K E_*^(3/2)`, the actual conditional law consequently
satisfies

```text
|E [G exp(s beta E_*)]|
 <=[108 K 56^(21/2)/(e^3 (t-s)^3)] beta^(-2),
t=1/(2pi^2),       0<=s<t.
```

This closes the centered-moment hypothesis for the specified gauge-fixed
star with the stated near-flat exterior, including noncommuting boundary
transports. Its constants are conservative. It does not provide the
probability or source-weighted cost of an admissible exterior under the
full measure. Nor does it control the retained modes or the much larger
patch on which the original predictor depends. Extending the exact gauge
quotient and the global coercivity estimate to that patch is a substantive
remaining requirement, as is propagating the estimate through the history.

The [odd-pairing diagnostic](../../scripts/probe_yang_mills_wilson_odd_pairing.py)
and [record](../../data/yang_mills_wilson_odd_pairing_diagnostic.json) check
the full-lattice three-link action, its exact odd part, the third-derivative
remainder bound with the linear term retained at nonstationary references,
the pairing identity on paired finite tables, and interior-star gauge
invariance. It also checks the seven-variable star minimum, its global
quadratic identity and spectrum, and the graph reduction against the full
lattice action with nonflat exterior links. A separate deterministic
quadrature integrates out q3 exactly
and then integrates the two remaining angles and their relative direction.
At beta=4096 it gives `beta^2 E G=-0.0299959717374`, approaching -3/100.
Two quadrature orders are compared; angular truncation has a separate
analytic bound. These checks do not certify the quadrature rounding error,
prove an averaged predictor estimate, or add Lean endpoints. The mass-gap
and scale-iteration requirements remain open.

### Exterior-controlled joint star moments under the bare Wilson law

The preceding star theorem can now be averaged over the original Wilson
exterior. An exterior-only change of coordinates supplies its near-flat
condition from a gauge-invariant plaquette energy. The exceptional
exteriors have enough exponential suppression to retain a positive source.
The same argument controls joint moments; independence of the original
star marginals is not assumed.

Here is the resulting bound. For each vertex x, define the centered,
gauge-invariant star displacement E_x below. On the original SU2 Wilson
torus, suppose

```text
4 divides N,       N>=1152,       beta>=2^52.
delta=1/(12*2^28),       tau=delta/(896pi^2).
C_0=21pi^2 log 56,       E_max=7pi^2.
```

For every finite vertex set A,

```text
log E_Wilson exp(s beta sum_(x in A) E_x)
 <=s |A| [C_0+E_max beta^(-3)],       0<=s<=tau/625.
```

The source, onset and per-vertex constant are independent of A and the
torus volume. These deliberately conservative constants describe a local
displacement estimate, not a physical energy threshold. The variable E_x
is measured from an exterior-dependent conditional minimum. It is not the
full curvature, the predictor's excess, or its earlier posterior center C.
Differentiating the bound at s=0 also gives
`beta E_Wilson sum_(x in A) E_x<=|A|[C_0+E_max beta^(-3)]`.

**A fixed exterior tree and its noncommuting loop fillings.** Label the
eight neighbors of the star center by `0=+e0`, `1=-e0`, `2=+e1`, `3=-e1`,
`4=+e2`, `5=-e2`, `6=+e3`, and `7=-e3`. The original B_ab is the two-link
transport from neighbor a through a+b to neighbor b; it uses no active
star link. Choose the neighbor-graph tree with edges `0--a` for a=2,...,7
and `2--1`. Its transports from neighbor 0 are

```text
T_0=1,       T_a=B_0a (a=2,...,7),       T_1=B_02 B_21.
B'_ab=T_a B_ab T_b^(-1).
```

All seven tree transports B' are identity. The other transports are
holonomies of the corresponding tree cycles.

For any three neighbors a,b,c on distinct coordinate axes, the graph
triangle is a six-link loop with vertices
`a, a+b, b, b+c, c, c+a, a`. It is bounded by three elementary faces of
the signed three-cube, all opposite the star center: the face based at a
in directions b,c, the face at b in directions a,c, and the face at c
in directions a,b. Signs are retained when converting these to positively
oriented lattice faces. None of their edges belongs to the active star.

One explicit path deformation, with endpoints a and b+c, is

```text
(a,a+b,b,b+c)
 ->(a,a+b,a+b+c,b+c)
 ->(a,a+c,a+b+c,b+c)
 ->(a,a+c,c,b+c).
```

Each change crosses one of those faces. The holonomy differences telescope
with their conjugations intact, so the triangle chord is at most the sum
of the three plaquette chords. This argument applies to noncommuting links.

The twelve nontree edges among vertices 2,...,7 require one such triangle
each. For an edge `1--a`, a=4,...,7, the tree cycle reduces by the two
triangles `(2,1,a)` and `(0,2,a)`. The last edge `1--3` uses four triangles,
as witnessed by the path changes

```text
(0,2,1,3) ->(0,2,4,1,3) ->(0,4,1,3) ->(0,4,3) ->(0,3).
```

The resulting fillings have respectively 3, 6 or 12 distinct exterior
plaquettes. All lie in the box `[-1,1]^4` about the center. Let F_ext
contain the three opposite faces for every signed triple of distinct
axes: there are 32 triples and 96 distinct faces. With

```text
Q_x=sum_(p in F_ext+x) chord(U_p)^2,
```

Cauchy--Schwarz on each filling gives the pointwise result

```text
max_(a,b) |B'_ab-1|^2 <=12 Q_x.
```

Thus `Q_x<=delta` implies the preceding theorem's chord threshold
`|B'_ab-1|<=2^(-14)`. Q_x uses only exterior links and is gauge invariant.
The tree's individual transports need not be small in the original gauge.

**Coordinates that preserve the conditional law.** For the oriented
spokes q_a, set `p_a=q_a T_a^(-1)` and `r_a=p_0^(-1)p_a`, so r_0=1.
Conditional on the exterior, these maps factor the original product Haar
prior into Haar on p0 and product Haar on the seven r variables. The
action is exactly the preceding quotient action with B' in place of B.
All T_a depend only on the exterior; no active link has been used to
choose this coordinate change.

On `Q_x<=delta`, use the unique minimum z(B') from that theorem. On its
complement put every z_a=1. Define

```text
E_x=sum_(a!=0) angle(r_a z_a^(-1))^2,       0<=E_x<=7pi^2.
```

The good minimum depends continuously on B' within the allowed region
by compactness and uniqueness, so this piecewise observable is measurable.
Under an arbitrary original gauge transformation, B', r and the good z
are conjugated by the gauge value at neighbor 0. The bad reference 1 has
the same covariance. Consequently E_x is gauge invariant. Reflection
about z on the good event still preserves the conditional product Haar
prior, because z is fixed by the exterior.

**The actual Wilson tail pays for every bad exterior.** The existing
parity chessboard estimate, before simplifying its finite-volume exponent,
gives for any set F of distinct plaquettes

```text
E_Wilson exp((beta/64) sum_(p in F) chord(U_p)^2)
 <=exp(41|F|) beta^(6|F|/N),       beta>=1, 4 divides N.
```

In particular, for one star and N>=1152,

```text
Pr(Q_x>delta)<=p_beta,
p_beta=beta^(1/2) exp(3936-beta delta/64).
```

The chosen source satisfies `tau E_max=delta/128`. Hence

```text
exp(tau beta E_max) p_beta
 =beta^(1/2) exp(3936-beta delta/128)<=beta^(-4),
                                                    beta>=2^52.
```

This is an all-beta estimate above the onset. At beta0=2^52, the logarithm
after multiplication by beta^4 is negative using `log 2<1`, because
`3936+234<beta0 delta/128=32768/3`. Its derivative is negative thereafter
since `beta delta/128>9/2`.

On a good exterior, the previous conditional moment at
`t_0=1/(2pi^2)` is at most `M_0=56^(21/2)`. Concavity of the power
`s/t_0` improves the bound at a smaller source to

```text
E[exp(s beta E_x)|exterior]<=M_0^(s/t_0)=exp(C_0 s).
```

On a bad exterior use its bounded range. Since `exp(C_0 s)>=1`, the
conditional bound for all exteriors is

```text
E[exp(s beta E_x)|exterior]
 <=exp(C_0 s)+(exp(s beta E_max)-1) 1_(Q_x>delta).
```

For `0<=s<=tau`, the averaged correction is at most
`s E_max beta^(-3)`, using `exp u-1<=u exp u` and the preceding tail.
This proves the single-star version with the small-source prefactor
retained, rather than paying M0 at every smaller source.

**Joint moments retain the exterior correlations.** First take a set of
centers whose cyclic sup-norm distances are at least three. Their boxes
`[-1,1]^4` have disjoint vertex sets. In particular their 96-face exterior
sets are disjoint, use none of the other active stars' links, and no
plaquette touches two active stars. Conditional on all remaining links,
the original Wilson action and Haar prior therefore factor across these
active stars. Their exterior events need not be independent.

For any subset S of these centers, apply the parity estimate to the union
of its 96|S| exterior plaquettes. It gives

```text
Pr(Q_x>delta for every x in S)<=p_beta^|S|.
```

The exponent `6*96|S|/N` is at most `|S|/2`; this uses N>=1152,
without requiring N to increase with |S|. Expand the product of the
conditional one-star bounds and apply this inequality to each subset.
For k separated stars the result is

```text
E exp(s beta sum E_x)
 <=[exp(C_0 s)+(exp(s beta E_max)-1)p_beta]^k
 <=exp(s k [C_0+E_max beta^(-3)]),       0<=s<=tau.
```

For arbitrary A, join two centers when their cyclic sup-norm distance is
at most two. This graph has degree at most `5^4-1=624`, so a fixed greedy
coloring uses at most 625 colors. Each color has the required separation.
Holder with 625 factors, at the enlarged source 625s, proves the stated
joint bound. There is no additional divisibility-by-three assumption.

**Signed cubic control survives exterior averaging too.** Suppose G_x is
an observable of a star quotient and its exterior, odd under reflection
about z on the good exterior event, and `|G_x|<=K_x E_x^(3/2)` everywhere.
Define

```text
C_3(s)=108 M_0/[e^3(t_0-s)^3].
```

For `0<=s<=tau`, the preceding conditional pairing theorem and the bad
exterior estimate prove

```text
|E_Wilson [G_x exp(s beta E_x)]|
 <=K_x [C_3(s) beta^(-2)+E_max^(3/2) beta^(-4)].
```

For separated stars, if each G_x depends only on its own active variables
and the common exterior, conditional factorization and the same subset
expansion also give

```text
|E_Wilson [(product_(x in A) G_x) exp(s beta sum_(x in A) E_x)]|
 <=(product_(x in A) K_x)
     [C_3(s) beta^(-2)+E_max^(3/2) beta^(-4)]^|A|.
```

These are actual bare-Wilson expectations with the exterior averaged,
under the stated geometry and coupling conditions. The original
predictor's mixed observable has not been identified with this odd class.
Its dependence on the retained conditional minima and on larger patches
remains uncontrolled. The joint bounds contain no separation decay, do
not apply automatically to evolved laws, and do not prove a mass gap.

**All centered stars can vanish on a nonflat stationary field.** This is
a concrete limitation of the new observable, even when every star is
included. Write `u(phi)=cos(phi)+k sin(phi)` for one fixed imaginary
quaternion unit k. On a torus of side N, put `theta=2pi/N^2` and define

```text
U_1(x)=u(theta x_0),
U_0(x)=1                         if x_0!=N-1,
U_0(x)=u(-theta N x_1)           if x_0=N-1,
U_2(x)=U_3(x)=1.
```

Coordinates in these formulas use representatives 0,...,N-1. Every
positively oriented `(0,1)` plaquette is exactly u(theta), including the
corner where both coordinates wrap, since `u(theta N^2)=1`. Every other
plaquette is identity. The field is stationary for the full SU2 Wilson
action: the two nontrivial oriented plaquette contributions to each
relevant link have opposite imaginary parts; derivatives in the two
orthogonal color directions vanish as well.

For N>=2048, its exterior energy at every star is
`Q_x=64 sin^2(theta/2)<=16theta^2<delta`, and all exteriors are good.
The quotient r_a is the holonomy of a loop containing one plaquette, or
two for the opposite root neighbor. Hence `|r_a-1|<=2theta`.
The previous filling gives `|B'_ab-1|<=12theta`.

Stationarity by itself would not imply that this quotient is the
conditional minimum. Here one can verify the stronger statement directly.
At this stationary r, its diagonal multipliers and off-diagonal blocks
give

```text
||H_r-H_0||<=36theta+384theta^2<1/8.
```

The last inequality follows already from `theta<=2^(-19)`, using pi<4
and N>=2048. Thus `H_r>=(1/4)I`. The exact stationary quadratic identity
then proves that r is the unique global conditional minimum. Consequently

```text
E_x=0 for every vertex x,
chord(U_(x,01))^2=4 sin^2(theta/2)>0.
```

The total Wilson action is `2N^4 sin^2(theta/2)`, tending to `2pi^2` as N
increases. This rules out a pointwise bound of full input curvature by
any finite multiple of the sum of these centered star displacements.
It is not a statement about the probability of this configuration under
Wilson, or about its nonlinear predictor output. A probability estimate
for retained curvature remains possible and necessary; the stationary
field is not a counterexample to a mass gap.

The [exterior-star diagnostic](../../scripts/probe_yang_mills_star_exterior.py)
and [record](../../data/yang_mills_star_exterior_diagnostic.json) verify the
integer path deformations, distinct exterior fillings, noncommuting
transport identities, exterior gauge covariance, full conditional action
preservation, separated-box coloring, dependent-event product expansion,
and scalar onset and source-excess budgets. It also evaluates the constant
flux field near ordinary and wrapping sites, checking its stationary star
equations, positive global quadratic form and nonzero plaquettes without
allocating an entire large torus. The probability-table checks
are not Wilson samples. The all-beta and actual-law conclusions above
are analytic arguments using the existing chessboard theorem; they have
not been added as Lean endpoints.

### Exact constant-flux transport by the original predictor

The stationary flux example above also survives the **original nonlinear
prediction map**, under explicit sufficient conditions for its minimizing
branches. This statement uses the pinned `YM/RG/Patch.lean` and
`YM/RG/Block.lean` definitions, `Patch.frame_gauged` in
`YM/Branch/Transport.lean`, and `Patch.bond_gauge` in
`YM/Branch/Predict.lean`. It does not replace the frames by axial ones or
condition the original tag probabilities on a favorable event.

Fix an odd block ratio L>=3, J>=4, R=(J+3)L, and the original kernel K
with `Patch.Branches K SU2`. The producer `Axial.viable` in
`YM/Branch/Pick.lean` supplies such branches for every patch with common
positive cutoffs; no evaluated values of those cutoffs are needed here.
Write `u(a)=cos(a)+k sin(a)` in one fixed quaternion circle. If N is a
multiple of L, M=N/L>=4, and theta=2pi/N^2, impose

```text
2 R^2 theta < K.frame_cut,
b_theta := theta^2 L^2 J(L^2-1)/24 < min(K.predictor_cut,1/2).       (F)
```

For every fixed L,J,K these hold for all sufficiently large N divisible
by L. The original predictor of the periodic unit-flux field U_N from
the previous section is exactly the same unit-flux field U_M at coarse
period M, for **every original site and bond tag**. Thus its positively
oriented `(0,1)` plaquette is `u(L^2 theta)` everywhere. The proof follows.
Here unit flux labels this embedded Abelian family; no topological
protection or superselection sector of the full SU2 theory is asserted.

On the integer cover, first use the Landau-gauge field

```text
U_theta,0(x)=1,  U_theta,1(x)=u(theta x_0),
U_theta,2(x)=U_theta,3(x)=1.
```

Only the relative order of axes 0 and 1 affects an original axial route;
each of these two orders occurs twelve times among the 24 permutations.
A center-rooted axial frame at y is either `u(theta y_0 y_1)` or 1.
For x,y in the full patch box, the phase of every `Patch.via` used in
`usesMin` is one of

```text
theta y_0(y_1-x_1),  theta x_0(y_1-x_1),
theta x_1(x_0-y_0),  theta y_1(x_0-y_0).
```

Its chord is at most `2R^2 theta`. The first inequality in (F) therefore
puts the actual frame on the unique minimizing branch. Let h_theta(y)
be that pinned frame. Constant conjugation by any element of the chosen
circle fixes U_theta. The exact `frame_gauged` identity, or uniqueness of
the pinned minimum, implies that h_theta(y) commutes with every such
element. In SU2 their common centralizer is precisely that circle.
No explicit formula for h_theta is required.

At a coarse cover site X, the translated fine field satisfies

```text
U_theta(LX+y, i) = gauge(g_X) U_theta(y,i),
g_X(y)=u(-theta L X_0 y_1),  g_X(0)=1.
```

The source's gauge convention is `g(x)U_i(x)g(x+e_i)^(-1)`. Its frame
identity consequently gives the exact translated frame

```text
h_X(y)=h_theta(y) u(theta L X_0 y_1).
```

All site tags give this same frame. Crucially, the original connector
uses the same local coordinate y in the source and target frames. Their
common h_theta(y) cancels, since all factors commute in this circle.
Substituting the original length-L straight transport gives

```text
Y_0(X;y)=u(-theta L y_1),
Y_1(X;y)=u(theta L^2 X_0 + theta L y_0),
Y_2(X;y)=Y_3(X;y)=1.                                           (C)
```

These are exact finite-field identities, with no Taylor remainder.

The original roll weight is the law of the sum of J independent uniform
points in the centered four-dimensional L-block. Its coordinates are
independent, centered, and have variance `J(L^2-1)/12`. Define

```text
d_L(t) = (1/L) sum_{r=-(L-1)/2}^{(L-1)/2} cos(tr),
a_theta = d_L(theta L)^J.
```

The weighted quaternion means in (C) are respectively `a_theta`,
`a_theta u(theta L^2 X_0)`, 1 and 1. Symmetry removes the sine term, and
`cos(t)>=1-t^2/2` gives `a_theta>=1-b_theta>1/2`. By
`QuaternionWeightedMean.best_mean` and `bondCost_mean`, the best value
is the normalized mean and its cost on axes 0 and 1 is
`1-a_theta<=b_theta<K.predictor_cut`. The other two costs vanish.
Thus the actual best branch is selected for every bond tag, and on the
cover the predictor is

```text
P_theta,0(X)=1,  P_theta,1(X)=u(theta L^2 X_0),
P_theta,2(X)=P_theta,3(X)=1.                                   (P)
```

There is no replacement of a cutoff by a numerically convenient value.
On these branches the unused tags have exactly their original uniform
masses; the full `StepData.likelihood` still sums to one by `chosen`.

The torus seams can be handled exactly on the cover. The periodic lift
of U_N equals `gauge(k_N) U_theta`, where

```text
k_N(x)=u(theta N floor(x_0/N) x_1).                            (G)
```

For an axis-1 link this subtracts `theta N floor(x_0/N)` from its
phase. An axis-0 link is identity except when `x_0 mod N=N-1`, when
its phase is `-theta N x_1`. Replacing x_1 by its residue modulo N
changes that phase by a multiple of `theta N^2=2pi`. These identities
hold also at negative and multiple-wrap cover coordinates.

The function k_N is **not asserted to be a periodic torus gauge**.
The original patch frames are defined on cover configurations, and
`frame_gauged` allows any cover gauge. Applied at each fine root LX,
it transforms h_X(y) to
`k_N(LX) h_X(y) k_N(LX+y)^(-1)`. The inner endpoint factors cancel
in each connector. `bond_gauge` then transforms (P) by the root gauge
`X -> k_N(LX)`. With phi=L^2 theta=2pi/M^2 one has exactly

```text
k_N(LX)=u(phi M floor(X_0/M) X_1)=k_M(X).
```

The result is precisely the periodic unit-flux field U_M, including
coarse links that cross either seam. Periodic inputs give identical
local frames at cover roots differing by a period, so the calculation
descends to the original finite torus with its shared choices. This
argument does not require the patch to fit inside a single chart.

There are two useful obstructions. First, choose N>=2048 divisible by
4L and large enough for (F). The preceding stationary-star theorem
gives `E_x(U_N)=0` at every fine vertex, whereas

```text
chord(prediction(U_N)_(X,01))^2 = 4 sin^2(L^2 theta/2) > 0.
```

Consequently no pointwise bound of full **actual predicted curvature**
by any finite multiple of `sum_x E_x` can hold on all configurations.
The centered-star moment estimate controls local departures from the
conditional minima; those minima themselves can retain curvature.

Second, write S for total Wilson action, with one positively oriented
plaquette for each axis pair. The fine and predicted actions are

```text
S(U_N)=2N^4 sin^2(theta/2),
S(prediction(U_N))=2M^4 sin^2(L^2 theta/2),

S(prediction(U_N))/S(U_N)
  = sin^2(L^2 theta/2)/(L^4 sin^2(theta/2)) <= 1.                (A)
```

The inequality follows from `|sin(k t)|<=k|sin(t)|` for the positive
integer k=L^2. For fixed L,J,K the ratio tends to 1 as N increases,
and both actions tend to `2pi^2`. Thus there is no fixed q<1 for which
`S(prediction(U))<=q S(U)` holds uniformly in volume, even on these
minimizing branches. A finite sequence of prediction steps preserves
the unit flux at each step as long as its respective conditions (F)
hold. This last observation concerns prediction, not a sampled noisy
renormalization trajectory.

The original noise also has an exact conditional calculation here.
At fine coupling beta>0 let `alpha=K.penalty*beta` and
`A(alpha)=I_2(alpha)/I_1(alpha)`. The independent central SU2 link
noise has quaternion mean `A(alpha)*1`. Four distinct coarse edges
give, conditionally on U_N,

```text
E_kernel holonomy(V_(X,01)) = A(alpha)^4 u(phi),
E_kernel chord(V_(X,01))^2 = 2[1-A(alpha)^4 cos(phi)].            (N)
```

Relative to the kernel applied to flat input, the plaquette-energy
excess is exactly `A(alpha)^4 * 4 sin^2(phi/2)>0`. Equivalently,

```text
E_kernel[S(V) | U_N] - E_kernel[S(V) | flat]
  = A(alpha)^4 S(U_M),
E_kernel[S(V) | flat] = 6M^4[1-A(alpha)^4].
```

All original tag probabilities are included: on (F) they predict the
same field. Since `A(alpha)->1` as alpha increases, the excess-action
ratio to S(U_N) approaches one when both alpha and N increase. Hence
even this conditional, baseline-subtracted noisy action has no strict
contraction factor uniform in both weak coupling and volume. No claim
is made about which simultaneous limits the accepted calendar selects.

The [flux-prediction diagnostic](../../scripts/probe_yang_mills_flux_prediction.py)
and its [record](../../data/yang_mills_flux_prediction_diagnostic.json)
check the original axial route orders, signed path products, connector
cancellation, original roll means, integer seam identities, high-precision
action ratios, and noncommuting noise means. Connector checks use arbitrary
commuting base-frame values satisfying the required covariance; they do
not numerically find the selected frame. Its identification is the analytic
uniqueness argument above. The numerical record reports the cutoff values
that would suffice, without claiming to evaluate the accepted K's cutoffs.
Noise cubature is exact for the required link moments, not a sample from
the full noise law. These new universal statements are analytic proofs
and have not been added as Lean endpoints.

This does not disprove a mass gap: no probability lower bound for a
neighborhood of these fields, long-time correlation estimate, or small
spectral energy has been obtained. The remaining positive task is to
control the distribution of the retained backgrounds after integrating
local fluctuations, and propagate an estimate for the actual evolved
law. Neither star displacement concentration nor a deterministic strict
action contraction supplies that missing estimate.

### Collective instability and a Wilson probability bound near constant flux

The retained flux above is not a local minimum of the full Wilson action,
despite minimizing every single-star conditional action. For every even
N>=8 there is an explicit collective tangent a, with squared link norm
`||a||^2=N^4` and `max_e |a_e|<=1`, for which

```text
Q_N(a) := (d^2/dt^2) S(exp(t a) U_N)|_(t=0)
       <= -(5/N^2)||a||^2 = -5N^2.                            (I)
```

Here exp(t a) multiplies each positive link on the left. The corresponding
path decreases the action throughout `0<t<=1/(4N)`, and its endpoint
lowers S by at least `11/96`. A fixed product-Haar-preserving map built
from this path then gives, for the **original bare Wilson law** and any
beta>0,

```text
P_(beta,N){S(U)-S(T_N U)>=1/16} <= exp(-beta/16),
P_(beta,N){max_e |U_e-(U_N)_e|<=1/(512N^3)} <= exp(-beta/16).    (W)
```

The second event is a small neighborhood of one fixed representative.
These bounds do not estimate a neighborhood of the whole gauge orbit or
all retained backgrounds. Their constants do not depend on N.

Instability of Abelian chromomagnetic backgrounds is an established
phenomenon; see, for example, [Cea and Cosmai](https://arxiv.org/abs/hep-lat/9610028)
for its investigation in a lattice Schrödinger-functional setting. The
following calculations use the present periodic field and the original
Wilson action directly, rather than transferring a result between boundary
conditions. They are classical action statements, not eigenvalue bounds
for the reconstructed quantum Hamiltonian.

An elementary finite deformation first exhibits the saddle. Write
`theta=2pi/N^2`, `c=cos(theta)`, `s=sin(theta)`, and let the quaternion
units i,j,k satisfy ij=k. On the entire sheet x_1=0, multiply all
direction-0 links by `exp(u j)` and all direction-1 links by `exp(v i)`.
Leave other links unchanged. Only the `(0,1)` plaquettes in rows x_1=0
and x_1=N-1 change. Direct quaternion multiplication, including the
x_0 seam, gives their real parts as

```text
c cos(u)+s sin(u)sin(2v),    c cos(u),
```

respectively. The exact four-dimensional action difference is therefore

```text
Delta S(u,v)=N^3[2c(1-cos(u))-s sin(u)sin(2v)].                 (S)
```

Thus v alone traces a constant-action curve. The Hessian of this
two-parameter restriction, divided by its link-norm factor N^3, is

```text
[ 2c  -2s ]
[ -2s   0 ],
```

whose determinant is negative. For fixed v, the choice
`u=arctan((tan(theta)/2)sin(2v))` gives
`Delta S=N^3[2c-sqrt(4c^2+s^2 sin^2(2v))]`. Increasing v from 0 to
pi/4 produces a monotone escape with no action barrier. Its endpoint
drop is asymptotic to `pi^2/N`; the broader deformation below improves
this to a constant independent of N.

Represent a charged color vector `a_1 i+a_2 j` by the complex number
`a_1+sqrt(-1)a_2`. Complex multiplication by sqrt(-1) in the next
formulas rotates this color plane. All fields will be independent of
x_2,x_3, with no tangent in directions 2,3. The full action and tangent
norm are N^2 times their two-dimensional counterparts, and all other
plaquettes stay identity along the entire path.

Let x=x_0 in {0,...,N-1}, choose the centered representative
`y=x_1 in {-N/2,...,N/2-1}`, and put

```text
f(y)=cos(pi y/N), with f(-N/2)=0,
z(x,y)=f(y) exp(-2 sqrt(-1) theta x y),
a_0(x,y)=sqrt(-1) z(x,y),  a_1(x,y)=z(x,y).                    (V)
```

These define genuine periodic link tangents by their representatives.
Since `sum_y f(y)^2=N/2`, their full squared norm is N^4. In particular
this is an extended deformation, not a change confined to one star.

Here is an exact second-variation calculation. For the background link
angles alpha_0,alpha_1 from the preceding periodic flux formula, define
the charged parallel shifts

```text
T_0 w(x,y)=exp(2 sqrt(-1) alpha_0(x,y)) w(x+1,y),
T_1 w(x,y)=exp(2 sqrt(-1) alpha_1(x,y)) w(x,y+1),
r=exp(2 sqrt(-1) theta).
```

The four infinitesimal insertions transported to the plaquette root are
`b=(a_0,T_0 a_1,-r T_1 a_0,-r a_1)`. Expanding the original quaternion
product gives the exact quadratic form on a two-dimensional slice:

```text
Q_2(a)=sum_(x,y) [c |b_1+b_2+b_3+b_4|^2
                  +2s sum_(j<k) Im(conj(b_j)b_k)].            (Q)
```

This includes the curvature term that would be lost by replacing the
full Hessian with a positive covariant Laplacian. Gauge tangents lie
in the full Hessian's kernel at the stationary background; a negative
value of (Q) consequently cannot be a pure gauge direction.

For (V), the x-seam identity is exactly
`T_0 z=exp(-2 sqrt(-1) theta y)z`. The zero endpoint of f removes
the y-cut contribution in the required inner products. Define

```text
T=N sum_y f(y)^2=N^2/2,
A=N sum_y f(y)^2 cos(2theta y),
C=N sum_y f(y)f(y-1)=T cos(pi/N).
```

Substitution in (Q), using the symmetry of f(y)f(y-1) about y=1/2,
gives

```text
Q_2(a)=2c(2T-A-C)-2s(A+C+T).
```

For completeness, the off-diagonal Hessian block used in this reduction
is `exp(-sqrt(-1)theta)[(1-T_1*)T_0+T_1*-r]`; its imaginary quadratic
pairing supplies the second term above. The norm on the slice is 2T.

Put d=2-A/T-C/T. The cosine bound and a weighted second-moment estimate
give

```text
0<=d<=7pi^2/(6N^2),
Q_2(a)/(2T)=(c+s)d-3s.                                      (R)
```

Indeed f^2 decreases with |y| on the N-1 interior points. The elementary
oppositely ordered finite-sum inequality gives
`sum y^2 f^2 / sum f^2 <= N(N-2)/12 <= N^2/12`. Hence
`1-A/T<=theta^2 N^2/6`; also `1-C/T<=pi^2/(2N^2)`.

For N>=8, `theta<1/10`, `c+s<=11/10`, and
`s>=(599/600)theta`. Using `3<pi<22/7` in (R) yields the conservative
bound

```text
Q_2(a)/(2T) <= -11117/(2100N^2) < -5/N^2,
```

which proves (I) after lifting to four dimensions. No numerical
eigensolver or continuum approximation enters this inequality. The
exact formula also gives the sharper asymptotic trial quotient
`N^2 Q_2(a)/(2T) -> 7pi^2/6-4-6pi`, approximately -11.335.

The quadratic descent extends to a finite path with a uniform gain.
Conjugation by the constant quaternion k fixes U_N and sends every
charged a_e to -a_e. Gauge invariance therefore makes
`S(exp(t a)U_N)` an even function of t. In each affected plaquette,
the four exponential factors have generator norms at most 1, so the
absolute fourth derivative of its price is at most `4^4=256`.
Only the N^4 plaquettes in the (0,1) plane contribute along this path.
Taylor's theorem and (I) imply

```text
S(exp(t a)U_N)-S(U_N)
  <= -(5/2)N^2 t^2+(32/3)N^4 t^4.                            (E)
```

For `0<t<=t_*=1/(4N)`, the corresponding derivative bound is
`S'(t)<=-(7/3)N^2 t<0`. At t_* the right side of (E) is `-11/96`.
Every link moves by chord at most `1/(4N)`. Thus the starting
configuration, although fixed by the flux prediction formula, has a
collective classical escape with a fixed action gain.

To obtain (W), fix these tangent values once and define on **all**
configurations

```text
(T_N U)_e=exp(t_* a_e) U_e.
```

This is a continuous bijection preserving the original product-Haar
prior, since each multiplier is fixed independently of U. For any
measurable event B on which `S(U)-S(T_N U)>=h>0`, the exact Wilson
density `Z^(-1)exp(-beta S(U))` gives

```text
P_(beta,N)(B)
 <= exp(-beta h) P_(beta,N)(T_N B)
 <= exp(-beta h).                                            (H)
```

There is no unknown partition-function ratio: both integrals use the
same Z. Taking B to be the action-decrease event and h=1/16 proves
the first bound in (W).

One can certify a concrete neighborhood inside this event. If U and V
differ by chord at most epsilon on every link, a double telescoping of
each four-factor plaquette product shows

```text
|[S(U)-S(T_N U)]-[S(V)-S(T_N V)]|
 <= 96 t_* N^4 epsilon = 24N^3 epsilon.                       (L)
```

For a single plaquette, replacing each of its four link factors costs
at most epsilon; the difference between the transformed and original
replacement has norm at most epsilon times the sum of the four fixed
multiplier chords. Thus its mixed difference is at most
`4 epsilon sum_j |exp(t_* a_j)-1|<=16t_* epsilon`.
There are 6N^4 positive-axis plaquettes. Unlike the calculation at U_N,
this bound includes all planes and applies to arbitrary nearby inputs.

Use V=U_N and `epsilon=1/(512N^3)` in (L). The action gain throughout
that neighborhood is at least
`11/96-3/64=13/192>1/16`, proving its bound in (W). Gauge invariance
gives the same estimate around any **fixed** gauge transform of U_N.
It does not bound the union over all gauge transformations. A finite
union of K such neighborhoods has the elementary bound
`K exp(-beta/16)`; controlling the size and adequacy of a covering of
the relevant retained backgrounds is an additional problem.

The [collective-instability diagnostic](../../scripts/probe_yang_mills_flux_instability.py)
and its [record](../../data/yang_mills_flux_instability_diagnostic.json)
check exact sheet actions, the charged quadratic form against direct
quaternion differentiation, the wide-mode formula, gauge null directions,
finite action decreases, and mixed transport bounds. Small full 4D
arrays verify the slice multiplicity and vanishing transverse faces;
large periods use the exact scalar reduction. Rational arithmetic checks
the all-volume constants. The measure argument (H) is analytic, not an
empirical probability estimate, and no new Lean endpoints are claimed.

This removes the interpretation of the constant-flux example as a
protected classical well. It also supplies a genuine bare-Wilson
probability estimate, but only for the stated escape event and shrinking
fixed-representative neighborhoods. It does not bound all retained
curvature, its distribution under the evolved law, or a physical-time
correlation. Those are still needed for a mass gap.

### Haar-preserving tree transport and the full flux gauge orbit

The fixed-representative restriction in the previous probability bound
can be removed for this background. For even N>=8 and beta>0, let
`O_N={gauge(g) U_N : g is any periodic vertex gauge}`. With the maximum
quaternion link distance, the original bare Wilson law satisfies

```text
P_(beta,N){dist_infinity(U,O_N)<=1/(2^18 N^4)}
 <= min(1, 2^34 N^6 exp(-beta/16)).                            (O)
```

This is an event around the **entire local gauge orbit**, not a fixed
gauge representative. It is still a shrinking neighborhood of the
specified constant-flux family. In particular, (O) is at most N^(-p)
whenever

```text
beta >= 16[(6+p) log N+34 log 2],       p>0.                   (B)
```

No claim is made that the accepted calendar automatically satisfies (B).
The proof constructs a new auxiliary change of variables for probability
estimation; it does not change the original RG kernel or its tag weights.

Choose the rooted coordinate spanning tree as follows. For a nonzero
vertex x with representatives in {0,...,N-1}, its parent is x-e_i,
where i is the first nonzero coordinate. All tree edges are positive,
nonwrapping links. There are N^4-1 tree edges, and every root path has
length at most D=4(N-1). Let h_U(x) be the ordered transport along that
tree from 0 to x, so h_U(0)=1, and define

```text
q(U)_e=h_U(x) U_e h_U(x+e_i)^(-1),       e=(x,i).
```

Every tree link of q(U) is identity. The frame h_U depends **only** on
the original tree links. Conditional on those links under the prior,
each remaining q(U)_e is a left-right rotation of an independent Haar
variable. This proves the exact tree-coordinate factorization; it is
the same finite Haar reduction used in the earlier partition estimate.
There is no determinant approximation or local gauge slice assumption.

A useful transport lemma follows directly. Fix any array M_e in SU2
with M_e=1 on the tree and define on all original configurations

```text
(R_M U)_e=h_U(x)^(-1) M_e h_U(x) U_e.                         (T)
```

This map preserves the tree links, hence h_(R_M U)=h_U, and

```text
q(R_M U)=M q(U),       R_M^(-1)=R_(M^(-1)).
```

Given the tree, (T) is a product of fixed left rotations of the remaining
links. Fubini and Haar invariance therefore prove that R_M preserves the
**full original product-Haar prior**. Its inverse and conditional
measure preservation are exact. Gauge fixing an arbitrary deformation
afterwards would not, by itself, establish this property.

To choose M, let W_N be the escaped endpoint from the preceding section,
`W_N=exp(a/(4N)) U_N`, with `S(U_N)-S(W_N)>=11/96`. The original U_N
already equals one on this tree: its nonwrapping direction-0 links are
one, as are its direction-1 tree links at x_0=0 and its transverse links.
Set

```text
Q_N=q(W_N),        M_e=(Q_N)_e (U_N)_e^(-1).                  (M)
```

Then M is identity on the tree, and
`R_M U_N=Q_N`. Consequently (T) has the same action gain at U_N as the
previous finite escape. This construction uses its **endpoint**; it
does not gauge-correct a tangent and then assume its fourth-derivative
bound has survived.

The multipliers in (M) need not all be of size O(1/N). Nevertheless
their sum of chords has the sufficient uniform estimate

```text
sum_e |M_e-1| <= 21N^3.                                     (C)
```

Here is a direct bound that also retains the seams. Use the complex
charged mode z and shifts T_0,T_1 from the preceding section. On the
entire discrete torus,

```text
|T_0 z-z|<=2pi/N,       |T_1 z-z|<=pi/N.
```

The first follows from `T_0 z=exp(-2i theta y)z`. The zero of f at
the chosen y-cut handles the two links touching that cut in the second
bound; elsewhere it is the cosine difference estimate. Thus the sum
of the four root insertions b for a (0,1) plaquette obeys

```text
|sum_j b_j| <= 3pi/N+4theta <= 4pi/N,        N>=8.
```

The second derivative of the quaternion product of their exponentials
has norm at most 16. At t=1/(4N), Taylor's theorem for that product
and the background plaquette chord <=theta give

```text
chord((W_N)_p)
 <= theta+t(4pi/N)+8t^2
 = (3pi+1/2)/N^2 < 10/N^2.                                 (F)
```

All other plaquettes of W_N are identity. Since W_N and its tree frame
are independent of x_2,x_3, their tree-gauged transverse links also
remain identity. The nonwrapping direction-0 links of Q_N are tree
links. A nonwrapping direction-1 link of Q_N is an ordered product of
at most N-1 adjacent tree-gauged (0,1) plaquettes, starting from its
identity tree link at x_0=0. Chord subadditivity and (F) bound it by
10/N. The corresponding U_N link has chord <=2pi/N<7/N. Hence
`|M_e-1|<=17/N` on the N^3(N-1) nonwrapping direction-1 links.
The two families of plane seam links contain 2N^3 links in total and
each multiplier has chord at most 2. All other multipliers are identity.
This proves (C), with no smallness assumption on an individual seam.

For arbitrary tree-gauge configurations q,v whose link distances are
at most epsilon, the earlier double telescoping gives

```text
|[S(q)-S(Mq)]-[S(v)-S(Mv)]|
 <= 24 epsilon sum_e |M_e-1|
 <= 504 N^3 epsilon.                                       (L)
```

The factor 24 is four replacements per plaquette times six plaquettes
per link. Inverses on negatively traversed links preserve their chord
distances. All six plaquette planes are included for these arbitrary
inputs. With

```text
epsilon=1/(2^14 N^3),
```

the action gain for every q within epsilon of U_N is at least
`11/96-63/2048=515/6144>1/16`. Pull this event back by q(U) and use
R_M in the previous exact Wilson density argument. It follows that

```text
P_(beta,N){max_e |q(U)_e-(U_N)_e|<=epsilon} <= exp(-beta/16).   (P)
```

Unlike a ball in the original links about one representative, this
event already includes arbitrary tree coordinates. The conditional
Haar argument accounts for them without a volume-dependent gauge net.

It remains to handle the gauge value at the root. For any periodic
vertex gauge g, the exact transport identities are

```text
h_(gauge(g)U)(x)=g(0) h_U(x) g(x)^(-1),
q(gauge(g)U)=g(0) q(U) g(0)^(-1).
```

The residual orbit of U_N is only a sphere of color axes. Indeed every
link has the form `cos(alpha_e)+k sin(alpha_e)`, and global conjugation
replaces k by a unit vector n in the imaginary quaternion space. For
two axes n,m, the maximum link distance between their representatives
is at most |n-m|. For each n choose a conjugator c_n and rotate both
U_N and M by c_n. These rotated multipliers are again identity on the
tree, have the same chord sum, and give (P) for that center. A continuous
choice of conjugators over the sphere is not required.

Put `eta=epsilon/2=1/(2^15N^3)`. A maximal eta-separated set on S^2
is an eta-net with at most `16/eta^2` points: its disjoint spherical
caps of Euclidean chord radius eta/2 each have area pi*eta^2/4, while
the sphere has area 4pi. Thus the required number of orientations is
at most `2^34 N^6`. The gauge-invariant rooted-coordinate tube

```text
A_N={U : inf_c max_e |q(U)_e-c(U_N)_e c^(-1)|<=eta}
```

is contained in the union of that many epsilon-balls of type (P).
Compactness makes the infimum attained and the event measurable.
The union bound proves

```text
P_(beta,N)(A_N)<=min(1,2^34 N^6 exp(-beta/16)).                 (G)
```

Only the global color sphere has been covered. There is no net over
the N^4 independent vertex gauge variables and no unaccounted gauge
Jacobian.

Finally relate this rooted-coordinate tube to the physical gauge-orbit
distance in (O). If two configurations differ by at most delta on each
link, their tree transports at x differ by at most d(x)*delta, where
d(x) is the root-path length. Therefore

```text
max_e |q(U)_e-q(V)_e| <= (2D+1)delta=(8N-7)delta.
```

If V is any gauge transform of U_N, q(V) is a global conjugate of U_N.
Taking the minimum over V in its compact gauge orbit shows that the
event in (O), of radius `1/(2^18N^4)`, lies inside A_N. This proves (O).
The reverse comparison `dist_infinity(U,O_N)<=dist_infinity(q(U),global orbit)`
also follows by undoing h_U, but is not needed for the bound.

Translation invariance and axis permutations give a finite-family
extension. Include all N^2 distinct plane translations of the template
and all six positive coordinate planes; translations in its two
spectator directions leave it unchanged. The probability of the union
of their physical gauge-orbit tubes is at most

```text
min(1, 6*2^34 N^8 exp(-beta/16)).                             (U)
```

This does not include arbitrary additional commuting holonomies or
general retained backgrounds. The earlier negative-mode calculation
used trivial transverse holonomies, and is not asserted for all such
moduli.

The [tree-transport diagnostic](../../scripts/probe_yang_mills_flux_orbit.py)
and its [record](../../data/yang_mills_flux_orbit_diagnostic.json) check
the escaped endpoints in tree gauge, curvature and total-rotation
bounds, the exact inverse map, preservation of every original tree
link, root-conjugation covariance, and conditional quaternion rotations.
They also check physical-to-rooted distance bounds, the mixed action
estimate, color-orbit distances, and scalar coupling budgets. Haar
preservation and the complete sphere-covering argument are analytic;
the checks are not Wilson samples and no huge orientation net is
materialized. No new Lean endpoints are claimed.

There is also an exact sufficient condition for transfer to a non-Wilson
density proportional to `exp(-beta S(U)+ell(U))` against the same Haar
prior. If, on the relevant escape event, each chosen map satisfies
`ell(U)-ell(R_M U)<=d`, the same change of variables replaces its bound
by `exp(-beta/16+d)`. A common such cost across the orientation net
would replace (G) by `min(1,2^34N^6 exp(-beta/16+d))`. No estimate of
this transport cost for the actual evolved density has been proved here.

This closes the gauge-orbit covering problem for the stated flux
neighborhood. The neighborhood still shrinks as N^(-4) in the original
links, and the probability estimate requires the explicit competition
between beta and log N. A typical retained-background event, the actual
evolved density, and exponential decay in physical time remain to be
controlled before a mass gap follows.

### Exact noise transport costs and the remaining input-law estimate

The actual RG kernel admits exact transport formulas, including for the
tree-preserving maps R_M above. They give quantitative upper bounds on
the marginal density costs, but do not yet provide the direction of
density change needed to transfer the Wilson escape estimate. The
original distribution of prediction centers matters essentially.

Keep the original input and tag law together in a latent variable X,
and write P(X) for `StepData.prediction`. Thus the law of X includes
every original `StepData.likelihood` weight; no tag event is conditioned
away. With `alpha=K.penalty*beta_fine>0`, define

```text
H(a)=integral_SU2 exp(a Re u) du=2 I_1(a)/a,   H(0)=1,
A(a)=H'(a)/H(a)=I_2(a)/I_1(a),
k_P(V)=H(alpha)^(-E) exp(alpha sum_e <V_e,P_e>),
f(V)=E_X k_(P(X))(V),                       E=4N^4.
```

These are exactly the original normalized noise and output density,
in unit-quaternion coordinates. Indeed `z(alpha)=exp(-alpha)H(alpha)`
and `price(VP^(-1))=1-<V,P>`. Standard hyperspherical divergence
formulas are discussed by [Kitagawa and Rowley](https://arxiv.org/abs/2202.05192);
the identities needed here follow directly from this partition function.

For two unit centers P,Q on one link, put `d^2=|P-Q|^2`. Rotation
invariance of Haar gives, for any real p,

```text
integral k_Q(v)^p k_P(v)^(1-p) dv
 = H(alpha sqrt(1+p(p-1)d^2))/H(alpha).                       (1)
```

The square root is always real because d<=2. In particular

```text
KL(k_Q||k_P)=alpha A(alpha) d^2/2.                            (2)
```

For p>1, `0<=A(a)<=1` and `sqrt(1+x)<=1+x/2` imply that the logarithm
in (1) is at most `alpha p(p-1)d^2/2`. These are exact SU2 noise
formulas; they do not substitute a Gaussian for the kernel.

For a tree-preserving R_M, set `b_e=|M_e-1|` and `B_2=sum_e b_e^2`.
Condition on the output tree links. They determine h_V, and the map
rotates each remaining link by the now fixed element

```text
L_e=h_V(x)^(-1) M_e h_V(x).
```

The conditional noise law still factors over the non-tree links when
X is also fixed. The transformed density `k_P(R_M V)` has conditional
center `L_e^(-1)P_e`, whose distance from P_e is exactly b_e. Tree
factors do not change. Consequently, even though R_M depends on the
observed tree, its component likelihood moments are exactly

```text
C_p(M)=sum_e log[H(alpha sqrt(1+p(p-1)b_e^2))/H(alpha)],
integral k_P(R_M V)^p k_P(V)^(1-p) dprior(V)=exp(C_p(M)),
KL(k_P composed_with R_M || k_P)=alpha A(alpha) B_2/2.         (3)
```

The result is independent of P and of the frozen tree values. The
conditional argument is necessary; treating h_V as a fixed gauge
before conditioning would not justify a product integral.

Let `nu^M=(R_M^(-1))_*nu`, so its density is `f(R_M V)`. Jensen's
inequality applied to the actual posterior of X given V yields

```text
D_p(nu^M||nu) <= C_p(M)/(p-1) <= alpha p B_2/2,       p>1,
KL(nu^M||nu) <= alpha A(alpha) B_2/2.                         (4)
```

There is also an exact description of how mixing can reduce the last
cost. If pi(.|V) is the original posterior law of X, the relative-entropy
chain rule gives

```text
KL(nu^M||nu)
 = alpha A(alpha) B_2/2
   - E_(V~nu^M) KL(pi(.|R_M V)||pi(.|V)).                    (5)
```

This is the chain rule for the original joint law of X,V and the law
obtained by applying R_M^(-1) only to V. Both joint laws have the same
X marginal. A lower bound on the **component** cost in (3) therefore
does not give a lower bound on the marginal evolved-law cost. For
example, a finite equal-weight center mixture invariant under a
rotation can have zero marginal cost for that rotation and positive
component cost; the posterior term accounts for all of it. That example
illustrates the identity, not a selected predictor distribution.

The costs in (3) are not volume-independent for our escape. For the
physical fixed-link deformation `V_e -> exp(a_e/(4N))V_e`, its squared
rotation sum obeys

```text
N^2/(4pi^2) <= B_2,physical <= N^2/16.                        (6)
```

This follows from `sum |a_e|^2=N^4`, `|a_e|<=1`, and the sine bounds
for the exponential chord. For the tree-preserving endpoint map from
the preceding section there are instead the analytic bounds

```text
N^3/2048 <= B_2,tree <= 42N^3.                               (7)
```

The upper bound follows from `b_e<=2` and `sum b_e<=21N^3`. To see
the lower bound, look at horizontal seam links x_0=N-1 with
`0<=y=x_1<=floor(N/32)`. At y=0 their multiplier is exactly
`exp(j/4)`, since the N horizontal escape factors all equal
`exp(j/(4N))`. At general such y, write

```text
h_y=exp(i t sum_(r=0)^(y-1) f(r)),
B_y=product_(x=0)^(N-1) exp(t a_0(x,y)),
t=1/(4N),        u_y=exp(-k theta N y).
```

The seam multiplier is `h_y B_y u_y h_y^(-1) u_y^(-1)`.
For r=y/N, the product telescope and the Lipschitz bound for the
quaternion exponential give

```text
|M_seam(y)-exp(j/4)| <= (pi+1/2)r+(pi^2/8)r^2.
```

Use `r<=1/32`, `pi<22/7`, and
`2 sin(1/8)>=383/1536`. The resulting chord is at least 1/8.
There are `N^2(floor(N/32)+1)>=N^3/32` such links, proving (7).
In particular the exact conditional component cost satisfies

```text
alpha A(alpha) N^3/4096
 <= KL(k_P composed_with R_M || k_P)
 <= 21 alpha A(alpha) N^3.                                  (8)
```

Equations (4) and (8) show why an input-independent component estimate
does not supply a bounded transport cost for the escape argument.
They do not establish that the actual marginal cost grows this way;
its posterior reduction in (5) remains to be controlled.

The missing density-direction estimate can be written particularly
explicitly. Directly from the original mixture,

```text
f(R_M V)/f(V)
 = E_(X|V) exp(alpha sum_e <(R_M V)_e-V_e,P_e(X)>).            (9)
```

For a proposed coarse coupling beta_c, let
`ell(V)=log f(V)+beta_c S(V)` and `g(V)=S(V)-S(R_M V)`. Then the
residual cost required in the previous section is exactly

```text
ell(V)-ell(R_M V)
 = beta_c g(V)
   - log E_(X|V) exp(alpha sum_e <(R_M V)_e-V_e,P_e(X)>).       (10)
```

For example, a sufficient condition for a bound by d is

```text
alpha sum_e <(R_M V)_e-V_e,E[P_e(X)|V]>
 >= beta_c g(V)-d,                                         (11)
```

by Jensen. No such condition on the actual posterior mean has been
proved. An average relative entropy bound is not silently promoted to
the pointwise inequality (10) on the escape event.

Coupled input/output transport is another possible way to avoid paying
the full component cost. For two joint models on the same latent space,
with laws rho_0,rho_1 and centers P_0(X),P_1(X), one has the exact
joint entropy decomposition

```text
KL(joint_1||joint_0)
 = KL(rho_1||rho_0)
   +(alpha A(alpha)/2) E_(rho_1) sum_e |P_1(X)_e-P_0(X)_e|^2. (12)
```

The output divergence is at most this quantity. If
`r=d rho_1/d rho_0`, its corresponding joint order-p likelihood moment
is the rho_0 integral of

```text
r(X)^p product_e
  H(alpha sqrt(1+p(p-1)|P_1(X)_e-P_0(X)_e|^2))/H(alpha).
```

Any application to changed input configurations must include the
original tag weights in rho_0,rho_1. No appropriate input/tag transport
and predictor-mismatch bound has yet been supplied.

There is a further distinction for the tree map: replacing R_M V by
R_M P in a center comparison would discard its dependence on the
**output** tree. For fixed P_0,P_1, the correct component formula is

```text
KL(k_(P_1) || k_(P_0) composed_with R_M)
 = (alpha A(alpha)/2) [sum_(e in tree) |P_1,e-P_0,e|^2
   + E_(V_tree~k_(P_1,tree))
       sum_(e off tree) |P_1,e-L_e(V_tree)^(-1)P_0,e|^2].      (13)
```

This follows by first disintegrating on the tree and then applying
(2) to its conditional non-tree factors. It isolates the additional
tree-alignment expectation rather than assuming it vanishes.

Noise also gives an exact geometric reduction for the flux event.
Let rho_P denote the actual predictor pushforward, with all input and
tag weights included, and let `B_r(O)` be the maximum-link-distance
r-neighborhood of any fixed gauge orbit O. The existing partition
ratio `z(alpha/2)/z(alpha)<=2^(3/2)` gives

```text
Pr(max_e chord(eta_e)>s)
 <= epsilon_(alpha,N)(s)
 := min(1,4N^4 2^(3/2) exp(-alpha s^2/4)).                    (14)
```

Since `V_e=eta_e P_e`, the distances of V and P from the same orbit
differ by at most that maximum noise chord. For `0<s<=r`, therefore,

```text
rho_P(B_(r-s)(O))-epsilon_(alpha,N)(s)
 <= nu(B_r(O))
 <= rho_P(B_(r+s)(O))+epsilon_(alpha,N)(s),                    (15)
```

with the bounds clipped to [0,1]. The only uncontrolled probability
in this reduction is the event defined by the **actual predictor**.
It is a preimage event under the blocking map; the earlier bound on
an input flux-orbit tube is not an upper bound for that larger preimage.

For the very thin orbit neighborhoods already considered, there is
also a useful direct upper bound that requires no predictor estimate.
Condition on X and the output tree links. Each remaining tree-gauge
coordinate is a left-right rotation of an independent original noise
link, and its density relative to Haar is at most `1/z(alpha)`.
There are `m=3N^4+1` such coordinates. If v(epsilon) is the Haar mass
of a quaternion chord ball of radius epsilon, each fixed rooted ball
therefore has probability at most `[v(epsilon)/z(alpha)]^m`.
This holds conditionally and survives the actual posterior averaging;
independence of the marginal output links is not assumed.

Apply the same color-sphere cover as before, with
`epsilon=1/(2^14N^3)` and orbit radius epsilon/2 in rooted coordinates.
The full gauge-orbit tube of physical radius `1/(2^18N^4)` obeys

```text
nu(B_(2^(-18)N^(-4))(O_N))
 <= min(1,2^34N^6 [v(2^(-14)N^(-3))/z(alpha)]^(3N^4+1)).      (16)
```

This is an **actual one-step output bound for every input law**, not
a Wilson comparison. For `0<=epsilon<=2`, write
`phi=2 asin(epsilon/2)`. The Haar radial formula gives
`v(epsilon)=(phi-sin(phi)cos(phi))/pi`. The inequalities
`sin(t)^2<=t^2` and `phi<=pi epsilon/2` bound this by
`pi^2 epsilon^3/12<=epsilon^3`. For alpha>=1, the earlier partition
estimate gives

```text
z(alpha)>=c alpha^(-3/2),
c=8 exp(-1/2)/(3pi^3)>1/64.
```

The last constant bound follows already from `exp(1/2)<2` and `pi<4`.
Consequently, whenever `1<=alpha<=N^6`, the bracket in (16) is at
most `2^(-36)`. For `0<alpha<1`, Jensen gives
`z(alpha)>=exp(-alpha)>1/4`, so the same bracket bound holds.
For even N>=8 and `0<alpha<=N^6` this proves the simple consequence

```text
nu(B_(2^(-18)N^(-4))(O_N)) <= exp(-N^4).                     (17)
```

For example, taking logarithms of the preceding bound and using
`log 2>1/2`, `log 2<1`, `log N<=N` gives at most
`16+6N-54N^4<=-N^4`. Neither minimizing predictor branches nor a
special input distribution are required for (16)-(17).

The calendar condition now follows asymptotically **conditional on a
Selected history**, with the quantifiers uniform in both period and
finer starting depth. Write `D_m=denominator m`, `L_m=block m`,
`n_(m,p)=period(p)*D_m`, `kappa=kernel.penalty`, and `b=slopeConstant`.
For a starting depth H>m, `Selected.represents` at m+1 and `Conv.band`
give

```text
0<alpha_(H,p,m)=kappa*beta(H,p,m+1)
 <=2 kappa [bar+b(log D_m+log L_m)].
```

Here positivity uses `Fits.delayed` and the lower band; no lower
bound by one is needed. `Fits.mesh` is exactly `Gentle`, which says
`log L_m/log D_m -> 0`. Thus eventually `log L_m<=log D_m`, and

```text
alpha_(H,p,m) <= C_0+C_1 log D_m,
C_0=2 kappa bar,             C_1=4 kappa |b|.
```

Every period is a positive multiple of four and `D_m>=3^m`.
For `D_m>=max(1,[(C_0+C_1)/4096]^(1/5))`, the inequality
`log D_m<=D_m` therefore gives

```text
alpha_(H,p,m) <=(C_0+C_1)D_m <=(4D_m)^6 <=n_(m,p)^6.
```

Consequently there is m_0, depending on the fixed calendar, such that
for **every m>=m_0, p, and H>m**, the actual normalized one-step output
obeys (17), with N=n_(m,p). The identity between that output and the
represented level law uses `Selected.steps` and preservation of the
partition integral. At each fixed m, the upper band is independent of
H,p; the increasing period list also gives the condition for all
sufficiently large p, uniformly over H>m. These are consequences of
the stated history axioms, not a construction of a selected history,
an all-level numerical verification, or a bound on the unblocked
starting level H=m. The sources are the pinned `YM/Lattice/Scale.lean`
and `YM/RG/History.lean`.

The suppression comes from the small coordinate volume of the tube.
It does not estimate the relative weights of retained backgrounds
after their typical fluctuations have been included.

There is an actual-kernel counterexample to transferring Wilson flux
suppression uniformly over all input laws and unrestricted couplings.
It concerns the more concentrated-noise regime, and does not contradict
(16)-(17). Fix L,J,K and take an even
coarse N large enough that the fine unit-flux field U_(LN) satisfies
the earlier strict minimizing-branch inequalities. Take as input the
gauge average of the point mass at U_(LN). The original predictor
then lies on O_N for every original tag, by the proved flux formula
and original gauge covariance. Thus the original noisy output obeys

```text
nu_alpha(B_r(O_N)) >= 1-epsilon_(alpha,N)(r) -> 1
                  as alpha->infinity, for every fixed r>0.  (18)
```

One can also use a fixed gauge-invariant input density against Haar,
so this is not dependent on allowing singular inputs. On the strict
branches, `selected_cont`, `best_cont`, `min_open` and `best_open` in
the pinned `YM/RG/Measurable.lean` make the prediction continuous near
U_(LN). Choose a sufficiently small fine-link neighborhood whose
predictions are within r/2 of O_N, normalize its Haar restriction,
and average over vertex gauges. This produces a gauge-invariant,
absolutely continuous input law, independent of alpha. Every predicted
center remains in B_(r/2)(O_N), and (15) now gives
`nu_alpha(B_r(O_N))>=1-epsilon_(alpha,N)(r/2)->1`.

For a fixed N, this contradicts any claim that the bare-Wilson
suppression `2^34N^6 exp(-beta_c/16)` transfers to **every** input law
as both alpha and beta_c grow. It does not contradict that suppression
for Wilson inputs or for the selected evolving family. The comparison
law here was deliberately concentrated near the flux background, and
no claim places it on that family. It rules out an unrestricted
input-independent transfer; estimates beyond the noise-volume regime
must use additional information about the input distribution.

The [noise-transport diagnostic](../../scripts/probe_yang_mills_noise_transport.py)
and [record](../../data/yang_mills_noise_transport_diagnostic.json) check
the exact one-link moments by independent integration over the uniform
disk marginal of S^3, the posterior entropy identity, coupled source
costs, conditional tree likelihood ratios, volume scaling, and noise
tails and cap volumes. Rational bounds certify the selected seam chords.
The examples are geometry and quadrature checks, not Wilson samples, and none of
these new universal statements has been added as a Lean endpoint.

Beyond the thin-tube estimate (16), the remaining problem is now explicit:
estimate (10), or construct
an input/tag transport with controlled costs in (12)-(13), or bound
the predictor event in (15), under the actual selected law. The
component formulas do not yet control general retained backgrounds or
establish exponential decay in physical time. The mass gap remains unproved.

### A two-sided escape that survives typical blocking noise

The preceding tiny orbit tubes are not necessary for one useful
fixed-frame fluctuation estimate. Pairing the two opposite physical
escapes cancels the deformation's first-order term **before** estimating
its noise. This gives an event that contains typical fluctuations about
the flux background, rather than requiring every noise link to be tiny.
The bounds below are analytic; they are not new Lean endpoints.

Keep the wide charged tangent a from the collective-instability section,
with `|a_e|<=1`, even N>=8, and `t=1/(4N)`. Define fixed maps and gains

```text
T_s(V)_e=exp(s a_e)V_e,
g_+(V)=S(V)-S(T_t V),       g_-(V)=S(V)-S(T_(-t) V),
G(V)=[g_+(V)+g_-(V)]/2.
```

Each T_s preserves the full original product Haar measure and has
inverse T_(-s). The earlier evenness and finite-escape bounds give
`G(U_N)>=11/96` for the constant-flux background. For any V, a positive
value of G implies that at least one of the two actual escapes lowers
the action by at least G. We do not assert that the better sign is fixed.

Fix any predicted field P and draw the original independent SU2 link
noises at alpha>0, so `V_e=eta_e P_e`. Put `A=A(alpha)=I_2(alpha)/I_1(alpha)`.
Multilinearity in the four distinct stored noises on each face gives
the exact mean and the uniform centered moment estimate

```text
E_noise G(V)=A^4 G(P),
E_noise exp(lambda [G(V)-A^4 G(P)])
 <= exp(18 A lambda^2/alpha),                     lambda in R. (1)
```

Here is a direct proof of the constant, including shared noises. The
real face contribution to G is the symmetric second difference of its
holonomy real part. With all other factors of norm at most one, its
second derivative in s has absolute value at most
`(sum_(e in face)|a_e|)^2<=16`. Its symmetric difference is therefore
at most `8t^2` in absolute value. Holding three noises fixed, the face
contribution is real linear in the fourth; applying this bound to every
unit quaternion gives a norm bound `8t^2` on that coefficient as well.

Reveal the independent original noises in any order. A Doob increment
of the full G is `<c_e,eta_e-A1>`. Conditional expectations replace
unrevealed noises by A1 in the multilinear polynomial (inverse noises
use quaternion conjugation), so they remain contractions. Each link belongs
to six faces, and hence `|c_e|<=48t^2`, even after revealing neighboring
noises. There are 4N^4 links, giving

```text
sum_e |c_e|^2 <=4N^4(48t^2)^2=36.
```

The previously proved exact centered quaternion MGF has proxy A/alpha.
Apply it conditionally to each increment and iterate to obtain (1).
The deterministic coefficient bound avoids any independence assumption
on plaquettes and any Gaussian substitution for the noise. The mean
identity follows by replacing all four independent noises by A1 in
each real face term. Equivalently, each noisy plaquette expectation
is A^4 times the predicted plaquette; the constant parts of the three
actions cancel.

For the event `E_gamma={V:G(V)>=gamma}`, (1) gives

```text
Pr_noise(E_gamma | P)
 >=1-exp(-alpha [A^4 G(P)-gamma]^2/(72 A))
                 whenever A^4 G(P)>gamma.                  (2)
```

At P=U_N, choose `gamma=11 A^4/192`. The failure probability is at most

```text
q_alpha=exp(-121 alpha A^7/2654208),                         (3)
```

uniformly in even N>=8. Since A tends to one, this failure bound tends
to zero as alpha grows. It concerns the full original product-noise
ensemble about the fixed flux representative. No maximum-link cutoff
or exceptional-noise event is imposed. The constants are conservative;
this does not claim a useful small numerical onset for alpha.

The same event has a simple **bare-Wilson** upper bound at beta>0:

```text
mu_beta(E_gamma)<=exp(-beta gamma).                         (4)
```

Indeed Haar preservation gives `E_mu exp(beta g_+)=1` and the same
identity for g_-. Cauchy--Schwarz applied to their geometric mean
gives `E_mu exp(beta G)<=1`; Markov proves (4). Thus there is no
extra factor of two from choosing a sign. In particular, the total
variation distance (supremum over events) between the fixed-center
noise law at U_N and the bare Wilson law is at least

```text
max(0,1-q_alpha-exp(-beta gamma)).                          (5)
```

For alpha,beta tending to infinity this lower bound tends to one,
uniformly in even N>=8. It distinguishes noisy backgrounds through
an action-gain event, while the tiny raw-link orbit tube can have very
small probability under both laws.

This event also gives a precise statement involving the **actual
predictor preimage**. Let rho_P be the original prediction distribution,
including all input and tag weights, and let nu be its original noisy
output. For any gamma>0 set

```text
B_gamma={P:G(P)>=2 gamma/A^4},
q=exp(-alpha gamma^2/(72 A)).
```

Applying (2) conditionally on every original input and tag and then
averaging gives

```text
nu(E_gamma)>=(1-q)rho_P(B_gamma).                           (6)
```

Unlike a raw-link tube, B_gamma is a predictor-instability event.
Equation (6) does not bound its probability without additional
information about the evolved output law.

The needed density cost is a symmetric one. Write the normalized
output density as `f(V)=exp(-beta S(V)+ell(V))`, absorbing its
normalizing constant into ell. If, on E_gamma,

```text
d_sym(V)=ell(V)-[ell(T_t V)+ell(T_(-t) V)]/2 <= d,           (7)
```

then the exact identity

```text
f(V) exp(beta G(V))
 =exp(d_sym(V)) sqrt(f(T_t V)f(T_(-t) V))
```

and Haar preservation give, by Cauchy--Schwarz,

```text
nu(E_gamma)<=exp(-beta gamma+d),
rho_P(B_gamma)<=min(1,exp(-beta gamma+d)/(1-q)).             (8)
```

Only the average in (7) needs control; two separate one-sided residual
cost bounds would be sufficient but are not necessary.

There is an exact posterior formula for this new cost. Keep all
original latent inputs and tags in X and let `V_s=T_s V`. With
`F(s)=log f(V_s)` and posterior expectation and variance at V_s,
differentiating the original noise mixture gives

```text
F''(s)
 =-alpha E_(X|V_s) sum_e |a_e|^2 <V_s,e,P_e(X)>
   +alpha^2 Var_(X|V_s)(sum_e <a_e V_s,e,P_e(X)>),
d_sym(V)
 =beta G(V)-(1/2) integral_(-t)^t (t-|s|)F''(s) ds.         (9)
```

The second derivative of each link is `-|a_e|^2 V_s,e`;
differentiating the log of the mixture supplies the posterior variance.
Compactness and the bounded finite-link noise derivatives justify
these differentiations for any original latent probability law. The
variance term in (9) is nonnegative and can offset the radial term.
No quantitative offset has been proved for the selected family.

The fixed-frame qualification is essential. For each **fixed** vertex
gauge transformation h, conjugating a at each source vertex gives a
conjugated event with the same estimates around h.U_N; bare Wilson
gauge invariance preserves (4). However, the event depends on h.
Neither a union over all local gauges nor choosing h from the noisy
output is justified by this argument. Such a choice could destroy the
Haar change-of-variables estimate. In particular, (5) is not asserted
for the gauge average of the fixed-center noise law. The earlier tree
maps cannot be substituted in (1) without a new coefficient bound.

The [symmetric-escape diagnostic](../../scripts/probe_yang_mills_symmetric_escape.py)
and [record](../../data/yang_mills_symmetric_escape_diagnostic.json) check
the exact full-volume means and variances using multiaffine face
tensors, independently compare those tensors with the original
second-moment cubature, check the martingale coefficient budget, and
check the log-mixture curvature identity on finite comparison mixtures.
The latter are not selected predictor laws. The cubature is exact
through second moments, not for exponential integrals. The universal
MGF bound is the analytic martingale argument above.

This advances the fluctuation problem to a volume-uniform fixed-frame
event. Closing (7) or (9) for the actual evolved law, together with a
valid treatment of local gauge selection and the full retained-background
class, is still required. No physical-time exponential decay or mass
gap has been established.

### Gauge-invariant two-sided escape and a fixed anchor

The gauge-selection problem in the preceding action-gain estimate can
be handled by an exact conditional Haar transport. A single fixed link
supplies a color axis; averaging the remaining color angle removes the
choice of a frame. The resulting Wilson probability bound has no
orientation-covering factor. This does not yet prove that the event is
typical under noisy flux predictions or control its evolved-law cost.
All new universal statements below are analytic, not Lean endpoints.

Keep the previous rooted coordinate tree and its frame h_U, and put
`q(U)_e=h_U(x)U_e h_U(y)^(-1)`. Its tree links equal one. For a fixed
wide tangent a, let `M_s,e=exp(s a_e)` and let h_s be the tree frame
of M_s alone. Define on the remaining coordinates

```text
F_s^a(q)_e=L_s,e q_e B_s,e,
L_s,e=h_s(x)M_s,e,           B_s,e=h_s(y)^(-1).              (1)
```

The tree coordinates still equal one, since on a tree edge
`h_s(y)=h_s(x)M_s,e`. Equation (1) is exactly `q(T_s q)`, where
T_s is the previous physical left rotation. Consequently
`S(F_s^a(q))=S(T_s q)` for every rooted q, not just the flux template.
Conditional on the original tree, all other coordinates undergo fixed
left and right Haar rotations. Lift (1) back by h_U to obtain R_s^a,
keeping the original tree links unchanged. This is a bijection preserving
the full original Haar prior. Its inverse uses L_s^(-1) and B_s^(-1);
in general **R_(-s)^a is not that inverse**. Both signs separately
preserve Haar, which is what the probability argument requires.

Choose the single off-tree anchor

```text
e_*=(x=e_0, direction 1),       z=q(U)_(e_*).                (2)
```

The tree depths of its two endpoints are one and two. In (1) its
motion is therefore bounded, uniformly in every rooted field q, by

```text
|F_s^a(q)_(e_*)-z| <=(1+1+2)|s|=4|s|.                     (3)
```

Define the anchored map by (1) on every other off-tree link and by
the identity on e_*. It fixes both the tree and the anchor. Conditional
on these variables it is again a product of fixed left-right rotations,
with the explicit inverse on those remaining coordinates. Thus it
preserves Haar even when the tangent orientation is chosen from z.

Here is the orientation choice as a probability law, avoiding a global
continuous choice of color frame. If z is noncentral, put
`n=Im(z)/|Im(z)|`. Let sigma_z be the uniform probability on

```text
{c in SU2 : c k c^(-1)=n}.
```

One realization is `c=c_0(n) exp(k phi)`, with uniform phi in [0,2pi).
The Borel section c_0 is the normalization of `1-nk`, except at n=-k,
where c_0=i works. The resulting probability does not depend on the
section. At z=1 or -1 define sigma_z to be full probability Haar on
SU2. No central-anchor event is discarded. For every d in SU2,

```text
sigma_(d z d^(-1)) = (c -> d c)_* sigma_z.                  (4)
```

For each c let `a^c=c a c^(-1)` and let Rhat_s^c be the anchored
map just constructed. With t=1/(4N), define

```text
Ghat_c(U)=S(U)-[S(Rhat_t^c U)+S(Rhat_(-t)^c U)]/2,
Ghat(U)=integral Ghat_c(U) d sigma_(q(U)_(e_*))(c).          (5)
```

Under any local vertex gauge h, q(U) changes only by conjugation
by h(0). Equation (4) and covariance of (1) show that Ghat is a
gauge-invariant Borel function. The conditional rotations used in the
proof always keep z fixed, so their orientation probabilities remain
the same after transport. There is no union over local gauges or
configuration-dependent Jacobian left to pay.

For the original bare Wilson law, conditioning on the tree and anchor
gives `E exp(beta g_+^c)=E exp(beta g_-^c)=1` for each fixed c.
First average the two signs, then the color angle, using Jensen (or
Cauchy--Schwarz for the signs). Integrating the conditional identities
proves

```text
E_Wilson exp(beta Ghat)<=1,
mu_beta{Ghat>=gamma}<=exp(-beta gamma),      beta,gamma>0.    (6)
```

The bound has no power of N or gamma in front of the exponential.

The event retains the whole deterministic flux gauge orbit. At U_N
the anchor is `u(2pi/N^2)`, so its axis is k. Every c in sigma_z
commutes with U_N and rotates the charged escape by a symmetry of
that background. The unanchored gain is at least 11/96 for each such c.
Freezing one link changes at most six plaquettes; action is Lipschitz
with constant six in that link's quaternion chord. By (3), at either
endpoint the change is at most 6/N. Hence

```text
Ghat(U)>=11/96-6/N>=11/192
          for every U in O_N and even N>=128.               (7)
```

The estimate is about the event (5), not about a prescribed raw-link
orbit tube. Its value in the presence of typical noise still requires
the conditional mean described next.

For the actual original blocking law, condition on X (all input and
tag variables with their actual weights), the output tree V_T, and
the output anchor V_(e_*). Write h=h_(V_T) and z=q(V)_(e_*). Define
a conditional center Q by

```text
Q_e=h(x)P_e(X)h(y)^(-1)        on free, non-anchor links,
Q_e=1                         on the tree,
Q_(e_*)=z.                                                    (8)
```

The remaining rooted links are independent original central noises
about these free centers, because conditioning has fixed their left
and right gauges but none of those noise variables. In particular,
the tree and anchor noises must **not** be reintegrated as independent
ones in (8). Let k_p be the number of free links in face p, possibly
zero. If Ghat_(c,p) is the real face contribution in (5), then the exact
conditional mean is

```text
mu(X,V_T,V_(e_*))
 = integral sum_p A(alpha)^(k_p) Ghat_(c,p)(Q) d sigma_z(c).
                                                               (9)
```

This is multiaffine noise averaging over exactly the free links.
It is generally different from `A^4 Ghat(P)`.

There is a volume-uniform conditional concentration bound as well:

```text
E[exp(lambda[Ghat(V)-mu]) | X,V_T,V_(e_*)]
 <=exp(37 A(alpha) lambda^2/(2alpha)),       lambda in R.    (10)
```

To check the new constant, undo the fixed gauge h_s in (1). Every
unanchored physical link is still `exp(s a_e)q_e`; the anchor instead
is `h_s(x)^(-1)z h_s(y)`. The latter contains just three unit
exponentials, since its endpoint depths are one and two. Thus a face
not touching the anchor retains the coefficient bound 8t^2 from the
previous section. A face touching it has at most six exponentials,
so its second derivative is bounded by 36 and its symmetric-difference
coefficient by 18t^2. The bound applies to any remaining noise tested
against a unit quaternion. Averaging c preserves these coefficient
bounds because sigma_z is fixed under the present conditioning.

There are at most six affected faces. Cauchy--Schwarz over the at most
six incident faces of each free edge therefore gives the deterministic
Doob coefficient budget

```text
sum_(free e) |c_e|^2
 <=24[(6N^4-6)(8t^2)^2+6(18t^2)^2]
 =36+585/(4N^4)<=37,                         N>=4.          (11)
```

Apply the exact centered quaternion noise MGF with proxy A/alpha at
each reveal to get (10). Neither independent plaquettes nor Gaussian
noise is assumed. The physical flux and escape results here use even
N>=8, and (7) uses N>=128.

Let Pi be the actual joint law of X, V_T, V_(e_*), including the
original input, site tags, bond tags, and the integrated noises just
conditioned upon. For gamma,u>0 set

```text
B_(gamma,u)={mu>=gamma+u},
q_u=exp(-alpha u^2/(74 A(alpha))).
```

Conditional Chernoff and then original-law averaging give

```text
nu{Ghat>=gamma}>=(1-q_u) Pi(B_(gamma,u)).                    (12)
```

This is a gauge-compatible reduction with the actual tree/anchor law
retained. It does not assume that the random alignment mean mu is
positive or that the predictor preimage already has small probability.

For transfer to the evolved law, write `f=exp(-beta S+ell)` and define
the averaged anchored residual cost

```text
dhat(U)=integral [ell(U)
       -(ell(Rhat_t^c U)+ell(Rhat_(-t)^c U))/2] d sigma_z(c).
```

Jensen applied to the geometric mean of the transported densities,
followed by conditional Haar preservation with z fixed, proves

```text
E_nu exp(beta Ghat-dhat)<=1.
```

Consequently, if `dhat<=d` on `{Ghat>=gamma}`, then

```text
nu{Ghat>=gamma}<=exp(-beta gamma+d),
Pi(B_(gamma,u))<=min(1,exp(-beta gamma+d)/(1-q_u)).           (13)
```

Only the phase-averaged cost is required. A uniform bound for every
color angle is sufficient but stronger than necessary.

Freezing the anchor adds a controlled cost to the earlier posterior
problem. The original noise mixture has the exact one-link bound
`|log f(V)-log f(W)|<=alpha |V_(e_*)-W_(e_*)|` when the other links
agree. This follows by bounding each component likelihood ratio and
then averaging with the unchanged latent law. The Wilson action adds
at most six times that chord. By (3), if dbar is the phase average of
the **unanchored** rooted residual costs at this same initial z, then

```text
dhat(U)<=dbar(U)+(alpha+6beta)/N.                            (14)
```

This is uniform in the input law and U. The unanchored average in
(14) is used only for this pointwise cost comparison; an adaptive
unanchored map is not being declared measure preserving.

For a gauge-invariant output density, its unanchored rooted cost equals
the physical cost along `V_s=T_s^(a^c) q(U)`, since (1) differs from
that path only by a gauge transformation. Thus dbar is precisely the
phase average of the posterior-curvature expression in the preceding
section:

```text
F_c''(s)
 =-alpha E_(X|V_s) sum_e |a_e^c|^2 <V_s,e,P_e(X)>
   +alpha^2 Var_(X|V_s)(sum_e <a_e^c V_s,e,P_e(X)>).
                                                               (15)
```

The large derivatives of long tree frames do not enter (15): gauge
invariance removes them before differentiation. Such invariance of
the actual push is proved in the pinned `YM/Next/MULTISOURCE/GradeHelp.lean`
(`push_gauge` and, conditional on Selected, `path_gauge`), using the
original kernel covariance and original Haar prior. It is not an
additional assumption that an evolved law is Wilson. Under the same
conditional calendar bounds checked above, alpha and beta are O(log D_m)
while N>=4D_m. Hence the surcharge in (14) tends to zero uniformly over
physical periods and finer starting depths. No selected history is
constructed by this observation.

For completeness, an unanchored alternative is to maximize the rooted
gain over all global colors. Its color Lipschitz bound is
`|G_(a^c)(q)-G_(a^d)(q)|<=12N^2|c-d|`: in each face, sign averaging
leaves only the six two-insertion terms and the four-insertion term,
whose differences sum to at most `(24t^2+8t^4)|c-d|`.
A delta-net on S^3 has at most `96 delta^(-3)` points for delta<=1;
disjoint delta/2 caps each have Haar mass at least delta^3/96.
Taking delta=gamma/(24N^2), fixed-map transport and a union bound give
`min(1,1327104 N^6 gamma^(-3) exp(-beta gamma/2))` for 0<gamma<=1.
The fixed-anchor probability (6) avoids this entropy factor by averaging
an orientation law that is unchanged by each transport.

The [rooted-escape diagnostic](../../scripts/probe_yang_mills_rooted_escape.py)
and [record](../../data/yang_mills_rooted_escape_diagnostic.json) check
the two-sided maps, explicit inverses, conditional Haar rotations,
local-gauge covariance, anchor motion, phase averages, and conditional
noise means including faces with zero free noises. For noncentral
anchors the color integrand is a trigonometric polynomial with Fourier
frequencies at most 16 in phi: each of at most eight conjugated matrix
factors contributes frequencies 0,+2,-2. Thus equally spaced rules
with 17 or more points integrate these face polynomials exactly;
the diagnostic compares 17 and 32 points with a shifted origin.
This does not make either phase or noise cubature exact for exponentials.

The remaining limitations are substantive. Original output-tree and
anchor values change the conditional center and mean in (8)-(9).
Deterministic alignment examples are evaluated in the diagnostic;
their probabilities under the actual law are not estimated. The
fixed-frame typical-noise theorem cannot simply be assigned to Ghat.
The event and transport now handle local gauge freedom, but controlling
the actual alignment mean and the phase-averaged posterior response
(15), or otherwise proving the cost bound in (13), remains open.
Exponential decay in physical time and the mass gap remain unproved.

### Local color information is insufficient for noisy flux alignment

The anchor makes the preceding action-gain event gauge invariant, but it
does not automatically align the deformation with a noisy prediction.
There is a quantitative information obstruction to recovering the flux's
color direction from a small neighborhood. The following statements use
the original central SU2 noise, not a Gaussian replacement. They are
analytic results; no new Lean endpoints are asserted in this section.

Fix the actual unit-flux predictor `P=U_N`, put `theta=2pi/N^2`, and write
`u(theta)=cos(theta)+k sin(theta)` for its fixed imaginary unit k. The
[exact prediction calculation](#exact-constant-flux-transport-by-the-original-predictor)
already identifies this output from a fine unit-flux input on the strict
minimizing branches, for every original tag. Thus this is an attained
original-kernel conditional case. It is not a claim that such inputs have
appreciable probability under the selected evolving law. Let

```text
k_alpha(eta)=exp(alpha Re(eta))/h(alpha),
A(alpha)=I_2(alpha)/I_1(alpha),               alpha>0.
```

Here each link has an independent original noise with density k_alpha
relative to probability Haar. For centers P,Q in SU2, the exact divergence
of their translated noise laws is

```text
KL(k_P || k_Q)=alpha A(alpha)[1-<P,Q>]
             =alpha A(alpha)|P-Q|^2/2.                    (1)
```

Indeed the normalizers cancel in the log likelihood ratio and
`E_(k_P) V=A(alpha)P`. We use total variation
`TV(mu,nu)=sup_B |mu(B)-nu(B)|`, so Pinsker reads `TV^2<=KL/2`.
Relative entropy contracts under observation and under a common
randomized postprocessing. These are the standard information inequalities;
background on the same spherical exponential-family divergences is in
[Kitagawa and Rowley](https://arxiv.org/abs/2202.05192), and on data
processing in [Polyanskiy's notes](https://people.lids.mit.edu/yp/homepage/data/LN_sdpi3.pdf).
The bounds below follow directly from (1) and these inequalities.

For the preceding coordinate tree the single anchor is exactly the root
plaquette:

```text
z=q(V)_(e_*)=V_0(0)V_1(e_0)V_0(e_1)^(-1)V_1(0)^(-1).
```

Centrality, inversion invariance, and independence of the four original
noises give the exact distributional identity

```text
z =_law eta_1 eta_2 eta_3 eta_4 u(theta).
```

For the flat predictor the corresponding z_0 is the same product without
u(theta). Multiplication by the first three noises is a common channel.
Apply (1) just to `eta_4 u(theta)` versus eta_4, then data processing and
Pinsker. Under the flat law the imaginary axis of z_0 is uniform on S^2,
by conjugation invariance. Both quaternion laws have densities, so the
central points have probability zero; a uniform randomized axis there
also gives an everywhere-defined covariant probability kernel. Therefore

```text
TV(Law(Im(z)/|Im(z)|),Uniform(S^2))
 <=epsilon_anchor
 :=min(1,sqrt(alpha A(alpha)) sin(pi/N^2))
 <=min(1,pi sqrt(alpha)/N^2).                               (2)
```

For a directed chord cap of radius 0<=r<=2 about k, the uniform axis
probability is r^2/4. Its actual probability differs from this by at most
epsilon_anchor. In particular,

```text
|E(n(z).k)^2-1/3|<=epsilon_anchor,
|E n(z).k|<=2epsilon_anchor.                                (3)
```

The squared alignment also handles an unoriented color line. A cap about
one directed axis must not be confused with the union of the caps about
k and -k. At logarithmic coupling the anchor axis approaches uniformity,
even though the noiseless anchor has exactly the desired direction.

The same issue applies to every local covariant axis algorithm. Let
`B_R={-R,...,R}^4`, with `R>=1` and `2R+1<N`, embedded about the root
in the torus, and let E_R be all its internal positive edges. Consider a
measurable, possibly randomized unit-axis estimator using only V on E_R.
Require covariance under local vertex gauges: its axis rotates by the
root gauge value and is unchanged by gauges equal to one at the root.
Additional randomness, or tags computed solely from these observed links,
is allowed through the same covariant probability kernel. A supplied
latent-input axis or information from outside the box is not covered.

A based gauge sends the periodic unit-flux centers in this box to the
symmetric-gauge centers

```text
P_0(x)=u(-theta x_1/2),   P_1(x)=u(theta x_0/2),
P_2(x)=P_3(x)=1.                                           (4)
```

For clarity, on the integer lift of the box the gauge angle is
`theta[x_0 x_1/2-N floor(x_0/N)x_1]`, using the original periodic
Landau convention. It vanishes at the root. Substitution checks (4)
also on the negative-coordinate seams, modulo 2pi; injectivity of this
box lets the gauge extend to the rest of the torus. Covariance of the
original kernel preserves its independent central noise form, and root
covariance leaves the estimator's axis unchanged by this based gauge.

Compare this product law to independent original noises about identity
on E_R. Count the direction-0 and direction-1 edges in (4). Their exact
squared center chord sum and an upper bound are

```text
B_R(theta)=16R(2R+1)^2 sum_(j=-R)^R sin^2(theta j/4)
          <=theta^2 C_R,
C_R=R^2(R+1)(2R+1)^3/3 <=18R^6.                            (5)
```

For each transverse coordinate j there are `2R(2R+1)^2` edges in each
of these two directions, and each contributes `4sin^2(theta j/4)`.
Using `sum j^2=R(R+1)(2R+1)/3` proves the first inequality in (5).
Product additivity of (1) gives the exact KL divergence

```text
D_R=alpha A(alpha) B_R(theta)/2
   <=alpha A(alpha) theta^2 C_R/2.                          (6)
```

The flat reference product law is invariant under every constant color
conjugation. The marginal of any covariant unit-axis kernel under it is
therefore uniform on S^2. Data processing and Pinsker now imply

```text
TV(Law(n_hat),Uniform(S^2))
 <=min(1,sqrt(D_R/2))
 <=min(1,pi sqrt(alpha A(alpha) C_R)/N^2)
 <=min(1,3sqrt(2)pi sqrt(alpha) R^3/N^2).                    (7)
```

This holds for the exact nonlinear noise and every such local algorithm.
In particular a desired squared alignment `E(n_hat.k)^2>=m>1/3`
requires

```text
R >=[(m-1/3)/(3sqrt(2)pi)]^(1/3) N^(2/3) alpha^(-1/6).      (8)
```

This is necessary, not sufficient. More generally
`alpha R^6/N^4 ->0` forces these axis marginals to approach uniformity.
Under the earlier conditional calendar bounds `alpha=O(log D)` and
`N>=4D`, any matching-scale observation radius `R=D^(o(1))` meets this
condition uniformly over periods. This includes radii assembled from a
fixed number of polynomial factors in gentle block scales and the
step-slow finite cutoffs when they have this matching-scale size. It
does not include the full output, infinite path tails, or arbitrary
global conditioning, and it does not construct a Selected history.

There is a related posterior statement for a precisely specified
comparison experiment. Choose the true axis n uniformly on S^2, put
it in place of k in the symmetric-gauge centers (4), and observe their
original independent noisy links Y. Each component has KL D_R to the
same flat reference Q_0. The entropy chain rule gives

```text
D_R=I(n;Y)+KL(Law(Y)||Q_0),       I(n;Y)<=D_R.              (9)
```

For the posterior mean `b(Y)=E[n|Y]`, choose the test direction along
b(Y) in the posterior-to-prior Pinsker inequality. Its prior mean is
zero, so `|b(Y)|^2<=2 KL(Law(n|Y)||Uniform(S^2))`. Consequently, for
each fixed unit vector v,

```text
E|b(Y)|^2<=2D_R,
E Var(n.v|Y)>=1/3-2D_R.                                    (10)
```

Any unit-axis estimator, without an equivariance requirement in this
uniform-prior experiment, also satisfies
`E(n.n_hat(Y))^2<=1/3+sqrt(D_R/2)`: the posterior expectation of the
bounded function `(n.n_hat(Y))^2` differs from its uniform expectation
by at most posterior TV, then average and use Jensen. The same bounds
apply to local root-covariant statistics of the periodic experiment,
since each based gauge leaves those statistics unchanged. They are
**comparison-family** posterior bounds, not estimates for the actual
selected-input posterior in the preceding density-curvature formula.
The parameter-dependent based gauges are not being used as a
parameter-independent equivalence of the entire raw-data experiment.

The [diagnostic](../../scripts/probe_yang_mills_local_axis_information.py)
and [record](../../data/yang_mills_local_axis_information_diagnostic.json)
check the seam gauges, edge counts, product KL budgets, exact original
noise character coefficients, single-anchor axis integrals, a finite
isotropic comparison-prior entropy identity, and radius/calendar budgets.
There are 158 cases. For the four-noise quaternion law the diagnostic uses

```text
k_alpha^{*4}(q)=sum_(l>=0) (l+1)[I_(l+1)(alpha)/I_1(alpha)]^4 U_l(Re q),
```

where U_l is the SU2 character (the second-kind Chebyshev polynomial).
The positive Bessel series bounds its truncation tail; increasing the
two quadrature orders from 96 to 128 changes reported axis statistics
by less than 8e-16. This is a numerical consistency check, not an
interval quadrature certificate or a replacement for the analytic
inequalities. The finite six-axis prior in the diagnostic is explicitly
a comparison test, not the continuous-prior theorem's proof or the
selected prediction prior.

The new bound excludes assuming that a single plaquette or another small
local covariant estimator reliably identifies the noisy unit-flux color
axis. It does **not** show that the full anchored gain Ghat is typically
negative or small: that quantity also depends on the entire observed
field and its correlations with the anchor. It does not bound flux
probabilities under the selected family, give the global posterior cost,
or refute a mass gap. The remaining attack needs an actual-law alignment
or suppression estimate, or control using genuinely larger observations;
replacing the anchor by another small local axis alone cannot supply
reliable color recovery in the regime of (7).

### Global Laplacian axes and the original-noise first variation

A global observation can evade the preceding local information bound.
One concrete choice is the lowest mode of the adjoint covariant lattice
Laplacian. This is the established [Laplacian Abelian projection](https://arxiv.org/abs/hep-lat/9608041)
idea, related to [Vink and Wiese's Laplacian gauge](https://arxiv.org/abs/hep-lat/9206006).
Here the task is to quantify its stability under the original RG noise
about the attained unit-flux predictor, rather than to assume that gauge
fixing supplies a stable direction. The following exact first-variation
calculation reveals both useful cancellation and a logarithmic limitation.
It does not establish recovery by the full nonlinear eigenvector or a mass
gap. All new universal statements in this section are analytic, not Lean.

Let N>=4 be even, v=N^4, and P=U_N, with fixed color direction k and
theta=2pi/N^2 as above. For a link field V, let R_e=Ad(V_e) act on R^3.
The positive operator on site fields is

```text
(L_V f)(x)=sum_(mu=0)^3 [2f(x)-R_(x,mu)f(x+e_mu)
                            -R_(x-e_mu,mu)^T f(x-e_mu)],
<f,L_V f>=sum_(e=(x,y)) |f(x)-R_e f(y)|^2.                 (1)
```

Under a local gauge h, this operator is conjugated by the orthogonal
block matrix `f(x)->Ad(h(x))f(x)`. A simple lowest eigenspace therefore
defines a covariant line wherever its site value is nonzero. An oriented
axis requires a sign convention or symmetric random sign. Degenerate
eigenvalues and zero site values must be handled separately; neither is
excluded uniformly for random fields by the calculation below.

At P, the constant field `phi(x)=k/sqrt(v)` spans the kernel. Its
neutral sector is the ordinary scalar Laplacian L_0; the perpendicular
sector is a complex magnetic Laplacian L_B, with link phases twice the
quaternion phases. The full real charged sector has two copies of the
complex spectrum. The following elementary gap will suffice:

```text
L_B >=2/N^2,       L_0 on constants-perp >=16/N^2.           (2)
```

For the first inequality, follow the square loop of side R=N/2 in
directions 0,1 from every site. Its charged holonomy is
`exp(2i theta R^2)=-1`, including torus seams. Telescoping along its
4R edges and Cauchy--Schwarz give `4|f(x)|^2<=4R sum_loop |D_P f|^2`.
On summing x, each stored edge in either direction occurs 2R times.
Thus `4||f||^2<=8R^2 <f,L_B f>`, proving (2). The neutral estimate
is `4sin^2(pi/N)>=16/N^2`. This also proves simplicity of the mean
operator's lowest eigenvalue used below.

Keep every original independent noise `eta=(r,z)` with density
`exp(alpha r)/h(alpha)`, and put V_e=eta_e P_e. Define

```text
A=I_2(alpha)/I_1(alpha),
c=I_3(alpha)/I_1(alpha)=1-4A/alpha>0.
```

The original moments give `E Ad(eta)=c I`, and hence the **exact** mean
operator is

```text
M=E L_V=c L_P+8(1-c)I.                                    (3)
```

The noise-induced scalar shift in (3) does not change its eigenvectors.
Set W=L_V-M and consider the interpolation `L(rho)=M+rho W`. For each
finite lattice and noise realization there is a differentiable normalized
lowest eigenvector psi(rho) near rho=0, with psi(0)=phi and
`<phi,psi(rho)> >0`. Differentiating the eigenvalue equation and using
normalization proves

```text
w:=psi'(0)=-(1/c)G W phi,       G=L_P^dagger.                (4)
```

This is a derivative with respect to the artificial interpolation rho
at zero. No approximation of the original noise by Gaussian noise has
been made; (4) is not asserted to approximate psi(1) uniformly.

The covariance of its source has a useful exact structure. Write the
antisymmetric and centered symmetric parts of `Ad(eta)k-c k` as

```text
t=2r(z cross k),
s=2[z(z.k)-|z|^2 k]+(1-c)k,
Ad(eta)k-c k=t+s,       Ad(eta)^T k-c k=-t+s.                (5)
```

Both have mean zero and their cross covariance vanishes by parity in z.
Differentiating the radial partition function, or integrating its
positive Bessel series, gives

```text
E z_i^2=A/alpha,
E z_i^2 z_j^2=c/alpha^2          for i!=j,
E z_i^4=3c/alpha^2,
E r^2 z_i^2=A/alpha-5c/alpha^2.
```

Consequently their per-component variances are

```text
sigma_t^2=4(A/alpha-5c/alpha^2)      in the two charged directions,
sigma_s^2=4c/alpha^2                in the two charged directions,
sigma_z^2=16(2c-A^2)/alpha^2        in the neutral direction. (6)
```

For a stored edge e=(x,y), its contribution to sqrt(v) W phi is
`-(t_e+s_e)` at x and `Ad(P_e)^T(t_e-s_e)` at y. Thus t enters
through the covariant difference incidence, whereas s enters through
the covariant **sum** incidence. The two incidence products are L_P
and `16I-L_P`, respectively. If P_perp and P_parallel are the color
projections, independence between original link noises proves

```text
Cov(W phi)=(1/v)[sigma_t^2 P_perp L_P
                +(sigma_s^2 P_perp+sigma_z^2 P_parallel)(16I-L_P)].
                                                               (7)
```

Let T_1(B)=Tr L_B^(-1), T_2(B)=Tr L_B^(-2), with complex traces,
and let T_j(0) be the corresponding neutral traces with its zero mode
removed. Equations (4)-(7) give the exact all-period identity

```text
E||w_perp||^2
 =2/(c^2 v) [sigma_t^2 T_1(B)+sigma_s^2(16T_2(B)-T_1(B))],
E||w_parallel||^2
 =sigma_z^2/(c^2 v) [16T_2(0)-T_1(0)].                    (8)
```

The transverse term is the relevant directional derivative, rather than
just a change in eigenvector magnitude. At rho=0, normalizing the site
value of psi gives `n_x'(0)=sqrt(v) w_perp(x)`. Therefore its spatial
mean squared derivative is exactly `||w_perp||^2`. This is a spatial
average; no unproved translation identity for a particular root is used.

Both traces admit elementary volume bounds. Put

```text
C_h=(1+sqrt(pi)/4)^4,
K_1=1+C_h,
K_2(N)=1/2+2C_h log N+3C_h/4.
```

For either the complex charged sector or the neutral sector with zero
removed,

```text
T_1/v<=K_1,              T_2/v<=K_2(N).                    (9)
```

To verify this, expand the magnetic heat kernel as a sum over lattice
walks. Taking absolute values of their unit phases bounds its trace by
the free heat trace. The normalized one-dimensional free trace is at
most `1/N+sqrt(pi)/(4sqrt(t))`: use
`4sin^2(pi j/N)>=16 dist(j,NZ)^2/N^2` and bound the Gaussian sum
by its integral. The four-dimensional trace is therefore at most
`C_h/t^2` for `1<=t<=N^2`, and at most one for t<=1.
After N^2, (2) bounds it by
`(C_h/N^4)exp[-2(t-N^2)/N^2]`. Integrating these three ranges with
weights 1 and t gives (9).

Inserting (6) in (8) and dropping its negative trace term yields

```text
E||w_perp||^2
 <=[2sigma_t^2 K_1+32sigma_s^2 K_2(N)]/c^2
 <=32K_1/alpha+512K_2(N)/alpha^2,             alpha>=8.     (10)
```

Here c>=1/2, `sigma_t^2<=4/alpha`, and `sigma_s^2<=4/alpha^2`.
Thus the exact first response tends to zero if alpha tends to infinity
and `log N/alpha^2 ->0`; for example alpha=C log N with fixed C>0.
The term of order 1/alpha comes from the difference incidence, which
cancels one inverse Laplacian. The original quadratic noise in the sum
incidence retains two inverse Laplacians and creates the logarithm.
Keeping only the antisymmetric linear-noise contribution would miss it.

The logarithm in this transverse response is real, not just a loose
upper bound. For an explicit lower estimate define

```text
J_N=floor(N/(sqrt(40)pi)),       H_J=sum_(j=1)^J 1/j,
H_0=0.
```

Then

```text
(16T_2(B)-T_1(B))/v >=15 H_(J_N)/(1600 pi^4),
E||w_perp||^2 >=3 H_(J_N)/(40 pi^4 c alpha^2).              (11)
```

Here is a finite-volume proof retaining the periodic flux. Restrict
charged test functions to the box `{1,...,N/2}^4`, extending by zero.
This box avoids the large periodic seam. The only nontrivial charged
links there have angle at most 2pi/N. The elementary inequality
`|a-e^(i b)c|^2<=2|a-c|^2+2|1-e^(i b)|^2 |c|^2` bounds the
compressed magnetic quadratic form by `2L_D+8pi^2/N^2`, with L_D
the ordinary Dirichlet box Laplacian. By the min--max principle its
comparison eigenvalues bound the corresponding lowest torus eigenvalues
from above. The box modes indexed by `p_i=1,...,N/2` have comparison
values at most

```text
8pi^2(|p|^2+1)/N^2 <=40pi^2 j^2/N^2,
                                  j=max_i p_i.
```

For j<=J_N this is at most one. There are
`j^4-(j-1)^4>=j^3` such indices in shell j, so summing
`(16-lambda)/lambda^2>=15/lambda^2` over these comparison modes
gives the first inequality in (11). The trace function is decreasing
on the relevant interval, so min--max justifies this lower trace
comparison despite the ordering of the box modes. Equation (8),
`sigma_s^2=4c/alpha^2`, and positivity of its t term give the second.

For every fixed alpha>0, (11) diverges as the period grows. This
specifically rules out a volume-uniform bound on this transverse
first variation. It does **not** prove that the actual axis error at
rho=1 diverges: squared angular errors are bounded, and the Taylor
expansion may cease to control them. A nonlinear or renormalized
stability argument could have different behavior.

The limit distinction matters for the intended construction. In the
Selected-history bounds above, N=period(p) D_m but alpha has an upper
bound depending on m and independent of p and finer starting depth.
For fixed m the coefficient in (11) is at least
`3/(40pi^4 alpha_max(m)^2)`, since c<=1. Thus the original conditional
unit-flux case has an unbounded first-response budget across p even
though (10) becomes small along a diagonal sequence alpha~log N.
Taking that diagonal limit is not a uniform-in-period estimate. No
assertion about the selected law's probability of these inputs follows.

There is an exact nonlinear target beyond this derivative. Split the
site Hilbert space into phi and its orthogonal complement Q, and write
the block matrix of `L_V-8(1-c)I` as

```text
    [ a   b* ],      a=<phi,W phi>,   b=Q W phi,
    [ b    C ],      C=Q(c L_P+W)Q restricted to Q.
```

Let delta be the actual lowest eigenvalue minus `8(1-c)`. Whenever
`delta<min spectrum(C)`, the lowest normalized eigenvector psi has
nonzero phi component and the Schur equations give

```text
delta=a-<b,(C-delta)^(-1)b>,
B=||(C-delta)^(-1)b||^2,
|<phi,psi>|^2=1/(1+B).                                    (12)
```

Conversely, a real delta below the compressed spectrum satisfying the
first equation yields the lowest eigenvalue and this normalized
eigenvector, by the positive Schur complement. Choose its overall sign
so that `<phi,psi>>0`. For every nonzero site value put
`n_x=psi(x)/|psi(x)|`, with any unit value at a zero. The elementary
inequality `1-(n_x.k)^2<=|sqrt(v)psi(x)-k|^2` also holds at zeros.
Therefore the actual spatial mean axis loss obeys

```text
(1/v)sum_x [1-(n_x.k)^2]
 <=||psi-phi||^2
 =2[1-(1+B)^(-1/2)]<=B.                                  (13)
```

This reduces full nonlinear spatial alignment to a concrete random
resolvent estimate, with its compressed-spectrum condition retained.
Replacing `C-delta` by `c L_P` gives the first response (4), but (11)
shows why that replacement cannot itself supply a uniform period
bound. The next section goes further: a uniform-in-period bound on
the full B is impossible at bounded alpha. This rules out this
coherent-overlap criterion in that regime; it does not settle the
angles of site-normalized eigenvectors or justify an adaptive escape.

The [diagnostic](../../scripts/probe_yang_mills_global_axis_response.py)
and [record](../../data/yang_mills_global_axis_response_diagnostic.json)
contain 86 checks: sector spectra and heat/trace bounds, exact original
noise moments, response budgets, independently assembled edge-source
covariances and eigenvector derivatives, nonlinear Schur identities,
local-gauge covariance, and
36 finite nonlinear eigenvector samples. The sampler uses the exact
original density: `t=1-Re(eta)` is generated from Gamma(3/2,1/alpha)
with acceptance `sqrt(1-t/2)` on 0<=t<=2, followed by a uniform S^2
direction. Floating-point sampling and eigensolving are diagnostics,
not interval certificates or distributional recovery proofs.

On the sampled N=4,6,8,10 lattices at the recorded couplings, spatial
mean squared axis alignment ranged from about 0.888 to 0.981. These
conditional samples do not overcome (11) or establish typicality
under Wilson or the selected family. The following nonlinear result
shows why their coherent overlap cannot persist uniformly in period.
Using site-normalized directions or a different spectral filter would
require new estimates and a valid output-dependent transport cost;
the fixed-anchor Haar identity does not automatically transfer.
The actual evolved posterior and the mass gap remain unresolved.

### Rare flat boxes and a nonlinear lowest-mode obstruction

The preceding Schur criterion cannot be bounded uniformly in volume at
fixed noise strength. This follows from the full original noise law,
without a perturbation expansion. Rare nearly flat boxes produce small
eigenvalues, while local noncommuting holonomies force their eigenvectors
to concentrate on a small fraction of sites. The conclusion concerns the
**auxiliary covariant configuration Laplacian L_V**, not the physical
Hamiltonian or its mass gap. Numerical localization of covariant
Laplacian modes in other lattice ensembles has been studied by
[Greensite and collaborators](https://arxiv.org/abs/hep-lat/0504008);
the bounds below are direct analytic arguments for the original
conditional RG noise and its mixtures, not an invocation of those data.
They are not new Lean endpoints.

Let N>=4, v=N^4, and `0<alpha<=a_0<infinity`. Conditional on the entire
original input/tag variable X, use its arbitrary prediction P(X) and
the original independent noises `V_e=eta_e P_e(X)`. No restriction on
P or on the distribution of X is imposed. Write

```text
h(alpha)=integral exp(alpha Re eta) dHaar(eta),
M_0=exp(a_0)/h(a_0) <=20(1+a_0)^(3/2).
```

The single-link density, including any translated center, is bounded
below by exp(-2a_0) and above by M_0. For the lower bound use
`h(alpha)<=exp(alpha)`. For the upper bound, `exp(alpha)/h(alpha)`
is increasing because its logarithmic derivative is `1-A(alpha)>=0`.
The displayed polynomial bound follows by integrating h(a_0) over
the chord ball of radius `(1+a_0)^(-1/2)` about identity. This ball
has Haar mass at least its radius cubed divided by 12, and there
`a_0 Re eta>=a_0-1/2`. Thus `M_0<=12sqrt(e)(1+a_0)^(3/2)`.
The ball bound itself follows from the S^3 polar density
`(2/pi)sin^2(theta)` and the chord relation `r=2sin(theta/2)` for r<=1.

First consider two elementary holonomies rooted at each site x:
H_01(x) and H_23(x). Their eight stored links are distinct. Define

```text
K_x=sum_(H=H_01,H_23) (I-Ad(H))^T(I-Ad(H)),
kappa_x=min spectrum(K_x).
```

Telescoping the covariant differences around either four-edge loop
gives `|(I-Ad(H))f(x)|^2<=4 sum_loop |D_V f|^2`. In the sum over
all roots and these two planes, each stored edge occurs in exactly
two loops. Therefore, for every site field f and every configuration,

```text
sum_x kappa_x |f(x)|^2 <=sum_x <f(x),K_x f(x)>
                         <=8 <f,L_V f>.                   (1)
```

All terms are gauge covariant, and kappa_x is gauge invariant.

The small-kappa probability has an exact Haar comparison. Write
`H_j=(r_j,z_j)` and a=|z_1|^2, b=|z_2|^2. Quaternion rotation gives

```text
K=4[(a+b)I-z_1 z_1^T-z_2 z_2^T].
```

For two independent Haar holonomies its least eigenvalue has CDF

```text
Q(delta)=Pr_Haar^2{kappa<=delta}
        =delta/2-delta^2/16                 for 0<=delta<=4,
        =1                                for delta>=4.
In particular Q(delta)<=delta/2 for delta>=0.               (2)
```

Here is a derivation. Put u=delta/4 in [0,1] and align z_1 with the
third axis. The condition kappa>=4u is that the smaller eigenvalue
of the two-vector Gram matrix is at least u. Conditional on a>=u,
write `s=z_2,1^2+z_2,2^2` and `t=z_2,3^2/(1-s)`. For a uniform
point on S^3, s is uniform on [0,1], t has the arcsine law, and they
are independent. The Gram determinant condition is

```text
s >= u(a-u+t)/(a-u+ut).
```

Averaging its uniform-s probability over t gives
`(1-u)sqrt((a-u)/a)`. The Haar density of a is
`(2/pi)sqrt(a)/sqrt(1-a)`. Its integral over a in [u,1] is
`(1-u)^2`, proving (2). Degenerate endpoints have Haar probability zero.

Conditional on any original P, each of the two holonomies has a density
at most M_0 against Haar: multiplication, deterministic translations,
and inversion do not increase the supremum of an independent factor's
density. The two loops use disjoint noises, so their joint density is
at most M_0^2. Thus, even after the original latent/tag mixture,

```text
E b_delta <=min(1,M_0^2 Q(delta))<=M_0^2 delta/2,
b_delta=(1/v)#{x:kappa_x<=delta}.                           (3)
```

Independence between different sites is not needed in (3).

This already gives a uniform bound on low-energy coherence. For a
unit site field f define its L1 participation fraction by

```text
Z(f)=(sum_x |f(x)|)^2/v,                  0<=Z(f)<=1.
```

If `<f,L_V f><=epsilon`, (1) puts at most `8epsilon/delta`
of its squared norm on sites with kappa_x>delta. Cauchy--Schwarz on
that set and its complement then gives, simultaneously for all such f,

```text
sqrt(Z(f))<=sqrt(b_delta)+sqrt(8epsilon/delta),
Z(f)<=2b_delta+16epsilon/delta.                             (4)
```

Let Z_epsilon be the supremum of Z over unit vectors in the spectral
subspace `[0,epsilon]` of L_V, taking zero when the subspace is empty.
This finite-dimensional spectral quantity is measurable and (4)
handles all multiplicities. Average (4), use (3), and choose
`delta=4sqrt(epsilon)/M_0` to obtain

```text
E Z_epsilon <=min(1,8 M_0 sqrt(epsilon)).                   (5)
```

The same inequality bounds the supremum over all unit vectors with
Rayleigh quotient at most epsilon. For epsilon=0 the result follows
by taking delta down to zero. In particular, (5) is not merely a
bound for a preferred eigenvector selection.

There is also a bound on the number of such modes. If Pi_epsilon is
their spectral projection and r its rank, trace (1) against it.
Each bad site has only three color coordinates, so

```text
delta(r-3v b_delta)<=8epsilon r.
```

Choosing delta=16epsilon and using (3) proves

```text
E rank(Pi_epsilon)/v <=min(3,48 M_0^2 epsilon).              (6)
```

This controls the expected fraction of auxiliary spectral directions
below a small cutoff. It does not bound the effect of removing them
on the physical theory or establish a positive spectral gap.

To connect (5) to the actual lowest modes, pack cubes of L sites per
axis, with a one-site guard between neighboring supports. Assume
L>=2 and N>=2(L+1). There are

```text
J=floor(N/(L+1))^4
```

such cubes. In one cube require every internal stored link to be
within quaternion chord 1/(L+1) of identity. The number of these
links is exactly `e_L=4(L-1)L^3`, so conditional independence and
the density lower bound give success probability at least

```text
p_L=[exp(-2a_0)/(12(L+1)^3)]^(e_L)>0.                     (7)
```

These events are independent between guarded cubes conditional on
the original X. They need not be independent after mixing X.

For each successful cube take its normalized scalar Dirichlet sine
mode, multiply by a fixed unit color vector, and extend by zero.
Only the internal links affect its comparison with the free energy;
boundary terms with one zero endpoint are independent of link rotations.
Since `||I-Ad(V_e)||<=2|I-V_e|`, the quadratic-form estimate
`|a-Rb|^2<=2|a-b|^2+2||(I-R)b||^2` gives

```text
Rayleigh quotient <=2[16sin^2(pi/(2(L+1)))]+32/(L+1)^2
                  <=Lambda_L,
Lambda_L=(8pi^2+32)/(L+1)^2.                               (8)
```

The guard sites ensure that different trial supports have no joining
edges. They are orthogonal for both norm and quadratic form. Therefore
S successful cubes give at least S eigenvalues at most Lambda_L,
by the min--max principle. If lambda_k is the kth eigenvalue, counted
with multiplicity, and tau=1-exp(-1), then

```text
Pr{lambda_k>Lambda_L}
 <=min(1,exp(k-tau J p_L)).                                (9)
```

Indeed `E[exp(-S)|X]<=exp(-tau J p_L)` and Markov bounds S<k.
All constants are uniform in X, so averaging retains (9) for every
original prediction distribution, with every original tag weight.
For each fixed k, first choosing L large and then N large proves
`lambda_k ->0` in probability. This is an actual nonlinear auxiliary
spectral statement at bounded alpha.

The rare boxes even give a positive expected spectral density below
every positive threshold: if Lambda_L<=epsilon, then

```text
E rank(Pi_epsilon)/v >=J p_L/v
                      >=p_L/[16(L+1)^4]>0.                (10)
```

Equations (6) and (10) describe a sparse but nonempty low spectral
tail in expectation, not an empty interval above zero.

Let F_k be the entire spectral subspace `[0,lambda_k]`, including
any degeneracy at lambda_k, and Z_k the supremum of Z on its unit
sphere. On the event in (9)'s complement, F_k is contained in the
Lambda_L subspace. Use (4) before averaging so no conditioning on
that event changes the bad-site law. Optimizing delta as in (5) gives

```text
E Z_k <=min(1,8 M_0 sqrt(Lambda_L)
                 +min(1,exp(k-tau J p_L))).                (11)
```

For every fixed a_0 and k the right side can be made arbitrarily
small: take L large, then N large. The convergence is uniform over
all original predictors and latent/tag laws with alpha<=a_0.
No assertion that alpha stays bounded along a continuum limit is
needed; the statement applies at each fixed scale as its period grows.

For an explicit sufficient onset and a target 0<zeta<1, replace M_0
by `Mbar=20(1+a_0)^(3/2)`, take

```text
L+1 >=16 Mbar sqrt(8pi^2+32)/zeta,
N >=2(L+1)[(k+log(2/zeta))/(tau p_L)]^(1/4),               (12)
```

and round N upward. Then (11) is at most zeta. This deliberately
conservative onset can be enormous; it is a quantitative existence
bound, not a numerically observed crossover.

The consequence for the proposed coherent frame is direct. Every
unit field with equal site amplitudes has the form
`phi(x)=n(x)/sqrt(v)`, |n(x)|=1, and obeys

```text
|<phi,f>|^2<=Z(f),
||projection_(F_k) phi||^2<=Z_k.                           (13)
```

These inequalities even allow the directions n(x) to depend on V.
Thus every fixed collection of lowest modes loses coherent overlap
with every such extended frame in probability and in mean as N grows.
The usual inverse participation fraction also vanishes, since Holder
gives `1/[v sum_x |f(x)|^4]<=Z(f)` for normalized f. This describes
concentration on a vanishing fraction of sites; it does not prove
exponential localization or a fixed finite localization volume.

For the preceding unit-flux Schur problem, phi=k/sqrt(v). Where its
nondegenerate Schur condition holds, `1/(1+B)=|<phi,psi>|^2<=Z_1`.
For every finite B_*,

```text
Pr{Schur condition holds and B<=B_*}<=(1+B_*) E Z_1 ->0.    (14)
```

Equivalently, assigning B=infinity where that condition fails gives
B tending to infinity in probability. This refutes the proposed
uniform coherent-resolvent bound, rather than merely leaving it
unproved. The Selected-history calendar supplies a finite a_0 at
each fixed level m, uniformly in physical period and starting depth;
conditional on such a history existing, (11)-(14) therefore apply
with those same quantifiers to the original one-step output. No
selected history is constructed by this argument.

There is an essential distinction between coherent overlap and axis
angles. A vector `f(x)=a(x)k` can have very nonuniform positive
amplitude, vanishing coherent overlap, and exactly the same normalized
axis k at every nonzero site. Consequently (11) does not by itself
disprove recovery by site-normalizing localized modes. Such recovery
would need control of their ratios and near-zero amplitudes, and its
use in an adaptive Haar transport would still need a separate proof.

The restriction to lowest modes matters. [Group Synchronization on
Grids](https://arxiv.org/abs/1706.08561) proves recovery of group differences
between distant sites on flat grids of dimension at least three at
sufficiently low noise. The original SU2 noise satisfies its matrix-mean
condition with parameter A(alpha) in the real quaternion multiplication
representation. This does not supply a finite-torus flux-recovery theorem
or a Haar transport by itself. The finite-support construction and endpoint
covariance needed for the flat slices of the unit-flux field are supplied
below. The required adaptive transport cost remains open.

The [diagnostic](../../scripts/probe_yang_mills_rare_mode_obstruction.py)
and [record](../../data/yang_mills_rare_mode_obstruction_diagnostic.json)
check 84 cases: Haar cap and density budgets, the two-holonomy matrix
and CDF, the local operator inequality and its gauge covariance,
guarded Dirichlet trials, finite original-noise eigenmodes, and explicit
onset budgets evaluated logarithmically. Planted boxes are deterministic
checks of (8), not samples of their rare occurrence. The finite noisy
lattices do not demonstrate the asymptotic limit, and the quadrature
and eigensolver checks are not interval or Lean certificates. The
all-volume conclusions are the analytic arguments above. They rule
out this coherent lowest-mode criterion; the evolved-law escape cost,
physical-time exponential decay, and the mass gap remain unresolved.

### Flat-slice path averages recover the noisy unit-flux orbit

There is a constructive alternative to selecting a few lowest auxiliary
Laplacian modes. For the **exact unit-flux gauge orbit**, one can estimate
the root color axis and a frame at each vertex with mean-square error
uniform in the period, tending to zero with the original noise. This is
an analytic result using a published probability theorem, not a Lean
certificate. It does not establish the mass gap or control the original
prediction law away from this orbit.

The input from [Benjamini, Pemantle, and Peres, Section 3 and the proof of
Theorem 1.3](https://arxiv.org/pdf/math/9701227) is a probability law mu on
infinite positive nearest-neighbor paths in Z^3, starting at zero, for
which the number K of shared **vertices** of two independent paths obeys

```text
Pr{K>=k} <= C_EIT rho_0^k,       C_EIT<infinity, 0<rho_0<1.       (1)
```

Although their definition of EIT counts edges, the proof explicitly
establishes the stronger vertex-collision bound used here. Positivity
makes the level of a vertex equal to the sum of its coordinates.
The path-average approach also appears in [Group Synchronization on
Grids, Section 5](https://arxiv.org/html/1706.08561). We give our own
finite bridge below to specify its support and its behavior on the torus.
No numerical values of C_EIT or rho_0 are claimed.

**A finite bridge with controlled intersections.** Take the first r
steps u_j of a positive path and map its vertices to

```text
F(u_j)=(j, 2u_j,1-j, 2u_j,2-j) = (t,y,z).
```

The three possible original steps give increments `(1,1,-1)`,
`(1,-1,1)`, and `(1,-1,-1)`. Replace each increment by three unit
steps, in order: its y step, its z step, then its positive t step.
Call the resulting path pi. It has length 3r and ends at `(r,y_r,z_r)`.
Reflect only t, using `S(t,y,z)=(2r-t,y,z)`, and append the reflected
path traversed backwards. The join is exact because S fixes the
endpoint of pi. With n=2r this gives a bridge Gamma with

```text
endpoints 0 and (n,0,0),        length ell=3n,
support [0,n] x [-r,r] x [-r,r].                              (2)
```

Each stored edge occurs at most once in a bridge. In the first half,
transverse edges lie in planes t=0,...,r-1, and longitudinal edges in
the slabs between these planes and t=r. In the second half, transverse
edges lie in t=r+1,...,2r and longitudinal edges in the remaining
slabs. Thus different halves, even from different bridges, share no edges.

For two prefixes, a shared first microedge forces equality of their
original starting vertices: the transverse starting coordinates have
the same parity, so opposite orientations cannot share an edge. A shared
second microedge forces equality of the original successor vertices;
the same parity argument determines its orientation. A shared third
microedge also forces equality of the successor vertices. Each shared
original vertex can account for at most three first-half edges.
Reflection doubles this count. If I is the number of shared stored
edges in two full bridges, then

```text
I <=6 K_r <=6 K,
Pr{I>=k} <=C_EIT rho^k,          rho=rho_0^(1/6)<1.            (3)
```

Shared edges have the same orientation and the same position in both
bridges, including in the reflected halves. The law on bridges is the
pushforward of the finite prefix law of mu; there are at most 3^r
possible bridges. Ordinary uniform random positive paths do not supply
the uniform-in-r bound (1), and are not being substituted for mu.

**Exact original-noise moments on a flat support.** Conditional on the
original input and tags, write the observed links as `V_e=eta_e P_e`,
with independent original central SU2 noises of density proportional to
`exp(alpha Re eta_e)`. Their quaternion mean is `A I`, where
`A=I_2(alpha)/I_1(alpha)`. Suppose the predictor is pure gauge on the
bridge support, so all predicted bridge products are the same unit
quaternion P_uv. Define

```text
T_uv=A^(-ell) E_Gamma V_Gamma.                               (4)
```

Here the expectation is the finite path average at fixed observations,
and negative steps use inverse stored links. Gauge the flat centers to
identity. Conjugation and inversion preserve the central noise law.
Integrating the unshared noises in a pair of paths replaces each by the
scalar A. The shared factors then occur in the same order and orientation
and cancel with their inverses. Therefore, exactly,

```text
E_noise T_uv=P_uv,
E_noise Re(V_Gamma V_Gamma'^(-1))=A^(2ell-2I),
E_noise |T_uv-P_uv|^2=E_(Gamma,Gamma') A^(-2I)-1.             (5)
```

All noises are independent only conditional on the original prediction;
no claim of independence after mixing latent inputs is needed.
For A^2>rho, summing the tail in (3) gives

```text
E |T_uv-P_uv|^2 <=v_alpha,
v_alpha=C_EIT rho (1-A^2)/(A^2-rho).                          (6)
```

Indeed `E s^I-1=(s-1) sum_(k>=1) s^(k-1) Pr{I>=k}` for s>1.
Since A tends to one as alpha tends to infinity, v_alpha tends to zero.
The constants and threshold are independent of r. They are existential
constants from (1), not a computed coupling threshold.

Normalize T_uv to a unit quaternion, denoted Qhat_uv. If it is zero,
use an independent Haar unit quaternion. The elementary inequality
`|Qhat_uv-P_uv|<=2|T_uv-P_uv|` gives

```text
E |Qhat_uv-P_uv|^2 <=4v_alpha.                               (7)
```

The normalizing scalar A^(-ell) need not be evaluated to compute Qhat.
Path products, their average, and normalization transform by
`g(u) Qhat_uv g(v)^(-1)`. The zero fallback makes this an equivariant
probability kernel even at degenerate data; away from zero covariance
is pointwise. Finite independent fallback choices can be made jointly.

**A macroscopic square in the actual periodic flux field.** Let N be
divisible by four, theta=2pi/N^2, and write `u(a)=cos(a)+k sin(a)`.
The original unit-flux links are

```text
P_0(x)=I for x_0<N-1;  P_0(N-1,x_1,x_2,x_3)=u(-theta N x_1),
P_1(x)=u(theta x_0),   P_2(x)=P_3(x)=I.                      (8)
```

In a slice x_1=b, directions 0,2,3 are flat away from the x_0 seam.
In a slice x_0=a, directions 1,2,3 are flat on every nonwrapping
longitudinal support. Take n=N/2, r=N/4 and the square with vertices
o=0, p=n e_0, q=n(e_0+e_1), and s=n e_1. Use bridges from (2) for
the four forward legs B:o->p, R:p->q, T:s->q, L:o->s, with both
transverse coordinates in directions 2,3. Their supports inject into
the torus: every coordinate width is at most n<N. Transverse seam
crossings are harmless because P_2=P_3=I, and no stored edge is
reused after reduction modulo N. No direction-0 bridge crosses its
nontrivial seam.

The predicted leg products are B=T=L=I and
`R=u(theta n^2)=k`. Thus the unit quaternion

```text
Hhat=Qhat_B Qhat_R Qhat_T^(-1) Qhat_L^(-1)
```

estimates k. For any four unit factors, their product error is at
most the sum of their factor errors, without an independence assumption.
Equations (7) and Cauchy--Schwarz therefore give

```text
E |Hhat-k|^2 <=64v_alpha.                                    (9)
```

Normalize its imaginary part to a unit color vector nhat, with an
independent uniform S^2 fallback at zero. Since
`|nhat-k|<=2|Im(Hhat)-k|<=2|Hhat-k|`,

```text
E |nhat-k|^2 <=min(4,256v_alpha).                            (10)
```

After an arbitrary site gauge transformation g, the target becomes
`Ad(g(0))k`, and the estimator has that same root covariance. The
noise law transforms correctly because it is central. This proves
(10) uniformly on the entire gauge orbit of (8), at every allowed N.
For example, `Pr{nhat dot k<=1/2}<=min(1,256v_alpha)` in the gauge
(8). This is recovery from the original noisy links, not an auxiliary
noise law or a lowest-mode perturbation expansion.

**Pointwise frames can also be recovered.** For an axial displacement
d between zero and N-1 in a flat slice, use the bridge with displacement
d (and length 3d) if d is even. For odd d use the bridge to d-1, then
one positive axial edge. This extra edge is distinct from every bridge edge.
At d=0 use the identity. The direct edge has squared error mean
`2(1-A)`. The product triangle inequality gives a common bound

```text
E |Qhat_uv-P_uv|^2 <=w_alpha=8v_alpha+4(1-A)                  (11)
```

for every d, including the odd cases. The supports still inject into
the torus, even for d=N-1.

For any vertex x, compose four such estimates in coordinate order
1,2,3,0. The first three legs stay in x_0=0, where all directions
1,2,3 have predictor I. Choose the two other axes in that slice as
detours. The last leg goes positively from x_0=0 to x_0, with
directions 2,3 as detours and x_1 fixed; it never crosses the seam.
All four predicted products are I in (8). Their product hhat(x)
satisfies

```text
E |hhat(x)-I|^2 <=min(4,16w_alpha),                          (12)
hhat(g.V)(x) = g(0) hhat(V)(x) g(x)^(-1)
```

in the probability-kernel sense at zero fallbacks. The last equality
specifies covariance, not invariance under an arbitrary deformation.
Different vertices and different legs may share noises; the estimates
use no independence between them.

Set `nhat_x=Ad(hhat(x)^(-1)) nhat`. For a unit quaternion h and unit
imaginary k, `|Ad(h^(-1))k-k|<=2|h-I|`. Combining (10)-(12) gives

```text
E |nhat_x-k|^2
 <=min(4,512v_alpha+128w_alpha)
  =min(4,1536v_alpha+512(1-A)).                              (13)
```

This bound is uniform in the vertex and the period. Averaging it
over all vertices gives the same bound for mean site error. It is
not a bound on the probability that every site has small error at
once. On a gauge transform of (8), replace each k by `Ad(g(x))k`.
The same conditional inequalities survive arbitrary latent mixtures
supported on that exact orbit. No recovery statement for arbitrary
small-curvature predictors or for a full selected output law is made.

**The remaining transport issue.** The construction avoids the local
information obstruction by using distances of order N. It avoids the
lowest-mode obstruction by using finite nonlinear path averages. It
also supplies a possible alternative to the noisy coordinate-tree
frame. Nevertheless (12) does not make the old tree/anchor alignment
mean positive: that mean still uses the original, noisy tree frame.
Changing the frame changes the deformation being analyzed.

In particular, gauge covariance is not a change-of-variables theorem.
If hhat(V) and nhat(V) are inserted into the old left-right rotations,
they generally change along those rotations. They cannot be held
fixed in the old conditional Haar argument. Fixing their input links
would leave four three-dimensional supports for the root estimate,
and many more links for all the frame estimates; no acceptable action
or density-cost bound for doing this has been established. Alternatively
one needs an actual Haar-preserving construction, or a controlled
Jacobian and evolved residual-density estimate, for an adaptive map.
The original posterior response and exponential decay in physical
time remain open.

There is also an action issue before any Jacobian estimate: pointwise
frame accuracy alone does not imply that the original negative direction
survives. This can be seen exactly at the noiseless flux field. Let a
be the wide charged direction from the instability argument, with
`|a_0(x)|=|a_1(x)|=f(x_1)` and a_2=a_3=0. Its profile satisfies
`sum_(x_0,x_1,mu=0,1) |a_mu|^2=N^2`. For a fixed small delta>0 set

```text
h(x)=exp(k delta [(-1)^(x_2)-1]),
b_mu(x)=h(x)^(-1) a_mu(x) h(x).                            (14)
```

These are rooted frames, h(0)=I, with
`max_x |h(x)-I|^2=4sin^2(delta)`. Their recovered color axes are
exactly k at every site, since all h commute with k. Rotating in this
frame, however, replaces a by b in the physical left deformation.
The charged phase alternates between neighboring x_2 slices.

Write G_N for the original symmetric action gain at P with
t=1/(4N). All 01 faces retain their original contribution, because
the phase is constant on each 01 slice. The only new contributions
are the 02 and 12 faces. Each has action
`2sin^2(2delta) sin^2(t|a_mu|)`, the same for both signs of t.
Consequently the rotated gain is exactly

```text
G_N(b)=G_N(a)-C_N(delta),
C_N(delta)=2sin^2(2delta) N^2
               sum_(x_0,x_1,mu=0,1) sin^2(t|a_mu|)
         >=N^2 sin^2(2delta)/32.                           (15)
```

The lower bound uses `sin(u)>=u/2` for 0<=u<=1 and the profile norm
above. Since `G_N(a)<=S(P)=N^4(1-cos(2pi/N^2))<=2pi^2`, (15)
is negative for every fixed 0<delta<pi/2 at sufficiently large N.
Thus even arbitrarily accurate pointwise frames and perfect color
axes can lose the action gain. These are deterministic comparison
frames, **not** a claimed error pattern of the path estimator.
They prove the insufficiency of (10)-(13) alone. A useful next bound
must control spatial variation of the charged frame, or its actual
joint correlations with the noisy field, as well as the change of
measure. No failure theorem for the path estimator is inferred.

The [diagnostic](../../scripts/probe_yang_mills_flat_slice_recovery.py)
and [record](../../data/yang_mills_flat_slice_recovery_diagnostic.json)
check finite bridge intersections and ordering, torus embedding, exact
original first/second-noise-moment contractions, the macroscopic flux
square, odd-length frame routes, gauge covariance, and the exact rough-phase
cost (15). The finite noise
examples use uniform finite words solely to check the identities; they
do **not** sample the BPP law or test its uniform tail theorem. The
all-period estimates are (1)-(15), not an extrapolation from those
samples. No Selected history, new Lean endpoint, or mass-gap certificate
is produced by this result.

### Posterior averaging restores noisy-orbit alignment with an explicit selection cost

There is a way to retain the correlations between an estimated frame and
the noisy field without requiring a deterministic spatial error bound.
Average the action gain using the posterior of a specified **comparison
model**: the original noise around the complete unit-flux gauge orbit.
Bayes' identity then gives a gauge-invariant gain with exactly the old
aligned mean and its uniform noise bound. A separate change-of-variables
identity keeps the frame-selection cost explicit. This resolves the
alignment calculation for this observable, but does not bound that cost
or prove the mass gap. The posterior below is not the actual Selected
input/tag posterior.

Keep the flux field P=U_N, the wide tangent a, and t=1/(4N), with even
N>=8. Let lambda be probability Haar on the full site gauge group.
Write P^g for `g(x) P_e g(y)^(-1)`, and let

```text
k_alpha(V|Q)=h(alpha)^(-number_of_links)
                 exp(alpha sum_e <V_e,Q_e>),
q_alpha(V)=integral k_alpha(V|P^g) d lambda(g),
p_alpha(g|V)=k_alpha(V|P^g)/q_alpha(V).                       (1)
```

The last line is a density with respect to lambda, denoted pi_V when
used as a probability measure. It is strictly positive and smooth at
every finite geometry. No gauge section, normalization of a vanishing
quaternion, finite orientation cover, or efficient posterior sampler is
assumed. All results in this section are analytic, not Lean-verified.

For a fixed auxiliary g define

```text
a_e^g=g(x) a_e g(x)^(-1),
T_s^g(V)_e=exp(s a_e^g) V_e,
G_g(V)=S(V)-[S(T_t^g V)+S(T_(-t)^g V)]/2,
Gamma_alpha(V)=E_(g~pi_V) G_g(V).                            (2)
```

Every fixed-g map preserves product Haar and has inverse T_(-s)^g.
Under a site gauge h, `p_alpha(hg|h.V)=p_alpha(g|V)` and
`G_(hg)(h.V)=G_g(V)`. Consequently Gamma_alpha is a gauge-invariant
smooth function of the observations. It is an average of actual action
gains, so Gamma_alpha>=gamma implies that some g and one of the two
signed deformations lower the action by at least gamma.

**An exact alignment identity, retaining noisy-frame correlations.**
Sampling V from q_alpha and then g from pi_V gives exactly the same
joint law as sampling g from lambda and then V from k_alpha(.|P^g).
For any convex function Phi for which the expectations exist, Jensen
and this identity give

```text
E_(q_alpha) Phi(Gamma_alpha(V))
 <= integral E_(k_alpha(.|P^g)) Phi(G_g(V)) d lambda(g)
  = E_(k_alpha(.|P)) Phi(G_identity(V)).                    (3)
```

The last equality uses gauge covariance of both the direction and the
central noise. Equality holds for affine Phi. Since Gamma_alpha is
gauge invariant, its distribution under k_alpha(.|P^g) is independent
of g and equals its distribution under q_alpha. Thus (3) also holds
with any fixed orbit center, or any mixture of orbit centers, on the
left. More precisely, Gamma_alpha is the conditional expectation of
G_identity under k_alpha(.|P), given the gauge-invariant sigma algebra.
This follows by testing against any bounded gauge-invariant function
and changing V by g in the product-Haar integral. In particular, with
A=I_2(alpha)/I_1(alpha), the earlier exact
fixed-frame calculation supplies

```text
E Gamma_alpha=A^4 G_identity(P)=:mu_alpha,N,
E exp(lambda [Gamma_alpha-mu_alpha,N])
 <=exp(18 A lambda^2/alpha),                 lambda in R.    (4)
```

These are uniform-in-N bounds for the original independent noise about
the entire flux orbit. They do not follow by pretending a sampled frame
is independent of V; it generally is not. Bayes' identity in (3) is the
reason those correlations can be handled exactly. The rough-frame
counterexample above therefore does not contradict (4).

Since G_identity(P)>=11/96, set

```text
gamma_alpha=11 A^4/192,
epsilon_alpha=exp(-121 alpha A^7/2654208),
E_alpha={V:Gamma_alpha(V)>=gamma_alpha}.
```

Under every original noisy orbit center,

```text
Pr(E_alpha)>=1-epsilon_alpha.                               (5)
```

No EIT theorem or recovery threshold is needed for this posterior
identity. The practical size of the concentration bound is still
conservative, and computing the full posterior is not asserted feasible.

There is also a direct extension to nearby **predictors**, while all
their original output noise remains present. Let
`dist_2(Q,O_N)=inf_g (sum_e |Q_e-P_e^g|^2)^(1/2)`. The exact original
component entropy and Pinsker inequality give

```text
TV(k_alpha(.|Q),k_alpha(.|P^g))
 <=(sqrt(alpha A)/2) (sum_e |Q_e-P_e^g|^2)^(1/2).
```

For the actual prediction distribution rho_P, including all original
input and tag weights, let nu be its noisy output and
`B_delta={Q:dist_2(Q,O_N)<=delta}`. Then

```text
nu(E_alpha)>=b_(alpha,delta) rho_P(B_delta),
b_(alpha,delta)=[1-epsilon_alpha-sqrt(alpha A) delta/2]_+.    (6)
```

This is a predictor preimage bound, not an estimate of rho_P(B_delta).
It does not cover all small-curvature fields, and no Selected history
realizing a particular orbit mixture is constructed.

**The frame-selection cost in the Haar change of variables.** Define

```text
c_(s,g)(V)=log p_alpha(g|V)-log p_alpha(g|T_s^g V),
C_alpha(V)=E_(g~pi_V) [c_(t,g)(V)+c_(-t,g)(V)]/2.             (7)
```

The map `(V,g)->(T_s^g V,g)` preserves product Haar on the enlarged
space. For the bare Wilson measure mu_beta this gives the exact identity

```text
E_(mu_beta,pi_V) exp(beta [S(V)-S(T_s^g V)]-c_(s,g)(V))=1.    (8)
```

Indeed the posterior-density ratio changes p_alpha(g|V) into
p_alpha(g|T_s^g V) inside the integral, while the action ratio changes
the Wilson density into its value at T_s^g V. Now change V for each
fixed g. Averaging the two signs and then g by Jensen proves

```text
E_(mu_beta) exp(beta Gamma_alpha-C_alpha)<=1.                 (9)
```

This supplies a valid change-of-variables estimate for the adaptive
average. It does not say that selecting g from pi_V preserves the
Wilson measure, nor does it allow C_alpha to be discarded. In particular,
(9) alone is not the old cost-free Wilson probability estimate.

The same construction works for the actual normalized positive density
`f(V)=exp(-beta S(V)+ell(V))`. Put

```text
D_alpha(V)=E_(g~pi_V)
     {ell(V)-[ell(T_t^g V)+ell(T_(-t)^g V)]/2},
K_alpha=D_alpha+C_alpha.
```

The exact signed identity and the two Jensen steps now give

```text
E_nu exp(beta Gamma_alpha-K_alpha)<=1,
nu(E_alpha)<=nu{K_alpha>d}+exp(-beta gamma_alpha+d).           (10)
```

Together with (6), whenever b_(alpha,delta)>0,

```text
rho_P(B_delta)
 <=min(1,[nu{K_alpha>d}+exp(-beta gamma_alpha+d)]
               /b_(alpha,delta)).                          (11)
```

Thus a suitable tail estimate for the **combined** actual residual and
selection cost would bound this predictor class. No such tail estimate
is assumed. Gauge covariance has been converted into a genuine integral
identity with its missing weight displayed, rather than a claim about
a field-dependent Jacobian.

**The cost can be expressed without differentiating a chosen frame.**
For any function F write
`Delta_bar F=E_(pi_V){F(V)-[F(T_t^g V)+F(T_(-t)^g V)]/2}`.
Set `r_e=1-cos(t|a_e|)`, `R=sum_e r_e`, and

```text
Rbar_alpha(V)=sum_e r_e <V_e,E_(pi_V) P_e^g>.
```

The two opposite left rotations average to multiplication by
cos(t|a_e|). Direct substitution into (1) and (7) gives the exact
pointwise formulas

```text
C_alpha=alpha Rbar_alpha-Delta_bar log q_alpha,
K_alpha=beta Gamma_alpha+alpha Rbar_alpha
                    +Delta_bar log(f/q_alpha).             (12)
```

No actual input posterior has been replaced by pi_V: the dependence on
the actual output f remains in the last term of (12). It is not yet
bounded for the selected family.

The infinitesimal selection cost is especially explicit. Replace t in
(7) by s, keeping pi_V fixed at the initial V. For two independent
posterior draws g,h conditional on V, define
`Z_(g,h)=sum_e <a_e^g V_e,P_e^h>`. At each fixed finite geometry,

```text
lim_(s->0) 2 C_(alpha,s)(V)/s^2
 =alpha^2 E_(g~pi_V) Var_(h~pi_V)(Z_(g,h)) >=0.              (13)
```

To see the cancellation, the second derivative of
`log q_alpha(T_s^g V)` at zero is

```text
-alpha sum_e |a_e|^2 <V_e,E_(pi_V)P_e^h>
       +alpha^2 Var_(h~pi_V)(Z_(g,h)).
```

The first term cancels the second derivative of alpha Rbar in (12)
after averaging over g, because |a_e^g|=|a_e|. This is a conditional
two-posterior-draw variance, not the original input/tag posterior
variance from the evolved density. No uniform bound on (13), or on
its finite-s Taylor remainder, follows just from this identity. Nor
does it assert that C_alpha is nonnegative at every finite t.

The original input/tag posterior appears explicitly when differentiating
the last term of (12). For fixed g and W=T_s^g V, let m_f(W) be its
actual predicted-link posterior mean, and m_q(W)=E_(h~pi_W)P^h. Set
`Z_g(Q)=sum_e <a_e^g W_e,Q_e>`. The original mixture formula gives

```text
d^2/ds^2 log[f(T_s^g V)/q_alpha(T_s^g V)]
 =-alpha sum_e |a_e|^2 <W_e,m_f(W)_e-m_q(W)_e>
   +alpha^2 {Var_(X|W) Z_g(P(X))-Var_(h~pi_W) Z_g(P^h)}.    (13a)
```

The finite symmetric difference in (12) is minus one half the integral
of this expression against `(t-|s|) ds`, also averaged over the initial
pi_V. Thus a variance comparison between the actual prediction posterior
and the orbit comparison posterior, together with their mean difference,
is a concrete remaining target. The initial outer posterior and the
posteriors at W in (13a) must not be interchanged.

For a check on the significance of this cost, consider any finite
forest with the same independent site-Haar prior and arbitrary fixed
unit link centers. The induced predicted links are independent Haar,
so q_alpha is exactly the constant density one. Their conditional
posterior means are A V_e. Equation (12) therefore gives, for every V,

```text
C_alpha(V)=alpha A sum_e [1-cos(t|a_e|)].                    (14)
```

There are no Wilson faces in this example. It is not a four-dimensional
lower bound; it shows directly that a normalized, gauge-covariant
posterior selection need not have zero or volume-independent cost.

**An input-independent bound on the combined cost is impossible.**
Take f=q_alpha itself, a legitimate original-noise orbit comparison
law, without asserting that it is a Selected output. Then (12) becomes

```text
K_alpha=beta Gamma_alpha+alpha Rbar_alpha.                   (15)
```

The same Bayes/Jensen argument as in (3) applies to Rbar_alpha. In the
aligned frame it is the linear statistic `sum_e r_e Re(eta_e)`.
Consequently, with `R_2=sum_e r_e^2`,

```text
E Rbar_alpha=A R,
E exp(lambda[Rbar_alpha-A R])
 <=exp(A lambda^2 R_2/(2alpha)).                            (16)
```

The wide profile has `sum_e |a_e|^2=N^4` and |a_e|<=1. Elementary
sine/cosine bounds at t=1/(4N) give

```text
N^2/64<=R<=N^2/32,       R_2<=1/1024,
Pr{Rbar_alpha<A R/2}
 <=exp(-alpha A R^2/(8R_2))<=exp(-alpha A N^4/32).           (17)
```

Combining (5), (15), and (17), under q_alpha the event

```text
Gamma_alpha>=gamma_alpha,
K_alpha>=beta gamma_alpha+alpha A N^2/128                   (18)
```

has probability at least
`[1-epsilon_alpha-exp(-alpha A N^4/32)]_+`. In particular, at a fixed
sufficiently large alpha the combined cost on the noisy escape event
cannot be uniformly small for every predictor law as N grows. This
does not give a lower bound on C_alpha alone on the four-dimensional
torus, and does not exclude the cancellations in log(f/q_alpha) that
would have to come from the actual selected law. It identifies precisely
why that law is still essential.

The [diagnostic](../../scripts/probe_yang_mills_bayes_escape.py) and
[record](../../data/yang_mills_bayes_escape_diagnostic.json) test the
signed integral identities, posterior averaging, gauge covariance,
selection curvature, and cost decomposition in a fully enumerated
finite-group comparison. Separate samples use the original continuous
SU2 noise on one face with a finite gauge catalog. A one-link Haar
quadrature checks (14), and finite scalar profile sums check the budgets
in (17). Neither finite gauge catalog is substituted for the full site
Haar posterior in the theorem. No four-dimensional Wilson sample,
Selected construction, Lean proof, or physical-time exponential-decay
estimate is supplied. The next substantive target is a bound on
K_alpha for the actual evolved law, with a retained-background class
large enough for the mass-gap iteration.

### A centered fine escape matches the original predictor at fixed shape

The coarse charged escape has a compatible fine deformation near the
deterministic flux background. A small centering correction is essential:
it cancels the second-order mismatch of the original predictor. For a
fixed patch and kernel, the total squared mismatch tends to zero as the
period grows, and the fine deformation still lowers the Wilson action.
This is an analytic fixed-shape result. It is not a bound on the actual
fluctuating input posterior or on the complete Selected calendar.

Fix an odd L>=3, J>=4, R=(J+3)L and the **original** positive kernel
cutoffs with `Patch.Branches K SU2`. Let the coarse period be M, even,
and the fine period N=LM. Write c=(L-1)/2 and theta=2pi/N^2. For a
residue y define its centered representative y_c in `[-N/2,N/2)`, and
let `f_N(y)=cos(pi y_c/N)`, periodically extended. Identify a charged
imaginary quaternion `b_1 i+b_2 j` with the complex number b_1+i b_2.
On fine periodic sites define

```text
B_0(x,y)=i f_N(y) exp(-2i theta (x-c)y_c),
B_1(x,y)=f_N(y-c) exp(-2i theta x y_c),
B_2=B_3=0,
Theta_(tau,N)(U)_e=exp(tau B_e/(4N)) U_e,       |tau|<=1.     (1)
```

The phase in B_1 uses y_c, not the shifted coordinate in its amplitude.
Every multiplier is fixed independently of U, so Theta preserves the
original fine product Haar measure. Its inverse is Theta_(-tau,N).
All components have norm at most one. Let a_M be the original wide
coarse direction and
`T_(tau,M)(V)_e=exp(tau a_M,e/(4M)) V_e`.

For all sufficiently large M, uniformly in |tau|<=1, every original
site and bond tag selects the minimizing and best branches at both
U_N and Theta_(tau,N)(U_N). Denote the common prediction by P_K. There
are constants C and M_0 depending on the **fixed** L,J,K such that

```text
P_K(U_N)=U_M,
sum_(coarse edges e)
 |P_K(Theta_(tau,N) U_N)_e-T_(tau,M)(U_M)_e|^2 <= C/M,
                         M>=M_0, |tau|<=1.                  (2)
```

The constants are not asserted uniform as L,J or the kernel choices
change with a renormalization calendar. No numerical values of the
original branch cutoffs are substituted into this statement.

**A second-jet identity for the actual minimizing predictor.** The
finite predictor is smooth on a neighborhood of the all-identity input.
At identity the pinned minimizing score has Hessian `2 Var(xi)`,
strictly positive on pinned nonzero tangents. Compactness, uniqueness
of the minimum, and the implicit-function theorem identify the nearby
critical frame with the selected frame. The best mean has nonzero
norm there. All original cutoffs are strict on a sufficiently small
neighborhood. These facts apply at fixed finite patch shape.

Consider a local link family, with imaginary quaternions a_mu, c_mu,
and C_(nu,mu), whose expansion is

```text
U_mu(z;epsilon)=1+epsilon a_mu
 +epsilon^2[c_mu+sum_nu z_nu C_(nu,mu)-|a_mu|^2/2]
 +O(epsilon^3).                                            (3)
```

The remainder is uniform on the finitely many local links. At a coarse
root X in fine coordinates, put `c_mu(X)=c_mu+sum_nu X_nu C_(nu,mu)`.
The first frame coefficient at local y is exactly `xi(y)=sum_nu y_nu a_nu`.
The second frame coefficients at roots X and X+L e_mu differ by
`-L sum_nu y_nu C_(mu,nu)`, source minus target. To justify the latter
claim, their first input jets are identical; their second input jets
differ only by the constant link field `L C_(mu,nu)`. The response to
that difference is the already known linear frame response. All unknown
common second frame terms therefore cancel from the connector.

The segment's second imaginary coefficient is
`L c_mu(X)+L sum_nu y_nu C_(nu,mu)+L(L-1)C_(mu,mu)/2`.
Conjugating by the common first frame adds `2 xi(y) cross L a_mu`.
Every remaining frame or sampling term is linear in y. The original
roll distribution is centered in every coordinate, so these terms
vanish in its mean. Normalizing the quaternion mean gives

```text
P_K(U)_mu(X)=1+epsilon L a_mu
 +epsilon^2[L c_mu(X)+L(L-1)C_(mu,mu)/2-L^2|a_mu|^2/2]
 +O(epsilon^3).                                            (4)
```

This is also the second jet of the straight length-L product starting
at X. The argument uses the original frame score and roll law; it
does not replace the selected frames by axial frames or prescribe their
unknown second derivatives. It works in four coordinates. The diagnostic
tests its algebra with two active coordinates and arbitrary common second
frame coefficients.

**Why the centering correction matches the charged motion.** Work on
the integer Landau cover, where the flux links are `P_0=1`,
`P_1=u(theta x)`, and `P_2=P_3=1`, with u in the k circle. The periodic
field and its deformation are obtained by the same fixed cover gauge
`k_N(x,y)=u(theta N floor(x/N)y)` used in the exact flux calculation.
After pulling (1) back to this cover, its charged generators are still
the displayed expressions with x the cover coordinate and y_c the
centered residue. The identity follows because y-y_c is a multiple of
N and theta N^2=2pi. At coarse roots, k_N(LX)=k_M(X).

Away from the cut of f_N, each translated local input has form (3)
with epsilon=1/M. Its coefficient arrays and third-order remainders
are bounded uniformly over the macroscopic root coordinates and tau.
The fine flux is of order epsilon^2, and the connection and deformation
are of order epsilon. Thus (4) applies uniformly to these patches.

For a direction-1 segment starting at (x,y), parallel transport by
the unperturbed flux rotates the jth charged generator to

```text
f_N(y+j-c) exp(-2i theta x y_c),       j=0,...,L-1,            (5)
```

provided the segment does not cross the profile cut. These generators
are parallel, so their exponentials multiply exactly by adding them.
The centered sum of f_N(y+j-c) is `L f_N(y)+O_L(N^-2)`.
After multiplication by 1/(4N), the error from the desired coarse
escape is O_L(M^-3).

For a direction-0 segment the generators have phases proportional to
x+j-c. Their sum differs from L times the center generator by
O_L(N^-2). Their pairwise commutators are O_L(N^-1), so the difference
between their exponential product and the exponential of their sum
is O_L(N^-3). This last bound follows by integrating the commutator
formula for two unitary exponentials and iterating over the fixed L
factors. Thus the straight product matches T_(tau,M)U_M to third order
on both directions. Combining this with (4) proves an O_(L,J,K)(M^-3)
link mismatch away from the profile cut.

For clarity, one can also see the centering cancellation directly in
the second jet. Put p=(p_0,p_1) for the macroscopic root with
`-1/2<p_1<1/2`, F=cos(pi p_1), F'=-pi sin(pi p_1),
`z=F exp(-4pi i p_0 p_1)`, and A_tau=tau/4. If the original unshifted
fine wide direction were used, its extra second imaginary coefficients
relative to the coarse escape would be

```text
direction 0:  (4pi A_tau c/L) p_1 z,
direction 1:  (A_tau c/L) F' exp(-4pi i p_0 p_1).             (6)
```

The two separate shifts in (1) cancel these coefficients exactly.
Changing the phase in B_1 to the shifted y would not give this cancellation.

**The cut and torus seams do not invalidate the global estimate.**
The periodic profile f_N is Lipschitz, including at its zero at the cut.
The charged field on the cover is also Lipschitz with constant O(1/N):
the phase change across the cut is multiplied by an amplitude tending
to zero there. The shifted B_1 can have a jump at this cut, but its size
is only O_L(1/N). Thus patches meeting the cut still have a uniform
constant first jet with an O_(L,J)(M^-2) remainder. Smoothness and the
first-jet part of (4) give a link mismatch O_(L,J,K)(M^-2) there.

Only a bounded number, depending on L,J, of coarse x_1 rows have
patches or segments meeting the cut or its shifted copy. They contain
O_(L,J)(M^3) links in four dimensions. All other links have the
third-order estimate above. Links in directions 2 and 3 predict
identity exactly: translating the root in either spectator direction
leaves the patch input unchanged, so the two selected frames coincide.
Consequently the total squared mismatch is bounded by

```text
C_bulk M^4 M^-6 + C_cut M^3 M^-4 <= C/M.                     (7)
```

Ordinary torus seams are handled by k_N and k_M, not counted as
uncontrolled discontinuities. Endpoint gauge rotations preserve chord
distances. Finally, all local cover links approach identity uniformly
as M grows, including near the cut. The strict minimizing and best
neighborhood above therefore applies to every patch and every tau for
large M. All original tags then have their original uniform unused
masses and give the same prediction. This proves the branch assertion
and (2) without conditioning on a selected subset of tags.

**The fine action gain survives.** Let a_N be the unmodified wide
direction and delta B=B-a_N. On the periodic field, using its covariant
finite differences D in the flux connection, direct bounds from (1) give

```text
||delta B||_infinity=O_L(N^-1),
||delta B||_2=O_L(N),       ||D(delta B)||_2=O_L(N^(1/2)).     (8)
```

In the last estimate, differences are O_L(N^-2) off a bounded number
of cut rows and O_L(N^-1) on those rows. The latter contain O_L(N^3)
sites; the two spectator directions give their actual four-dimensional
multiplicity. Ordinary seam differences use the cover gauge as above.

Differentiate the four factors of a plaquette along the interpolation
between a_N and B. Its linear term is the covariant curl of delta B,
plus a term bounded by the base plaquette chord times delta B. The
higher terms are bounded by a constant times t_f^2 times the sum of
the four |delta B|, where t_f=1/(4N); all original and centered
generators have norm at most one. Summing the squared bounds with
bounded incidence and using (8) yields

```text
||H(Theta_(1,N) U_N)-H(T_(1,N) U_N)||_2=O_L(N^-1/2).         (9)
```

Here H denotes the full array of positive plaquette quaternions and
T_(1,N) uses the old fine wide direction. The action is half the
squared norm of H-1. The old escaped action is bounded, since its gain
is at least 11/96 and S(U_N)<=2pi^2. The norm triangle inequality in
(9) therefore makes the difference of the two escaped actions tend
to zero. Constant conjugation by k changes either charged direction
to its negative while fixing U_N, so the signed actions are equal.
For all sufficiently large N this proves

```text
S(U_N)-[S(Theta_(1,N) U_N)+S(Theta_(-1,N) U_N)]/2 >=11/192.  (10)
```

This is a positive gain for an actual fine Haar-preserving deformation.
It is not an estimate of its probability under an evolved fine law.

**The original conditional noise can be coupled cheaply here.** At
both input fields in (2), the full original tag mixture collapses to
its common prediction. At the same original noise strength alpha,
the kernel at Theta_(tau,N)U_N and the push of the kernel at U_N by
T_(tau,M) have center squared distance at most C/M. The earlier exact
SU2 component formula therefore gives relative entropy at most
`alpha A(alpha) C/(2M)` in either direction, and total variation at
most `sqrt(alpha A(alpha) C/M)/2`. Their order-p likelihood moment
for p>1 has logarithm at most `alpha p(p-1) C/(2M)`.
These tend to zero if alpha/M tends to zero with L,J,K fixed.
The noise, its normalization, and its parameter have not been changed.

These conclusions also hold after any fixed fine gauge transformation,
conjugating the fine flow with that transformation and the coarse flow
with its restriction to coarse roots. The latter is exactly the gauge
covariance of the original predictor. This does not authorize choosing
a gauge from the data without the posterior-selection cost above.

There is a local stability statement, with constants still depending
on the fixed shape. Let `E_M(U)=P_K(Theta U)-T P_K(U)` in quaternion
coordinates, with the corresponding fixed signs. For a sufficiently
small maximum-link neighborhood of U_N, all branches remain the same.
The finite local predictor has uniformly bounded first and second
derivatives in the fixed cover charts. Since E_M is identically zero
as a function of U when both rotations are identity, its input
derivative is O_(L,J,K)(M^-1). Bounded overlap of local neighborhoods
then gives

```text
||E_M(U)||_2 <= C_0 M^-1/2
                    + C_1 M^-1 ||U-U_N||_2.                (11)
```

This estimate is useful but still insufficient for typical independent
fine noise: a fine fluctuation with squared norm of order N^4/beta_f
allows a mismatch bound of order M^2/beta_f after squaring (11).
Multiplying by an output noise strength comparable to beta_f permits
an M^2 cost. This is a limitation of this bound, not a lower bound
on the actual mismatch or a failure theorem for all input transports.
Uniform constants along the actual growing-shape calendar are also
unproved.

**A tag-coupling identity retains the original law away from these
branches.** There is no need to differentiate the hard tag cutoff or
divide by a tag probability that becomes zero. Let F(U)>0 be the
actual normalized fine density, w_U(t) its original `StepData.likelihood`,
and f the noisy coarse output density. Let Theta be any fixed fine
Haar-preserving bijection and T any fixed coarse product left rotation.
Choose a measurable coupling C_U(t,t') with marginals w_U and
w_(Theta U). Such finite couplings always exist, including when some
tag masses vanish. For w_U(t)>0 put M_U(t,t')=C_U(t,t')/w_U(t).
Zero-mass rows never contribute. With the actual input/tag posterior
Pi(dU,dt|V), one has the exact identity

```text
f(T V)/f(V)
 =E_(Pi(.|V)) sum_(t') M_U(t,t')
     exp{log[F(Theta U)/F(U)]
       +alpha sum_e <V_e,T^(-1)P_K(Theta U,t')_e-P_K(U,t)_e>}. (12)
```

To prove it, substitute U'=Theta U in the original fine-Haar integral
for f(TV), split w_(Theta U) using the second marginal of C_U, and
divide by the original joint density at V. Pull the fixed T through
the central noise kernel. This proves (12) without dropping any input
or tag weight. Jensen bounds its logarithm below by the expectation
of the displayed exponent. If F is written in fine Wilson form, its
logarithmic ratio contains the actual fine action gain and fine
residual-density change. Across branch changes, coupling costs can
remain nonzero; the identity does not remove the cutoff jump.

**A posterior noise penalty is controlled by a mismatch moment.** The
signed inner product in (12) can be handled without assuming that the
posterior and observed noise are independent. Put

```text
rho_hat(dU,t,t')=F(U) dHaar(U) C_U(t,t'),
Pi_hat(dU,t,t'|V)=Pi(dU,t|V) M_U(t,t'),
P=P_K(U,t), Q=T^(-1)P_K(Theta U,t'),
d_e^2=|Q_e-P_e|^2, d^2=sum_e d_e^2,
Z(V,U,t,t')=alpha sum_e <V_e,Q_e-P_e>,
B(V)=-E_(Pi_hat(.|V)) Z,
R(V)=E_(Pi_hat(.|V)) log[F(Theta U)/F(U)].                   (13)
```

Here Pi_hat is exactly the posterior for latent law rho_hat and original
conditional noise centered at P. The original finite-lattice densities
are bounded above and below by positive constants, so the logarithms
in (13) are integrable. Let
`h(r)=integral_SU2 exp(r Re v) dHaar(v)` and `A=h'/h`. For lambda>=0,
conditional Jensen followed by the original noise integral gives

```text
E_nu exp(lambda B)
 <= E_(rho_hat) product_e
       h(alpha sqrt(1+lambda(lambda+1)d_e^2))/h(alpha)
 <= E_(rho_hat) exp(alpha lambda(lambda+1) d^2/2).            (14)

E_nu B = (alpha A(alpha)/2) E_(rho_hat) d^2.                 (15)
```

Indeed `|P_e-lambda(Q_e-P_e)|^2=1+lambda(lambda+1)d_e^2` for
unit centers. This proves the first bound by direct Haar integration;
`0<=h'/h<=1` and `sqrt(1+x)<=1+x/2` prove the second. The mean
identity uses `E[V_e|U,t,t']=A(alpha) P_e` and
`<P_e,Q_e-P_e>=-d_e^2/2`. All tag couplings and input weights remain
inside the expectations. No conditional law has been replaced by an
independent comparison posterior.

Equation (12) and the Haar preservation of T also imply
`E_nu exp(R-B)<=1`. Therefore, for any b,c and lambda>0,

```text
nu{R>=b} <= exp(-b+c)
       +exp(-lambda c)
          E_(rho_hat) exp(alpha lambda(lambda+1) d^2/2).      (16)
```

Here c is a chosen penalty threshold and d^2 is the random squared
predictor mismatch in (13). If it is bounded by delta^2 almost surely,
delta>0, then
for u>=0 equation (14) yields the simpler bound

```text
nu{B>=alpha delta^2/2+u}
 <= exp(-u^2/(2 alpha delta^2)).                            (17)
```

The case of zero mismatch has B=0 exactly. Averaging uniformly over
the two fixed signs of Theta and T gives the same formulas, with
the sign included in rho_hat. In that version R is the posterior
average of the paired fine action gain times beta_f, plus the actual
paired fine residual-density change. Thus (16) is a precise
probability target for the coupled escape.

On the eventual minimizing region used in (2), unused tags can be
coupled identically. But (14) needs a mismatch moment under the actual
fine input law, not only a bound at U_N. Concentration of that law on
the required region, its fine residual response, and constants along
the complete calendar remain unproved. A frame chosen from the output
still incurs the earlier selection cost: (12)--(17) use fixed maps.
The full retained-background class also remains to be treated before
this lift can supply the required mass-gap estimate.

The [diagnostic](../../scripts/probe_yang_mills_coupled_flux_lift.py)
and [record](../../data/yang_mills_coupled_flux_lift_diagnostic.json)
check the affine second-jet identity, exact centering cancellation,
fine action gains, periodic and cut-adjacent patch examples, and (12)
in a finite-source comparison with original continuous SU2 noise and
zero tag masses. A separate Haar quadrature checks the exact mean and
joint moment in (14)--(15) and the posterior Jensen inequality for a
finite source. These finite sources are not the actual fine lattice law.
The patch solver checks stationarity, not global
minimality or the original numerical cutoff. Its results support the
predicted bulk and cut rates; they do not certify the all-period theorem.
No original tag law is replaced, no Selected history is constructed,
and no new Lean or mass-gap certificate is claimed.

### The original predictor has a local exact lift with an uncontrolled volume cost

There is a correction of the preceding fine escape that matches the
original predictor **exactly** throughout a sufficiently small-link
neighborhood. The neighborhood and operator bounds are independent of
the lattice period at fixed L,J,K. A fixed, explicit gauge puts the
quantized flux background in that neighborhood. The corrected flow still
lowers its fine action. This resolves a local geometric matching issue;
it does not bound the flow's volume change or its cost under the actual
fine input law. All results in this section are analytic, not new Lean
certificates.

**The frame contribution does not obstruct a right inverse.** Work first
at the identity field and suppress the three identical color components.
Let B be the derivative of the full original predictor from fine link
vectors to coarse link vectors. For a fine plane wave of frequency q,
put

```text
u_L(q_i)=L^(-1) sum_(j=-(L-1)/2)^((L-1)/2) exp(i j q_i),
W(q)=product_i u_L(q_i)^J,
S_i(q)=sum_(j=0)^(L-1) exp(i j q_i),
d_f,i=exp(i q_i)-1,       d_c,i=exp(i L q_i)-1.
```

Let m(q) be the row vector for the original roll mean of the first
selected-frame coefficient. The original connector has first coefficient
equal to its segment plus its source frame minus its target frame.
The best normalized mean has the same imaginary first coefficient.
Consequently its actual symbol is

```text
B(q)=D(q)-d_c m(q),       D(q)=diag(W(q) S_i(q)).             (1)
```

This includes the selected-frame response; D alone is not the original
predictor. For the pure-gradient input d_f, every route integral is its
endpoint potential difference. The pinned first frame at local y is
`exp(i q.y)-1`, whose roll mean is W-1. Hence

```text
m(q) d_f=W(q)-1,       B(q)d_f=d_c.                         (2)
```

Choose the low alias q=k/L for any coarse frequency with
`-pi<=k_i<=pi`. Then `u_L(q_i)>=2/pi`, so W and every S_i are nonzero.
Using `S_i d_f,i=d_c,i`, direct multiplication gives

```text
B(q)^(-1)=[I+d_f m(q)] D(q)^(-1),
det B(q)=det D(q)/W(q).                                    (3)
```

These formulas include zero frequency by continuity; B(0)=L I. They
also give a quantitative uniform bound on this low alias. A route in
coordinate i has length at most R from the patch center, and at most
2R between any two patch points. Thus `|m_i|<=3R`, `||m||_2<=6R`.
Since `||d_f||_2<=2pi/L`, one sufficient bound is

```text
||B(k/L)^(-1)||_2 <= H_(L,J),
H_(L,J)=[1+12pi(J+3)] (pi/2)^(4J+1)/L.                     (4)
```

This conservative constant grows with shape; no calendar-uniform bound
is inferred from it.

Use counting norms and unitary Fourier transforms on the two tori. The
fine-to-coarse restriction contributes the factor L^(-2) in dimension
four. The symbol of G=B B* is therefore

```text
G(k)=L^(-4) sum_(aliases q=(k+2pi a)/L) B(q) B(q)*
     >= kappa I,       kappa=L^(-4) H_(L,J)^(-2)>0.          (5)
```

Only the low alias is needed for this lower bound. In particular there
is no lost harmonic or gauge-gradient mode. Define the real right inverse
`R_0=B* G^(-1)`. Its counting-l2 norm is at most kappa^(-1/2).

An l2 bound alone would not give a period-independent neighborhood.
Here locality also gives an l-infinity bound. At fixed shape B has
finite range and uniformly bounded row and column absolute sums,
because its derivative consists of finite route and roll averages.
Hence `G<=Lambda I` with finite Lambda independent of period. Take
Lambda strictly larger than its upper bound and put `A=I-G/Lambda`,
so `||A||_2<=q_0=1-kappa/Lambda<1`. If r is its fixed range in coarse
coordinates, a row of A^n is supported on at most `4(2rn+1)^4` entries,
also on a finite torus. Row Cauchy--Schwarz gives

```text
||G^(-1)||_(infinity->infinity)
 <= (2/Lambda) sum_(n>=0) (2rn+1)^2 q_0^n < infinity.       (6)
```

The same expansion gives exponential decay of the inverse kernel with
coarse distance. Multiplication by the finite-range B* proves a bound
on `R_0` in l-infinity independent of period. The real operator uses all
aliases, so a choice of representatives at Nyquist frequencies causes
no reality constraint on the right inverse.

The dependence on roll depth cannot be removed for arbitrary coarse
targets. On an even coarse torus choose `k=(pi,pi,pi,pi)` and a unit
vector v perpendicular to `d_c=(-2,-2,-2,-2)`. For every alias, the
frame term in `v*B(q)` vanishes exactly. With
`g_j(pi)=sum_(a=0)^(L-1) |u_L((pi+2pi a)/L)|^(2j)`, the diagonal
segment term therefore gives the exact Rayleigh quotient

```text
v*G(k)v=L^(-2) g_(J+1)(pi) g_J(pi)^3.                     (6a)
```

For any right inverse R, `1=<B*v,Rv><=||B*v||_2 ||R||_2`.
Since `r_L=1/[L sin(pi/(2L))]<1` and `g_j(pi)<=L r_L^(2j)`,

```text
||R||_2 >= L/[g_(J+1)(pi) g_J(pi)^3]^(1/2)
         >= 1/[L r_L^(4J+1)].                             (6b)
```

This is an actual exponential-in-J lower bound, not just a loose
upper estimate. It applies to a right inverse on all coarse directions.
It does not lower-bound the cost of the slowly varying escape b or
of its particular fluctuation correction. Bounds tailored to that
source remain possible; a shape-uniform arbitrary-direction inverse
cannot supply them.

**A uniform local submersion for the original branches.** Let
`A_U v=(d/ds at 0) P_K(exp(sv)U) P_K(U)^(-1)` be the derivative in
left-trivialized tangent coordinates. At the identity A_1=B, acting
identically on each of the three colors. Smoothness of the selected
local minimum and of the normalized best mean was proved above.
At fixed shape their original branch tests are strict on a fixed
small neighborhood. Since each output uses finitely many local inputs
with bounded overlap, the derivative and its higher local derivatives
have bounds independent of the total period. In particular, for p=2
and p=infinity,

```text
||A_U-B||_(p->p) <= C ||U-1||_infinity.                    (7)
```

The row and column bounds prove (7) for p=2 by the Schur estimate;
the row bound proves the other case. Choose epsilon>0, depending on
L,J,K, so that these bounds and (6) give
`||(A_U-B)R_0||_(p->p)<1/2` whenever `||U-1||_infinity<epsilon`.
The original predictor is then a submersion there, with smooth right inverse

```text
R_U=R_0 [A_U R_0]^(-1),        A_U R_U=I.                  (8)
```

The inverse in brackets is a convergent Neumann series in both norms.
Differentiating it retains period-independent local derivative bounds.
For estimates with one l2 argument and the other arguments in l-infinity,
the corresponding bounds follow from finite overlap and the bounds for
R_0 and the inverse in both norms. This supplies the stability needed
for flows; no derivative right inverse is merely assumed.

**A fixed gauge removes the large periodic seam.** The periodic flux
has `U_0(N-1,y)=u(-2pi y/N)`, so it is not small in the displayed links.
Here `u(t)=cos(t)+k sin(t)`. The following explicit unit-quaternion
homotopy has H(0,s)=1, H(1,s)=u(2pi s) and is periodic in s:

```text
H(r,s)=cos(pi r)+i sin(pi r),                         0<=r<=1/2,
H(r,s)=i sin(pi r)-cos(pi r) u(2pi s),                1/2<=r<=1.
h_N(x,y)=H(x/N,y/N),       0<=x,y<N.                       (9)
```

The two pieces agree at r=1/2. The map is Lipschitz with constants
pi in r and 2pi in s; differentiability across the join is unnecessary.
Set `U^h_mu(z)=h_N(z) U_mu(z) h_N(z+e_mu)^(-1)` with periodic neighbors.
The seam factor cancels against H(1,s), giving on every link

```text
|U^h_0-1|<=pi/N,       |U^h_1-1|<=4pi/N,
U^h_2=U^h_3=1,         h_N(LX)=h_M(X).                    (10)
```

The second estimate uses the s-Lipschitz bound and
`|u(theta x)-1|<=2pi/N`. Thus the full flux background lies in the
neighborhood of (8) for large M after this fixed gauge. The gauge is
not chosen from a fluctuating sample. Conjugating a flow by it preserves
its Haar Jacobian, and the original predictor transforms at precisely
the coarse roots in (10).

**An exact lift retaining the background action gain.** Work in that
fixed gauge. Write v_0 for the preceding centered fine generator
conjugated by h_N, including its factor 1/(4N), and b for the coarse
generator conjugated by h_M, including its factor 1/(4M). Both are
fixed fields. Instead of the constant fine vector field v_0, use

```text
Y(U)=v_0+R_U [b-A_U v_0],
d/dtau Phi_tau(U)=Y(Phi_tau(U)) Phi_tau(U).                 (11)
```

Equation (8) gives `A_U Y(U)=b` exactly. The vector field and its first
few derivatives are O_(L,J,K)(1/M) in the norms described above.
If U lies in the epsilon/2 neighborhood and M is sufficiently large,
the flow stays in the epsilon neighborhood for |tau|<=1. Uniqueness
of the coarse differential equation proves

```text
P_K(Phi_tau(U))=exp(tau b) P_K(U),          |tau|<=1.        (12)
```

Every original tag still uses the minimizing and best branches there;
all predictions coincide and the unused tag masses remain their original
uniform masses. There is no original conditional-noise mismatch in (12).

On the deterministic background, this lift is close enough to the old
centered flow to retain the action gain. The preceding jet proof can be
differentiated in tau: its local expansions and remainders have uniform
first tau derivatives, since they are compositions of fixed smooth local
maps and exponentials with |tau|<=1. On the old path, the infinitesimal
defect `b-A_U v_0` is consequently O(M^(-3)) per bulk link and O(M^(-2))
per cut link. Its l2 norm is O(M^(-1/2)) and its l-infinity norm is
O(M^(-2)). Equations (8) and (11), followed by Gronwall in these norms,
give

```text
||Phi_tau(U_N^h)-exp(tau v_0) U_N^h||_2=O(M^(-1/2)),
||Phi_tau(U_N^h)-exp(tau v_0) U_N^h||_infinity=O(M^(-2)).    (13)
```

The plaquette map is globally Lipschitz in counting l2 with a
period-independent constant, by telescoping its four unit factors and
bounded link incidence. The previous escaped action is bounded.
The norm triangle inequality for the plaquette array minus one therefore
makes the action difference in (13) tend to zero. For sufficiently large
M the paired action gain of the exact lift is at least 11/384. This
claim is about the background, not about a typical fluctuating input.

**Exact matching leaves a volume cost.** There is no claim that Y is
divergence-free for product Haar measure. Its flow has Jacobian

```text
log J_(Phi_tau)(U)=integral_0^tau div_Haar Y(Phi_s U) ds.    (14)
```

The available derivative bounds give only
`|div Y|<=C M^3` and `|Y(div Y)|<=C M^2` in this neighborhood:
there are O(M^4) fine coordinates, each derivative costs O(1/M),
and the extra Y costs another factor 1/M. Consequently the absolute
paired logarithmic Jacobian is bounded by `C tau^2 M^2`, not by a
period-independent constant. This is an upper-bound limitation, not
a proved M^2 lower bound or an impossibility theorem for another lift.
Changing the right inverse or adding a vertical vector field in
`ker A_U` preserves (12) and could change this cost.

The exact density identity from the preceding section applies to a
general smooth fine diffeomorphism Phi after replacing its source term by

```text
log[F(Phi U)/F(U)] + log J_Phi(U).                          (15)
```

The tag coupling still has marginals w_U and w_(Phi U). One may extend
Y smoothly with a cutoff to a global vector field before applying the
change of variables; (12) then holds only for trajectories in the inner
region where the cutoff is one. The cost and mismatch outside that region
must still be included in the full identity. No conditioning has removed
them. Inside it the noise penalty is exactly zero, while (15) retains
the fine residual-density change and the Jacobian.

There is a general necessary test for any proposed globally
Haar-preserving exact lift: if `P Phi=T P`, then `P_*Haar` must be
invariant under T. This follows simply by pushing forward the assumed
Haar invariance. A local submersion does not imply that invariance.
Thus it would be unjustified to set the Jacobian cost to zero solely
because the predictor has a right inverse.

There is a sharper test for a correction along predictor fibers. For a
smooth source density F and an exact lift on its domain, define the
weighted divergence `div_F Y=div Y+Y(log F)`. If rho is the prediction
density and b the fixed coarse left-invariant vector field, integration
by parts gives, wherever the densities and conditional expectations
are regular,

```text
E_F[div_F Y | P_K(U)=Q]=b(log rho)(Q).                     (16)
```

Indeed for a smooth coarse test function phi, the integral of
`phi(P_K(U)) div(FY)` is `-integral F b(phi)(P_K(U))`; pushing forward
and integrating by parts on the coarse Haar space proves (16). The
identity also holds in this weak form when a classical derivative of
rho has not been supplied. If Z is vertical, `A_U Z=0`, the same
argument yields `E_F[div_F Z | P_K(U)=Q]=0`. Thus a vertical correction
can alter fluctuations of the density/volume cost within a fiber, but
cannot remove its conditional mean forced by the actual prediction law.

For the present local lift there is an additional term that must not be
discarded. If chi is a smooth cutoff supported in the matching region,
the exact weak identity is

```text
integral phi(P_K(U)) F(U) [chi div_F Y+Y chi] dU
 =-integral chi F(U) b(phi)(P_K(U)) dU.                    (17)
```

This uses integration by parts for chi F Y, so the cutoff flux Y chi
remains explicit. Equations (16)--(17) identify the actual weighted
divergence as the next transport target; they do not estimate it or
establish the necessary conditional regularity for the full branched map.

The remaining tasks are to control (15) for the actual input law, to
prove that the local matching region or a suitable collection of its
gauged versions captures the required probability, and to control the
constants across the actual calendar. Adaptive gauges still require
their selection or change-of-variables cost. The full retained-background
class and the physical-time exponential decay estimate also remain open.

The [diagnostic](../../scripts/probe_yang_mills_exact_predictor_lift.py)
and [record](../../data/yang_mills_exact_predictor_lift_diagnostic.json)
check the full four-dimensional symbol against the original route/roll
mean, its gauge and inverse identities, dense periodized alias Gram
matrices, the exact transverse inverse-cost formula, the explicit gauge
including all seams, and the first derivative
against the original numerical patch solver. The small dense matrices
do not satisfy the original patch buffer and are labeled algebra probes.
The solver certifies stationarity only. The nonlinear exact flow and its
Jacobian have not been numerically integrated. Numerical conditioning
loss from normal equations is retained in the record; the direct SVD
inverse check avoids squaring the condition number. None of these finite
checks is an all-period certificate, a Selected history, or a mass-gap proof.

### The first lift response separates gauge amplification from physical corrections

The slowly varying target alone does not cure the inverse problem. A
constant target already forces an exponentially large first response to
some pure-gauge fluctuations when its fine velocity at identity is
prescribed. However, a linear gauge projection removes that source of
growth, and the remaining first response admits polynomial bounds while
retaining every fine alias. These statements concern the derivative at
the flat field. They neither construct a nonlinear gauge fixing nor
bound the actual evolved density or Haar Jacobian.

Use the preceding symbols B(q), D(q), m(q), W(q), d_f and d_c for the
**original** predictor, including its selected frames. Let a_i be fixed
imaginary quaternions, constant in space, and b_i=L a_i. Write
`[a,u]=2 a cross u` for the imaginary-quaternion bracket. The map A_U
is still the left-trivialized predictor derivative. For a pure-gauge
tangent `u_i(q)=d_f,i(q) phi`, gauge covariance gives the exact Ward identity

```text
D A_1[d_f phi] a=(L I-B(q)) C,
C_i=[a_i,phi].                                             (1)
```

To see its sign and normalization, use the gauge
`h_t(x)=exp(-t exp(i q.x)phi)` at the level of the complexified
derivative. Its infinitesimal link field is d_f phi. Gauge covariance
of A transforms its input velocity by `Ad(h_t^(-1))` and its output
by `Ad(h_t)` at coarse roots. Differentiating the two rotations gives
`-B(q)C+L C`. Equivalently, take real and imaginary plane waves;
complexification does not change the real operator's l2 norm.

**An exponential response can occur for a constant target.** Let Y be
any smooth exact lift of the fixed coarse left velocity b in a
neighborhood of identity, with Y(1)=a. Differentiating `A_U Y(U)=b`
in a pure-gauge direction forces

```text
B D Y_1[d_f phi]=(B(q)-L I) C.                             (2)
```

This holds for every such lift, irrespective of its right inverse or
vertical correction. Choose an even coarse period, `q=(pi/L,...,pi/L)`,
`a_0=eta i`, other a_i=0, and phi=j. Set

```text
r_L=1/[L sin(pi/(2L))],
d=L r_L^(4J+1) exp(i pi(L-1)/(2L)),
lambda_T=L^(-2) g_(J+1)(pi) g_J(pi)^3,
g_j(pi)=sum_(a=0)^(L-1) |u_L((pi+2pi a)/L)|^(2j).
```

At this low alias D=d I. Test (2) against the coarse spatial
polarization `(1,-1,0,0)/sqrt(2)` in color k. It is perpendicular
to d_c, so its Gram Rayleigh quotient is exactly lambda_T by the
preceding calculation. Also `C_0=2 eta k`, `||d_f||_2=4 sin(pi/(2L))`,
and the fine/coarse plane-wave counting-norm ratio is L^2. Hence

```text
||D Y_1||_(2->2)
 >= sqrt(2)|eta| |d-L|
       /[4 L^2 sin(pi/(2L)) sqrt(lambda_T)].               (3)
```

The right side grows exponentially in J for fixed L and eta!=0.
For L=3 and eta=1 it is about 174 at J=4 and 114400 at J=8.
This is a derivative-norm obstruction for a fixed target and prescribed
base velocity. It is not a lower bound on divergence, a Jacobian, or
the cost of the actual varying flux escape.

If both generators are transported along a specified gauge orbit, the
obstruction changes. Along the same infinitesimal gauge, transporting
b with its coarse-root adjoint gives `D b[d_f phi]=L C`. Transporting
a at fine sites gives `D Y[d_f phi]=C`, which solves the differentiated
matching identity using (1), without inverse amplification. This is an
identity for a specified gauge and color orientation. It does not supply
a gauge selected from data, a smooth global frame at the vacuum, or a
free change of variables for such a selection.

**A polynomially bounded linear gauge slice.** At each nonzero fine
frequency in `[-pi,pi]^4`, define

```text
Pi(q)=I-d_f(q) m(q)/(W(q)-1),       Pi(0)=I.                (4)
```

For L>=3, W(q)=1 only at the zero fine frequency. Equation
`m d_f=W-1` proves `Pi^2=Pi`, `m Pi=0`, and `Pi d_f=0` away
from zero. Thus Pi changes an input only by a fine gradient and leaves
its linearized curvature unchanged. The zero harmonic input is retained.
The real Fourier coefficients satisfy the conjugacy needed for a real
projection.

This projection has no exponential shape loss. Route lengths give
`||m(q)||_2<=6R`; differentiating its finite route coefficients gives
`||partial_nu m(q)||_2<=6R(R+1)`. In the low cell `|q_i|<=pi/L`,
`m(0)=0` therefore also gives `||m(q)||_2<=12R(R+1)|q|`.
The original one-roll variance and `1-cos z>=2z^2/pi^2` for
`|z|<=pi/2` imply

```text
1-u_L(q_i)>=(4/(27pi^2)) L^2 q_i^2,
1-W(q)>=(2/(27pi^2)) min(J L^2 |q|^2,1).                  (5)
```

Combining the small-q and bounded-m estimates in (4) gives an O(J+3)
norm on this cell. Outside it at least one coordinate satisfies
`|u_L(q_i)|<=r_L<=2/3`; hence `|1-W|>=1-(2/3)^J` and the
projection is O(L(J+3)). For instance the uniform bound

```text
||Pi(q)||_2 <=6000 L(J+3),       L>=3, J>=4,                (6)
```

follows from the displayed elementary estimates. This is a projection
of linearized fields, not a nonlinear map on SU2 configurations.

**A Ward formula for arbitrary first fluctuations.** Let p(u) be the
logarithm of the original prediction of exp(u), locally at identity,
and write Q(a,u)=D^2 p_0[a,u]. Applying gauge covariance to the local
affine parameter `chi(x)=-sum_nu x_nu a_nu` gives

```text
Q(a,u)=-i sum_nu (partial_nu B)(q) [a_nu,u]
          +(1/2)B(q)[a_i,u_i]_i
          -(L/2)[a_i,(B(q)u)_i]_i.

D A_1[u] a=-i sum_nu (partial_nu B)(q) [a_nu,u]
          +B(q)[a_i,u_i]_i-L[a_i,(B(q)u)_i]_i.             (7)
```

The second formula includes the two Baker--Campbell--Hausdorff
half-bracket terms required by the left trivializations at input and
output. Omitting them would give the wrong derivative even for a
single constant link direction. For example at q=0 it reduces to
`D A_1[u]a=-L(L-1)[a_i,u_i]_i/2`, as for the derivative of U_i^L.

For completeness, the affine gauge has first variation of the fine
log field `a_i-[x.a+a_i/2,u_i]`, and that of the coarse log field
`L a_i-[LX.a+L a_i/2,p_i]`. A finite translation-invariant kernel
satisfies `B(x_nu u)=LX_nu B(u)-i(partial_nu B)u`; inserting this
identity proves the first line of (7). This is a local Ward identity
on the cover. One may cut off the affine gauge outside the finite
union of patches involved, so no nonperiodic gauge is asserted to be
a global torus transformation.

Now impose the linear slice condition `m(q)u=0`, which (4) supplies.
Let k=Lq modulo 2pi, and choose the low alias q_0=k/L with
`|q_0,i|<=pi/L`. Put `D_0=D(q_0)`, `m_0=m(q_0)`, and `d_0=d_f(q_0)`.
Define color-vector arrays h and c by

```text
h=D_0^(-1) { i sum_nu (partial_nu D)(q)[a_nu,u]
                         +(L-1)D(q)[a_i,u_i]_i },
c=m(q)[a_i,u_i]_i-i sum_nu (partial_nu m)(q)[a_nu,u],
w=(I+d_0 m_0)h+d_0 c.                                    (8)
```

The term involving `(partial_nu d_c)m(q)u` in (7) vanishes.
The remaining terms give

```text
-D A_1[u]a=D_0 h+d_c c,
B(q_0)w=-D A_1[u]a.                                       (9)
```

Thus w is a first-order correction to the exact-lift equation. It
uses the original B at both frequencies and retains the gauge-gradient
output c; that term has not been discarded.

All fine aliases can be retained with polynomial bounds. For each
coordinate of an alias q of q_0,
`|u_L(q_i)|<=u_L(q_0,i)` and `u_L(q_0,i)>=2/pi`. Differentiating the
finite segment and roll sums consequently gives

```text
|D_i(q)/D_0,i|<=1,
|(partial_nu D_i)(q)/D_0,i|<=2(J+1)L.                     (10)
```

For example, the roll derivative costs at most `J pi L/4` after
division by its low-alias factor; the segment derivative contributes
at most `pi L/4`. This avoids division by a small or zero high-alias
filter. With `A=max_i |a_i|`, the earlier m bounds and (10) imply

```text
||w(q)||_2 <=2000 L(J+3)^2 A ||u(q)||_2.                   (11)
```

One way to track constants is to bound h by `17 L(J+3) A||u||`,
`||I+d_0m_0||<=1+12pi(J+3)`, and
`|c|<=[12R+48R(R+1)]A||u||`; their sum after multiplication by
`||d_0||<=2pi/L` is below the constant in (11).

For a full field satisfying the slice condition at every frequency,
sum (8) over the L^4 aliases contributing to each k. Cauchy--Schwarz
costs L^2. The common L^(-2) sampling normalization appears on both
sides of (9) and cancels. The resulting counting-norm bound is

```text
||w||_(ell2 fine) <=2000 L^3(J+3)^2 A ||u||_(ell2 fine),
B w=-D A_1[u]a.                                           (12)
```

At self-conjugate coarse frequencies the low-alias choice need not
itself be real. Taking the real part of the constructed solution
for a real input preserves its equation and cannot increase its norm.
Thus (12) is a real correction as well. This proves a polynomial
bound for this **particular first response on the linear slice**;
it does not contradict the arbitrary-target lower bound or (3).

**A large derivative is not a volume-cost lower bound.** There is an
exact trace cancellation for the canonical local lift
`Y(U)=v_0+R_U[b-A_U v_0]` from the preceding section:

```text
div_Haar Y(1)=0.                                          (13)
```

Indeed Y is linear in its prescribed parameters v_0,b and covariant
under simultaneous constant SU2 conjugation of U and these parameters.
At identity, each term of D Y is therefore a bilinear SO(3)-equivariant
map of an input color and a parameter color. Such a map is a multiple
of their cross product: rotations by pi kill tensor entries with
repeated indices, and coordinate rotations leave only the antisymmetric
three-index tensor. For the same input and output link its color trace
is zero. Summing these traces proves (13), since the invariant tangent
frames themselves have zero Haar divergence. This argument allows
arbitrary spatial choices of the parameters, not only constant a.

For any smooth source F invariant under constant color conjugation,
`D log F(1)=0` as well: a linear color functional invariant under
all SO(3) rotations must vanish on every link. Thus `div_F Y(1)=0`
under this hypothesis. This conclusion uses no estimate of F's second
derivatives or of its fluctuations.

Local gauge invariance gives a further identity for the actual density's
quadratic term. Put f=log F and assume F is smooth and gauge invariant,
as for an original finite RG output from a gauge-invariant source under
the stated branch assumptions. Differentiating its gauge invariance
once in a gauge parameter and once in an arbitrary field variation,
using Df(1)=0, gives

```text
D^2 f_1[d_f phi,u]=0,
D^2 f_1[u,v]=D^2 f_1[Pi u,Pi v].                           (14)
```

These are real-field identities; the Fourier notation is their
complexification. The second follows because Pi changes each argument
only by a gradient. No nonlinear projection of the input law is used.
For an autonomous lift Y with Y(1)=a, the full paired source-plus-volume
logarithmic ratio has second derivative at zero equal to

```text
(d^2/dtau^2 at 0)
 {log F(Phi_tau(1))-log F(1)+log J_(Phi_tau)(1)}
 =D^2 f_1[a,a]+Y(div Y)(1).                                (15)
```

In particular the large D Y response in (3) does not contribute through
a first derivative of f at identity; that derivative vanishes. Equation
(14) restricts the unknown density Hessian to physical directions, but
does not bound it. Equation (15) still retains the second volume term.

Equation (13) does not estimate `Y(div Y)` or weighted divergence
away from identity. Consequently it is not a Jacobian or actual-law
cost bound. The next work must retain the source-density response,
construct any needed nonlinear gauge coordinates with their measure
cost, and control higher responses for the spatially varying escape.
The distribution of actual fluctuations has not been replaced by the
linear slice, and no probability has been assigned to it.

The [diagnostic](../../scripts/probe_yang_mills_lift_gauge_response.py)
and [record](../../data/yang_mills_lift_gauge_response_diagnostic.json)
check differentiated original route/roll symbols, (1), the lower bound's
transverse residual, the slice projection, and (8)--(9) at low, high,
zero-output, near-zero, and Nyquist aliases. Independent finite
differences of the original patch solver check (7) for both pure-gauge
and slice fluctuations. Numerical stationarity is not a global-minimizer
or original-cutoff certificate. The nonlinear lift, nonlinear gauge
slice, and Jacobian have not been computed here. These analytic results
and finite diagnostics do not establish a mass gap.

### The canonical lift has an explicit signed volume curvature on a commuting path

The second volume term can be calculated without bounding the full
derivative of the lift. On a constant commuting path it reduces to
finite matrices of the original predictor symbol. Its large-volume
coefficient is a squared-norm integral minus a bounded term, giving
an analytic lower bound. The available numerical integrations suggest
a positive coefficient for L=3, J=4 and J=8, but do not certify that
sign. This section treats a constant flat connection, not the spatially
varying charged escape from the flux background.

**The exact background derivative is a shifted original symbol.** Fix
L,J,K and the original minimizing/best branches. Let
`a_0=eta k`, `a_1=a_2=a_3=0`, and `b=L a`. On the constant path
`U_tau,e=exp(tau a_e)`, all local connections are flat and commuting.
The original prediction is exactly `P(U_tau)=exp(tau b)`. The
canonical vector field `Y(U)=a+R_U[b-A_U a]` therefore equals a
on this path, so its flow from identity follows U_tau exactly.

Identify charged colors i,j with a complex number. Pulling a charged
tangent through the local cover gauge `exp(-eta tau x_0 k)` multiplies
it by `exp(2i eta tau x_0)`. The coarse-root adjoint then removes the
same modulation at the output. Consequently

```text
A_tau(q) on charged colors = B(q+2 eta tau e_0),
A_tau(q) on neutral color k = B(q).                        (1)
```

Here B is the original full symbol, including the frame term. This is
an equality of finite local response kernels. The cover gauge is not
asserted to be periodic; the periodic tangent is recovered after the
modulations cancel. It therefore gives the derivative on the finite
torus as well. The original local branch tests are strict at this flat
connection, and no tag has been removed.

There is a second identity needed to compute the trace. For constant
fine tangent vectors a,v, the right Maurer--Cartan form `dP P^(-1)`
and the brackets of the invariant input fields give, along this path,

```text
D A_U[v]a=A_tau' v+A_tau[a,v]-[b,A_tau v].                 (2)
```

It agrees at identity with the preceding affine Ward formula. Since
the residual `b-A_U a` is zero on the path, differentiating the
canonical vector field and taking its Haar divergence yields

```text
div Y(U_tau)
 =-Tr {R_tau[A_tau'+A_tau ad_a-ad_b A_tau]},
R_tau=R_0[A_tau R_0]^(-1).                                 (3)
```

The final term has zero real trace, by `A_tau R_tau=I` and
`Tr ad_b=0`. The other two terms must both be retained. In particular,
the derivative of a determinant alone is not the full volume formula.

**A four-by-four trace for every coarse frequency.** Let k range over
the coarse frequency torus and let q_a=(k+2pi a)/L run over its L^4
fine aliases. Arrange the normalized alias symbols as a row matrix

```text
X(k)=L^(-2) [B(q_a)]_a,       G=X X*,       R=X* G^(-1).
```

Thus X has four rows, G is positive definite, and XR=I. A prime below
means shifting coordinate zero of every q_a by the same real amount;
equivalently it is `L partial_(k_0)`. Let E be the orthogonal projector
on fine links in direction zero, repeated over the aliases. The
charged fine adjoint is `2i eta E`. Neutral colors contribute zero.
Using (1)--(3), the coefficient of eta^2 in the real trace is

```text
kappa(k)=-8 Re Tr {
    X''R-(X'R)^2+i X' E R-i(X'R)(X E R)}.                  (4)

Y(div Y)(1)=eta^2 sum_(k on coarse grid) kappa(k).           (5)
```

The factor two converting complex trace to real trace accounts for
the two charged colors; the shifted frequency contributes the other
factor four. These factors are checked independently by the power-map
comparison below. Positivity of G and compactness give an interval
around tau=0 on which the inverse in (3) exists uniformly in k at
fixed shape.

**A periodic derivative and a controlled negative term.** Put

```text
P=X* G^(-1) X,
F=G^(-1/2) X'(I-P),       C=G^(-1/2) X E(I-P),
V(k)=8||F+(i/2)C||_HS^2-2||C||_HS^2.                     (6)
```

Direct differentiation of G and cyclicity of trace transform (4) into

```text
kappa(k)=-4 L^2 partial_(k_0)^2 log det G(k)+V(k).           (7)
```

For example, with `H=X'X*`, differentiating
`Re Tr(G^(-1)H)` gives the determinant terms in (4) plus
`||F||_HS^2`. The adjoint correction in (4) leaves
`Im Tr(F C*)`; completing the square gives (6).
Also `Re Tr(G^(-1)H)=(L/2)partial_(k_0)log det G`, which
fixes the coefficient of the derivative in (7).

The negative term has a shape-independent bound. Write
`Q=G^(-1/2)X`, so QQ*=I and P=Q*Q. Since E is a projector,

```text
C C*=Q E Q*-(Q E Q*)^2,
0<=Q E Q*<=I,       ||C||_HS^2<=4/4=1,
V(k)>=-2.                                                 (8)
```

This bound does not require an upper bound on the large inverse norm.
It does not prove V or kappa is positive. The squared norm in (6)
must still compete with its negative term.

Define the normalized Brillouin integral

```text
v_(L,J)=integral_[-pi,pi]^4 V(k) dk/(2pi)^4.                (9)
```

G(k) is a periodic finite Laurent-polynomial matrix: the alias sum
selects the fine displacements that are multiples of L. Its spectrum
is uniformly positive at fixed shape. Hence log det G is smooth and
periodic, and the integral of its second derivative in (7) vanishes.
The scalar V is real analytic as well; its square-root expression may
be rewritten using G^(-1) and traces. Thus

```text
lim_(M->infinity) M^(-4) sum_(coarse grid k) kappa(k)
 =v_(L,J)>=-2.                                            (10)
```

More quantitatively, the fixed-shape positivity margin leaves a
nonzero complex strip of analyticity for the scalar expressions.
Fourier coefficients decay exponentially there. Averaging on the M-grid
retains only multiples of M, so the error in (10) is at most
`C_(L,J) exp(-c_(L,J) M)` for some positive fixed-shape constants.
Neither constant is asserted uniform in a changing calendar.

**The same coefficient governs a finite small displacement.** Write
`J_M(eta)` for the Haar Jacobian at identity of the time-one canonical
flow with `a_0=eta k`. Simultaneous constant conjugation reversing k,
together with linearity of Y in a,b, makes `log J_M(eta)` even in eta.
The finite-frequency formula is analytic in eta on a fixed-shape
neighborhood, with uniform bounds per coarse mode. Consequently

```text
log J_M(eta)
 =(eta^2/2) sum_k kappa(k)+O_(L,J,K)(eta^4 M^4).            (11)
```

For the displacement scale used in the earlier escape, eta=1/(4LM),
equations (10)--(11) imply

```text
log J_M(1/(4LM))=v_(L,J) M^2/(32L^2)+O_(L,J,K)(1),
log J_M(1/(4LM))>=-M^2/(16L^2)-C_(L,J,K).                 (12)
```

The lower bound is one-sided. A positive value of v would give a
positive leading log Jacobian, which would help the source transport
identity. It would still be a result on this commuting flat path, not
on the varying two-direction flux escape or on noisy inputs.

**Checks and limitations of the sign evidence.** At k=0 one can evaluate
the original symbols directly and obtain

```text
kappa(0)=(2/3)(L^2-1)(1+3J).                               (13)
```

For comparison, for the single-link map `P(U)=U^L` the local exact
lift has
`log J(eta)=2 log[L sin(eta)/sin(L eta)]`, with second variation
`2(L^2-1)/3`. Its original SU2 Haar volume in polar coordinates
gives the same expression. This comparison checks the real-color
factor and the sign in (4), without replacing the original predictor
by a power map.

Small finite frequency grids give mixed signs. For L=3,J=4, the
average of kappa is about -1.13 at M=2, +65.75 at M=4, -16.38
at M=6, and +53.83 at M=8. These small periodized algebra probes
do not satisfy the original patch buffer. They show why one such
grid cannot certify a large-period sign.

Two separately scrambled 4096-point Sobol integrations give estimates
of (9) around 128.75 and 129.24 for J=4, and 277.88 and 280.09
for J=8, with L=3. These are numerical estimates without rigorous
integration-error bounds. The periodic-derivative integral and the
direct curvature integral provide additional numerical checks, but
agreement does not turn them into a positivity certificate.

The [diagnostic](../../scripts/probe_yang_mills_lift_volume.py) and
[record](../../data/yang_mills_lift_volume_diagnostic.json) also compare
the shifted symbol with derivatives of the original nonlinear patch
solver in charged and neutral colors, check both first and second
symbol derivatives, differentiate (3), verify (6)--(8), and integrate
the trace along short commuting paths to check evenness and the
fourth-order remainder. The solver checks stationarity only. The
full nonlinear flow on arbitrary input configurations has not been
integrated, and no numerical cutoff or global-minimum certificate
is claimed.

For an actual smooth gauge-invariant fine density F, the total
source-plus-volume second response at identity still contains
`D^2 log F_1[a,a]` in addition to (5). That term is not estimated here.
Nor have (7)--(12) been extended to the spatially varying escape,
its fine fluctuations, or the full retained-background class. The
mass-gap estimate remains open; these are analytic auxiliary results,
not new Lean endpoints or a completed Selected history.

### Midpoint symmetry proves the commuting volume coefficient is positive

The sign left open in the preceding calculation can be resolved
analytically. For every fixed original shape with odd L>=3 and J>=4,
the coefficient `v_(L,J)` in that section is **strictly positive**.
This does not assert pointwise positivity of its integrand, positivity
on every finite frequency grid, or a calendar-uniform positive lower
bound. It concerns the same constant commuting path at identity.

**The original midpoint symbol is real.** Every component of the
original frame mean has the form

```text
m_j(q)=N_j(q)/(exp(i q_j)-1),       N_j(q) real.             (1)
```

Indeed, the symmetric patch-box and centered roll characteristic
functions are real. In the original route formula, N_j is a real
linear combination of products of these functions. This uses the
original frame and roll mean, including all route permutations.
The apparent singularities in (1) have their original smooth limits.
Since W is real, the full symbol therefore satisfies

```text
B_ij(q)=exp(i L q_i/2) T_ij(q) exp(-i q_j/2),
T_ij(q) real.                                             (2)
```

For the aliases use the unwrapped representatives
`q_a=(k+2pi a)/L`, `a in {0,...,L-1}^4`. With X as in the preceding
section, define

```text
D_out=diag_i exp(i k_i/2),
D_in =diag_(a,j) exp(i q_a,j/2),
Z=D_out* X D_in,       H=Z Z^T,
P_0=Z^T H^(-1) Z.                                        (3)
```

The alias-dependent factors `exp(i pi a_i)` in (2) are real signs,
so Z is real. P_0 is the real orthogonal projector onto its row space.
Retain `prime=L partial_(k_0)` and the fine direction-zero projector E.
Differentiating (3) gives

```text
X'=D_out [Z'+(iL/2) E_out Z-(i/2) Z E] D_in*,
E_out=diag(1,0,0,0).                                     (4)
```

The middle term in (4) lies in the row space and vanishes after
projection onto its orthogonal complement. Hence the squared norm
`||F+(i/2)C||^2` from the preceding section is exactly
`||H^(-1/2) Z'(I-P_0)||^2`. Standard differentiation of the orthogonal
projector, or direct differentiation of (3), gives

```text
||P_0'||_HS^2=2||H^(-1/2) Z'(I-P_0)||_HS^2,
||[E,P_0]||_HS^2=2||C||_HS^2,
V(k)=4||P_0'(k)||_HS^2-||[E,P_0(k)]||_HS^2.               (5)
```

Both factors of two in (5) come from the two off-diagonal blocks
relative to the projector's range and kernel. Formula (5) alone
does not give a pointwise sign.

**The boundary condition supplies the missing inequality.** Increasing
k_0 by 2pi cyclically permutes the first alias index. When an alias
wraps from L-1 to zero, D_in acquires a minus sign exactly for input
direction zero. Let S be this signed cyclic permutation of the input
columns. It is real orthogonal, commutes with E, and satisfies

```text
S^L=I-2E,
Z(k+2pi e_0)=(I-2E_out) Z(k) S,
P_0(k+2pi e_0)=S* P_0(k) S.                              (6)
```

These signs would be lost by wrapping the midpoint phases without
tracking the alias transition. Equation (6) is a boundary condition
for a finite matrix symbol, not a nonperiodic gauge transformation
of the physical torus.

Diagonalize S and E simultaneously over the complex numbers. Label
an eigenvector by alpha, with `E_alpha=epsilon_alpha in {0,1}` and

```text
S_alpha=exp(i theta_alpha),
theta_alpha=(2pi r_alpha+pi epsilon_alpha)/L,
r_alpha in {0,...,L-1}.                                  (7)
```

Fix the other three coarse frequencies. In this fixed unitary basis,
the alpha,beta entry of P_0 obeys the twisted boundary condition
`p_ab(k_0+2pi)=exp(i(theta_beta-theta_alpha)) p_ab(k_0)`.
Its Fourier expansion therefore has frequencies
`n+(theta_beta-theta_alpha)/(2pi)`, with n an integer. For the
primed derivative these become

```text
lambda_(n,ab)
 =L n+r_beta-r_alpha+(epsilon_beta-epsilon_alpha)/2.        (8)
```

Parseval applied to (5) now gives the exact identity

```text
integral_0^(2pi) V(k) dk_0/(2pi)
 =sum_(alpha,beta,n)
   [4 lambda_(n,ab)^2-(epsilon_alpha-epsilon_beta)^2]
   |p_hat_(alpha,beta,n)|^2 >=0.                          (9)
```

To check the inequality for every integer n, put
`h=L n+r_beta-r_alpha`. If the two epsilon values agree, the
weight is `4h^2`. Otherwise it is `4h(h+1)` or `4h(h-1)`.
These are nonnegative for every integer h. Smoothness of the matrix
symbol justifies Parseval and convergence of the differentiated
series. This is an analytic inequality, not a sampled Fourier test.
Integrating the remaining frequencies proves `v_(L,J)>=0`.

**The original frame makes the integral strictly positive.** There
is also a positive witness which needs no quadrature. At k=0,
`B(0)=L I`. Every nonzero alias has W=0 and d_c=0, so its B is zero;
its first W derivative also vanishes since J>=4. Thus P_0(0) is
the projection onto the four direction columns of alias zero.

Choose `a=(s,0,0,0)` with `1<=s<L`. The gauge identity
`m(q_a)d_f(q_a)=W(q_a)-1=-1` implies
`m_0(q_a)=-1/(exp(2pi i s/L)-1)`. Differentiating
`B=D-d_c m`, with `d_c,0'=iL`, and inserting the midpoint phases
in (3) gives the exact same-direction projector entry

```text
(P_0'(0))_((0,0),(a,0))=1/[2 sin(pi s/L)] !=0.             (10)
```

Here the first member of each pair labels the alias and the second
labels the link direction; `prime` still includes the factor L.
Both entries are in the E=1 block. The E=1 and E=0 diagonal blocks
have no negative commutator term. Their full derivative energy is
retained in (9), whereas the integrated mixed-block contribution
is nonnegative. More explicitly,

```text
v_(L,J) >= 4 integral [
    ||E P_0' E||_HS^2+||(I-E)P_0'(I-E)||_HS^2] dk/(2pi)^4
          >0.                                            (11)
```

The strict inequality follows from (10) and continuity on a
neighborhood of k=0 of positive four-dimensional measure. No
uniform size for that neighborhood is asserted as L or J changes.

**Consequence and remaining obstruction.** Combining (11) with the
previous finite-displacement expansion proves, at fixed shape,

```text
log J_M(1/(4LM))=c_(L,J) M^2+O_(L,J,K)(1),
c_(L,J)=v_(L,J)/(32L^2)>0.                               (12)
```

Thus the canonical lift's volume contribution along this commuting
flat path is eventually favorable in the source transport identity.
The previous numerical estimates of v are consistent with the proof,
but they are not needed for its sign. Small-grid negative curvature
averages do not contradict (12); the continuum coefficient and the
discrete sum differ before the large-period limit.

The [sign diagnostic](../../scripts/probe_yang_mills_lift_volume_sign.py)
and [record](../../data/yang_mills_lift_volume_sign_diagnostic.json)
check midpoint reality, the exact projector identity, the signed
boundary condition for both the projector and its derivative, and
the strict witness through L=7. They also compare direct one-variable
integrals with the nonnegative twisted Fourier sum on successively
refined grids. These are floating-point consistency checks of the
analytic proof, not interval quadrature or new Lean verification.

The actual fine-density term `D^2 log F_1[a,a]` is still uncontrolled
and can compete with this favorable volume term. Neither (11) nor
(12) controls noisy configurations, the spatially varying two-color
flux escape, or a changing calendar. No Selected history, uniform
physical-time decay estimate, or mass-gap theorem follows yet.

### The actual density response is an exact correlation between two seams

The remaining density term along the commuting path has an exact
finite-displacement reduction. Its second derivative is a covariance
between prediction currents on any two distinct periodic planes.
The local radial noise term disappears from this formula by gauge
invariance. The covariance need not be positive, so the reduction does
not yet control the actual density cost.

**Keep the actual latent law fixed.** Let F_N be a normalized original
SU2 RG output on the N^4 torus, from a gauge-invariant input under the
original branch assumptions. Include its input configuration and every
site and bond tag in X, with their actual `StepData.likelihood` weights.
Write Q(X) for its prediction and alpha for this output's noise strength.
The pinned `YM/RG/Block.lean` definitions give

```text
F_N(V)=H(alpha)^(-4N^4)
       E_X exp(alpha sum_e <V_e,Q_e(X)>).                  (1)
```

The latent probability law in (1) is independent of V. It retains the
original minimizing/fallback choices, cutoffs and tag masses. All
derivatives below act only on V. Consequently no derivative of a
latent branch boundary or tag weight is taken or discarded. Bounded
finite-link noise derivatives justify differentiating under this
integral even when the latent prediction is merely measurable.
The output is strictly positive and smooth. Original gauge covariance
and invariance of the input imply that F_N is gauge invariant.

Fix a unit imaginary quaternion k and the flat path

```text
V_t(x,0)=exp(t k),       V_t(x,j)=1 for j!=0,
ell_N(t)=log F_N(V_t).
```

Let pi_t be the actual posterior law of X given V_t. Define the real
link score and its sum over the plane of direction-zero links based
at x_0=r:

```text
j_(x,0)(t,X)=<k exp(t k),Q_(x,0)(X)>,
J_r(t,X)=sum_(x_perp) j_((r,x_perp),0)(t,X).                (2)
```

These are scores of the latent predicted links, not observed Wilson
currents and not the auxiliary orbit posterior from the earlier Bayes
construction. All covariances below use pi_t.

**Move a constant variation to two disjoint seams.** Choose r!=s and
replace the direction-zero angle on plane r by t+N u, on plane s
by t+N v, leaving it t elsewhere. Call this configuration W_(t,u,v).
Its total angle around every direction-zero circle is N(t+u+v).
A periodic gauge in the circle generated by k therefore gives

```text
W_(t,u,v) is gauge equivalent to V_(t+u+v),
log F_N(W_(t,u,v))=ell_N(t+u+v).                           (3)
```

This holds for finite real u,v. Explicitly, if theta_x is the angle
on the x-th link of that circle, set phi_0=0 and
`phi_(x+1)-phi_x=theta_x-(t+u+v)`. The sum of these differences
is zero, so `exp(phi_x k)` is a periodic gauge and transforms every
link angle to t+u+v. It is constant in the three transverse coordinates.
Thus no nonperiodic cover gauge or small-angle approximation enters (3).

Differentiate (3) once in u and once in v at zero. Because the two
sets of observed links are disjoint, the log likelihood in (1) has
zero mixed second derivative before posterior averaging. The mixed
derivative of the log mixture is precisely the score covariance:

```text
ell_N''(t)=alpha^2 N^2 Cov_(pi_t)(J_r(t),J_s(t)),   r!=s.   (4)
```

In particular this covariance is the same for every pair of distinct
planes. Translation invariance of the input is not needed for (3)--(4).
They are consequences of gauge invariance on this flat path. The planes
may be chosen a distance floor(N/2) apart.

For comparison, differentiating along all direction-zero links at once
gives the earlier direct formula

```text
ell_N''(t)
 =-alpha E_(pi_t) sum_x <exp(t k),Q_(x,0)>
   +alpha^2 Var_(pi_t)(sum_r J_r(t)).                      (5)
```

Equations (4) and (5) are equal, not two independent estimates. The
negative radial term in (5) is absorbed into a possibly negative
distant covariance in (4). In particular, (5) implies the general
bound `Cov(J_r,J_s)>=-N^2/alpha`; gauge invariance alone does not
make this covariance nonnegative.

**The finite source cost needs no uniform Taylor expansion.** Constant
color conjugation reversing k makes ell_N even. For eta>0, integrate
(4) twice and use ell_N'(0)=0:

```text
ell_N(eta)-ell_N(0)
 =alpha^2 N^2 integral_0^eta
       (eta-t) Cov_(pi_t)(J_r(t),J_s(t)) dt.               (6)
```

Now use F_N as the fine source for the next lift, whose fixed shape
is L,J,K and whose coarse period is M=N/L. The alpha in (1) belongs
to the preceding transition that created F_N; it is not silently
identified with a parameter of this next lift. Set eta=1/(4N) and

```text
cbar_N=(2/eta^2) integral_0^eta
             (eta-t) Cov_(pi_t)(J_r(t),J_s(t)) dt,
chi_N^-=N^(-2) sup_(0<=t<=eta) [-Cov_(pi_t)(J_r(t),J_s(t))]_+.
```

The signed source-plus-volume log ratio at identity is therefore

```text
R_N=log F_N(V_eta)-log F_N(1)+log J_M(eta)
   =N^2/32 [v_(L,J)/L^4+alpha^2 cbar_N/N^2]
       +O_(L,J,K)(1),
R_N>=N^2/32 [v_(L,J)/L^4-alpha^2 chi_N^-]-C_(L,J,K).       (7)
```

The density contribution in (7) is exact through (6); the bounded
remainder comes only from the already proved lift-volume expansion.
A sufficient condition for eventual positive quadratic growth is

```text
limsup_(N->infinity) alpha_N^2 chi_N^- < v_(L,J)/L^4.       (8)
```

This is a one-sided macroscopic posterior-correlation target. No
bound proving (8) for the actual evolving law is asserted. The
general estimate from (5) gives only `alpha^2 chi_N^-<=alpha`.
It closes (7) in the restricted regime `alpha<v_(L,J)/L^4`, but does
not cover arbitrary growing noise strengths. At the unblocked bare
Wilson starting level, the separate fact that every V_t is flat gives
`log F_N(V_t)-log F_N(1)=0` exactly; it does not propagate through a
noisy RG step without further work.

For example, a concrete sufficient hypothesis at fixed alpha is a
uniform one-sided prediction-score bound, along this short path,

```text
Cov_(pi_t)(j_e(t),j_f(t))>=-C (1+dist(e,f))^(-p),   p>4.    (9)
```

Here distance is the periodic lattice distance between the link bases.
Take planes separated by floor(N/2). There are N^6 pairs of links
between them, each with distance at least N/3 for N>=3. Summing (9)
gives

```text
chi_N^- <= C N^4 (1+N/3)^(-p) <= C 3^p N^(4-p).           (10)
```

Thus (9) would imply (8) at fixed alpha and shape. If alpha or C
changes with N, their factors must be retained. This is a conditional
posterior estimate, not the requested vacuum correlation bound in
physical imaginary time. Neither estimate has been proved here for
the selected family.

**A smooth comparison law shows why the missing sign is substantive.**
On the same four-dimensional lattice, give the prediction centers Q
the gauge-invariant probability density

```text
rho_N(Q)=product_(x_perp) [1+epsilon Re Hol_0(Q;x_perp)],
0<epsilon<1,                                             (11)
```

relative to product Haar. The direction-zero winding circles are
link-disjoint; the other links are Haar. Each factor is positive and
has integral one. This is a comparison prediction law, not a claim
about an original RG prediction or a Selected history.

Apply exactly the original independent SU2 noise at strength alpha.
Multilinearity of each loop and `E Q_e=A(alpha)V_e` under the reverse
one-link noise law give the exact output

```text
F_N(V)=product_(x_perp) [1+b_N Re Hol_0(V;x_perp)],
b_N=epsilon A(alpha)^N,       A(alpha)=I_2(alpha)/I_1(alpha).
```

In particular, with D(t)=1+b_N cos(Nt),

```text
ell_N(t)=N^3 log D(t),
Cov_(pi_t)(J_r,J_s)
 =-N^3 b_N [cos(Nt)+b_N]/[alpha^2 D(t)^2],       r!=s.      (12)
```

This covariance can also be obtained directly from posterior moments,
without differentiating F_N. For two distinct links e,f on the same
circle, the one-link tangent moment is
`E[j_e Q_e]=(A/alpha) k V_e`. Consequently their tilted posterior
means and product moment are

```text
E_pi j_e=-b_N sin(Nt)/(alpha D(t)),
E_pi j_e j_f=-b_N cos(Nt)/(alpha^2 D(t)).                   (13)
```

Subtracting the means and summing the N^3 independent circles proves
(12). At zero the covariance is strictly negative. At eta=1/(4N),

```text
ell_N(eta)-ell_N(0)
 =N^3 log[(1+b_N cos(1/4))/(1+b_N)].                       (14)
```

For fixed alpha, A(alpha)<1, so this cost vanishes as N grows. For
the allowed comparison sequence alpha_N=N, however,
`b_N -> epsilon exp(-3/2)>0`, making (14) negative of order N^3.
To see this limit directly, under the one-link noise set
`z=alpha(1-Re Q)`. Its density is proportional to
`z^(1/2)(2-z/alpha)^(1/2) exp(-z)` on [0,2alpha]. Dominated
convergence gives `E z ->3/2`, hence
`alpha(1-A(alpha))->3/2` and `A(N)^N->exp(-3/2)`.
Thus gauge invariance, smoothness and the original output noise alone
do not force the favorable volume term to dominate for changing
parameters. The actual prediction law must supply the missing control.

The [seam diagnostic](../../scripts/probe_yang_mills_source_seam.py)
and [record](../../data/yang_mills_source_seam_diagnostic.json) check the
finite periodic gauge in four dimensions, mixed derivatives of
original-noise comparison mixtures, and the covariance identity and
its finite integral in a continuous site-Haar two-link cycle. They
independently check (13) using the original noise's exact degree-two
cubature, and compare the fixed and growing alpha regimes in (14).
These computed posteriors are comparison laws. No actual evolving
four-dimensional posterior is sampled, no latent tag is discarded
from the analytic identities, and no new Lean endpoint is claimed.

The next density task is to bound the negative seam correlation in
(8), or its weighted integral in (7), using the actual source law.
The spatially varying flux escape and the full retained-background
class still require separate control. No mass gap follows from the
seam identity or from the fixed-shape volume sign alone.

### The original slow flux lift has positive paired volume at fixed shape

The volume sign can be extended from the constant commuting path to
the original centered, spatially varying flux escape. Fix an eligible
shape L,J,K, take even coarse period M and fine period N=LM, and use
the same canonical exact lift and fixed small-link gauge as above.
For its two time-one flows Phi_+ and Phi_-, define

```text
Vpair_M(U)=[log J_(Phi_+)(U)+log J_(Phi_-)(U)]/2.
```

At the gauged quantized-flux background U_N^h, the analytic result is

```text
Vpair_M(U_N^h)=v_(L,J) M^2/(32L^2)+O_(L,J,K)(M),
v_(L,J)>0.                                                (1)
```

The sign concerns the paired logarithmic Jacobian, not either sign
separately. It is local and at fixed shape; the constants may grow
rapidly with J or L. The proof below retains the original frame
response and every fine alias.

**Spatial locality survives the canonical inverse.** Write
`A_U=dP_U P(U)^(-1)`, `B=A_1`, and

```text
R_0=B*(B B*)^(-1),
R_U=R_0[A_U R_0]^(-1),
Y(U;z)=v+R_U[b-A_U v],       z=(v,b).                      (2)
```

The vector field is exactly linear in its fine and coarse parameters
z. The neighborhood is the original strict minimizing/best region,
so the unused tags retain their original masses.

Here is the spatial estimate needed beyond an unweighted operator
bound. Embed coarse sites at their fine roots and use periodic lattice
distance d. For a matrix K between the fine or coarse tangent spaces,
use the maximum of its weighted row and column sums,

```text
||K||_mu=max(sup_i sum_j exp(mu d(i,j))||K_ij||,
             sup_j sum_i exp(mu d(i,j))||K_ij||).           (3)
```

Matrix multiplication is bounded in this norm by the triangle
inequality for d. In the earlier expansion
`(B B*)^(-1)=Lambda^(-1) sum_n A^n`, A has fixed finite range r
and l2 norm at most q<1. Each weighted row or column sum of A^n
is bounded by `C(1+n)^2 exp(mu r n) q^n`. Choose mu>0 with
`exp(mu r)q<1`. The series then converges in (3), uniformly in M.
Multiplication by B* gives the same bound for R_0.

The original predictor is a fixed finite-range smooth map on this
branch. Consequently
`||A_U-B||_mu<=C||U-1||_infinity`. After reducing the neighborhood,
the inverse in (2) has its own convergent Neumann series in (3).
Its first three field derivatives are finite sums of inverse factors
with local derivatives of A_U inserted. These derivatives retain
spatial summability, including their derivative indices.

More explicitly, write `Y_e(U;z)=sum_p T_(e,p)(U) z_p`, where p
runs over both parameter spaces. For r<=3, the invariant derivatives
of T have a bound

```text
sup_e sum_(p,i_1,...,i_r)
  exp(mu_r tree(e,p,i_1,...,i_r))
  ||D_(i_1)...D_(i_r) T_(e,p)(U)|| <= C_r.                 (4)
```

Here tree is the minimum length of a connecting lattice tree, and
mu_r>0 and C_r depend only on the fixed shape and neighborhood.
To obtain (4), expand each differentiated inverse as just described.
The connecting tree of a composed term has length at most the sum
of those of its factors; summing the internal indices uses their
weighted row bounds. Local derivatives have finite support for all
their indices. The finitely many product-rule terms and invariant
derivative commutators change only the constants. One can decrease
the positive exponent for the finitely many derivative orders.
This proves (4) from finite-range derivatives and the convergent
weighted inverse, rather than assuming a local inverse.

**The trace is a spatially summable quadratic form in the parameters.**
Let E_i be the fine invariant tangent basis, orthonormal in each
quaternion color, and put `D(U;z)=div_Haar Y(U;z)`. Each E_i has
zero Haar divergence, so

```text
D=sum_e E_e(Y_e),
Q_M(U;z)=Y D=sum_(i,e) Y_i E_i E_e(Y_e).                  (5)
```

Thus Q_M is quadratic in z. Equation (4) controls the coefficient
kernel in (5): the factor involving E_i E_e is localized near e,
and the factor Y_i supplies a further summable connection to its
parameter index. Grouping e into coarse cells gives a quadratic
kernel with uniformly bounded first spatial moments. Differentiating
(5) once more in U uses at most three derivatives of T. In particular,

```text
|Q_M(U;z)-Q_M(1;z)|
 <=C M^4 ||z||_infinity^2 ||U-1||_infinity.                (6)
```

All color and link-direction sums are included. Restricting a
derivative index to the traced link only reduces the absolute sums
used in this estimate.

At U=1, the kernel is invariant under coarse translations. For
constant fine parameters a_i and coarse parameters L a_i, simultaneous
color rotation invariance makes its value per coarse cell a quadratic
form

```text
q_M(a)=sum_(i,j=0)^3 h_ij(M) <a_i,a_j>.                   (7)
```

Positive coordinate permutations show that all diagonal coefficients
agree. The previously computed one-direction constant path identifies
them exactly:

```text
h_ii(M)=v_M:=M^(-4) sum_(coarse grid k) kappa(k),
v_M=v_(L,J)+O_(L,J)(exp(-c_(L,J)M)).                       (8)
```

The h_ij are bounded at fixed shape by (4). They need not vanish for
i!=j. In particular no reflection-invariance assumption about the
fixed left-invariant generators in (2) is being used. The numerical
constant-direction checks below exhibit nonzero mixed coefficients.

**The actual escape supplies an orthogonal, slowly varying profile.**
For r,s in [0,1], let s_c be the centered representative of s and
`f(s)=cos(pi s_c)`. With H(r,s) the explicit small-link homotopy
from the exact-lift section, define the macroscopic color vectors

```text
A_0(r,s)=Ad_(H(r,s)) vector(i f(s) exp(-4pi i r s_c)),
A_1(r,s)=Ad_(H(r,s)) vector(  f(s) exp(-4pi i r s_c)),
A_2=A_3=0.                                               (9)
```

The complex notation in (9) represents the two charged quaternion
colors, as before. Although H itself has a nontrivial endpoint twist,
A is periodic. At r=1 its adjoint phase cancels the charged phase;
at the centered s cut both amplitudes vanish. At the homotopy join
the two definitions of H agree. On each smooth piece, derivative
bounds for each A_i are at most 4pi in r and 9pi in s. These
matching values make A globally Lipschitz on the periodic square.

Conjugation preserves the inner product, hence, pointwise,

```text
<A_0,A_1>=0,       |A_0|^2=|A_1|^2=f(s)^2.                (10)
```

Let `a_N(x)=A(x_0/N,x_1/N)/(4N)`. The actual centered fine
parameter v_0 used in (2) differs from a_N by O_L(N^(-2)) in
l-infinity. Indeed its horizontal phase changes by at most
`2pi c/N`, and its vertical amplitude by at most `pi c/N`, where
c=(L-1)/2, before division by 4N. These bounds include the periodic
cut and are unchanged by conjugation. The original coarse parameter
is exactly `b(X)=L a_N(LX)`, by `h_N(LX)=h_M(X)`.

Freeze these parameters at each coarse root LX in (5). Replacing
the actual z by constant parameters `(a_N(LX),L a_N(LX))` in
that cell changes a quadratic coefficient evaluation by at most
`C N^(-3)` times its first spatial moment: one factor is O(N^(-1)),
and the change in the other is at most
`C N^(-2)(1+distance from LX)`. Summing the bounded moments in
(4) and then the M^4 cells gives

```text
Q_M(1;v_0,b)=sum_X q_M(a_N(LX))+O_(L,J,K)(M).              (11)
```

This freezes the parameters of the exact vector field (2), not an
assumed equality Y(1)=v_0. In general the latter is false:
`Y(1)=v_0+R_0[b-Bv_0]`. The full inverse and its fine spectator
aliases remain in the kernel argument.

Equation (10) kills the mixed terms of (7) in (11). For even M,
the discrete average of `2cos(pi s_c)^2` is exactly one. Including
the two spectator coordinates therefore gives

```text
sum_X sum_i |a_N,i(LX)|^2=M^2/(16L^2),
Q_M(1;v_0,b)=v_M M^2/(16L^2)+O_(L,J,K)(M).                (12)
```

**Pairing controls the nonzero-background contribution.** Along the
flow of the same autonomous vector field Y, the exact symmetric
integral identity for the logarithmic Jacobian is

```text
Vpair_M(U)=(1/2) integral_(-1)^1
              (1-|tau|) Q_M(Phi_tau U;v_0,b) d tau.        (13)
```

This follows by twice integrating
`d/dtau log J_(Phi_tau)(U)=D(Phi_tau U)`. The first-divergence
term cancels in the pair; it need not vanish at a nontrivial input.
The two maps are inverse flows of Y, not an arbitrary pair of
separately chosen perturbations.

The fixed gauge gives `||U_N^h-1||_infinity=O(N^(-1))`.
The parameters and Y are O(M^(-1)), so the entire |tau|<=1
trajectory remains O(M^(-1)) from identity at fixed shape. Equations
(6), (12) and (13) prove (1), including its O(M) remainder.
No differentiation of the nonsmooth macroscopic joins is required;
the argument uses only their Lipschitz bound.

There is also a uniform local-chart consequence. Choose a sufficiently
small epsilon_*(L,J,K)>0. For large M, trajectories starting in
`||U-1||_infinity<epsilon_*` stay in a slightly larger strict-branch
neighborhood. In (6) the error is at most `C epsilon_* M^2`,
whereas (12) has positive leading coefficient. Decreasing epsilon_*
and then increasing M if necessary proves

```text
Vpair_M(U)>=v_(L,J) M^2/(64L^2)
      whenever ||U-1||_infinity<epsilon_*.                (14)
```

Neither epsilon_* nor this onset is estimated uniformly in a changing
shape. The original exponentially large inverse constants still matter.

**What this supplies for a density transport.** The earlier corrected
lift has paired fine action gain at least 11/384 on U_N^h, eventually
at fixed shape. For a bare Wilson source at beta>0, its paired
source-plus-volume log ratio at this background is consequently at
least

```text
11 beta/384+v_(L,J) M^2/(64L^2),                          (15)
```

for sufficiently large M. This is a deterministic statement about
the chosen background and its original exact lift.

A precise local event version also follows. Extend Y smoothly to a
global vector field with a cutoff equal to one on the trajectories
used in (14). Let G_M(U) be its paired action gain. For the fixed-chart
event
`E={||U-1||_infinity<epsilon_*, G_M(U)>=gamma}`, gamma>0,
Cauchy--Schwarz and the two global change-of-variables identities give

```text
E_(mu_beta) exp(beta G_M+Vpair_M)<=1,
mu_beta(E)<=exp(-beta gamma-v_(L,J) M^2/(64L^2)).           (16)
```

For example gamma=11/768 makes E contain the gauged background
and an open neighborhood for large M. Equation (16) is a bare-Wilson
bound in one fixed chart. It is not a gauge-orbit covering estimate
or a typical-fluctuation statement. The cutoff changes the flow outside
the chart; a later RG input/tag transport must retain that outside
region and any failure of exact prediction matching there.

For an actual evolved source F, the same change of variables instead
contains the paired `log F(Phi_tau U)-log F(U)`. Its cost along this
varying flux lift is not bounded here. The preceding two-seam identity
controls the form of the source term on the constant commuting path;
it cannot be substituted unchanged for this nonconstant escape.

The [slow-volume diagnostic](../../scripts/probe_yang_mills_slow_lift_volume.py)
and [record](../../data/yang_mills_slow_lift_volume_diagnostic.json) check
the periodic Lipschitz and centering estimates, pointwise color
orthogonality, and the exact norm sum in (12). They solve the original
flat correction with all L^4 aliases, including fine spectator aliases,
and test the constant-direction trace tensor. Small frequency grids are
explicitly periodized algebra probes that do not satisfy the original
calendar buffer. A separate power-map comparison has a negative
single-sign log Jacobian but a positive paired one, illustrating why
pairing must be retained. The original nonlinear flow's Jacobian has
not been numerically integrated; (1) and (14) are analytic locality
arguments, not numerical certificates or new Lean endpoints.

The remaining work is the actual evolved density cost, probability
coverage and gauge selection for these local charts, uniform control
along the calendar, and the full retained-background class. A positive
local paired Jacobian does not establish physical-time exponential
decay or the mass gap.

### Small coupling controls the actual commuting source cost

The source-seam condition can be proved for the actual output law in
an explicit regime: **0<alpha<1/4**. No mixing assumption on the input
or on its tags is required. Alpha is the noise parameter of the
transition that produced the source density; it is not the coupling
of the next block. This is a finite-lattice analytic result, not a
verification of that gate along the original Selected calendar.

**Introduce gauges without changing the input law.** Let rho be the
actual prediction law Q on the N^4 torus, including all original
input and `StepData.likelihood` weights. Its gauge invariance follows
from the original input invariance and predictor covariance. With
probability Haar at every site, define

```text
k_alpha(V|Q)=H(alpha)^(-4N^4) exp(alpha sum_e <V_e,Q_e>),
F_Q(V)=integral dg k_alpha(V|Q^g),
F(V)=integral rho(dQ) F_Q(V),
Q^g_(x,j)=g_x Q_(x,j) g_(x+e_j)^(-1).                    (1)
```

The last equality is exact: averaging a gauge-invariant prediction
law over independent site gauges leaves it unchanged. Equivalently,
it follows by averaging the gauge-invariant original output F over
its observed gauge orbit. No orbit representative, replacement prior,
or conditioning away of tags is used. Each component F_Q is itself
positive, smooth, and gauge invariant in V. Its conditional gauge law is

```text
nu_(Q,V)(dg) proportional to
 exp(alpha sum_e <V_e,Q^g_e>) product_x dg_x.              (2)
```

For fixed Q and V this is a nearest-neighbor spin measure on SU2
sites. The fields may be arbitrary and frustrated. Only the bounded
nearest-neighbor interaction and the value of alpha enter the bound.

**A sharper single-site influence bound.** Identify SU2 with S^3.
Every single-site conditional in (2) has density
`p_h(g)=exp(<h,g>)/H(|h|)`. Changing one neighbor changes h by a
vector of length at most 2 alpha. For N>=3 each site has eight
distinct neighbors.

The covariance matrix of p_h is bounded above by I/4, uniformly in h.
Here is an elementary proof with the normalization retained. Put
`A(r)=H'(r)/H(r)=I_2(r)/I_1(r)` for r>0. The radial and transverse
covariance eigenvalues are A'(r) and A(r)/r, respectively. The series

```text
H(r)=sum_(k>=0) r^(2k)/(4^k k! (k+1)!)
```

shows H'(r)/r<=H(r)/4 coefficient by coefficient: the coefficient
ratio is 2/(k+2). Thus A(r)/r<=1/4. To compare the radial eigenvalue,
use the Riccati equation `A'=1-3A/r-A^2` and the lower barrier

```text
b(r)=r/(2+sqrt(4+r^2)),       1-4b/r-b^2=0.
```

Near zero, A=r/4-r^3/96+O(r^5), whereas
b=r/4-r^3/64+O(r^5), so A>b. At a first downward crossing A=b,
the Riccati equation would give A'=b/r>b', a contradiction.
Consequently A>=b and `A'-A/r=1-4A/r-A^2<=0`. At r=0 both
eigenvalues equal 1/4 by continuity. This proves the covariance bound.

Along a straight path from h to h', differentiation of its density gives

```text
||d p_(h+s(h'-h))/ds||_TV
 = (1/2) E |<h'-h,g-E g>| <= |h'-h|/4.
```

Total variation here is half the L1 distance. Integration therefore
bounds the single-neighbor influence by alpha/2. On the four-dimensional
torus a dominating influence matrix and its row sum are

```text
C=(alpha/2) Adj,        q=4 alpha<1,
D=(I-C)^(-1)=sum_(n>=0) C^n.                             (3)
```

The comparison theorem used here is Corollary 2.6 of
[Rebeschini and van Handel, Comparison Theorems for Gibbs Measures](https://arxiv.org/html/1308.4117v1#S2.SS3).
Its total-variation version applies to the finite set of sites and
these positive conditional densities. The row sum q<1 supplies its
convergence condition. The following constants and applications are
derived here.

Let osc_x f be the oscillation when only site x changes. Tilting (2)
by exp(epsilon g) changes its conditional at site y by total variation
at most `tanh(|epsilon| osc_y(g)/4)`. To see the factor 1/4,
if the likelihood ratio before normalization lies in [a,b], its total
variation is at most `(b-m)(m-a)/((b-a)m)`, where m is its mean.
Maximizing at m=sqrt(ab) gives tanh(log(b/a)/4).
Apply the comparison theorem with the original C and divide by
|epsilon|, then let epsilon tend to zero. Boundedness in finite volume
justifies differentiation and yields

```text
|Cov_nu(f,g)| <= (1/4) sum_(x,y) osc_x(f) D_(x,y) osc_y(g). (4)
```

**Sum the seams before estimating the tail.** On the commuting path
V_t of the source-seam section, let J_r be the same plane current,
now using Q^g in each component posterior (2). Its oscillation at a
site is at most 2 and is zero outside the two endpoint planes
S_r={x:x_0=r or r+1}. Choose r=0 and s=floor(N/2), N>=4. Their
minimum graph distance is d_N=floor(N/2)-1. Since |S_r|=2N^3 and
each row of C^n sums to q^n, (4) gives

```text
|Cov_(nu_(Q,V_t))(J_r,J_s)|
 <=sum_(x in S_r,y in S_s) D_(x,y)
 <=2 N^3 q^d_N/(1-q)=:B_N(alpha).                       (5)
```

There is no extra factor for the number of sites in S_s: it is already
summed in the row of D. This estimate is uniform in Q and t.

For ell_Q(t)=log F_Q(V_t), the exact one- and two-seam identities are

```text
ell_Q'(t)=alpha N E_(nu_(Q,V_t)) J_r,    every r,
ell_Q''(t)=alpha^2 N^2 Cov_(nu_(Q,V_t))(J_r,J_s), r!=s.   (6)
```

Global conjugation reverses k, so ell_Q is even. Integrating (5)--(6)
from zero to eta_N=1/(4N) proves, for every Q,

```text
|ell_Q(eta_N)-ell_Q(0)|
 <=alpha^2 B_N(alpha)/32
 =alpha^2 N^3 q^d_N/[16(1-q)]=:epsilon_N(alpha).          (7)
```

Integrate the two component ratio inequalities against
`rho(dQ)F_Q(1)`. They immediately give the **actual-law** bound

```text
|log F(V_(eta_N))-log F(1)|<=epsilon_N(alpha).             (8)
```

This tends to zero at fixed alpha<1/4, uniformly over all such original
input laws. The convergence is also uniform for 0<=alpha<=alpha_*<1/4,
using q_*=4 alpha_* in the upper bound. At alpha=0, F is exactly constant.

There is a separate useful one-sided statement about the actual
posterior currents. Its auxiliary Q-posterior has weights proportional
to rho(dQ)F_Q(V_t). Conditional seam means in (6) are identical for
every r, including for an inhomogeneous Q. The total covariance is
therefore

```text
Cov_actual(J_r,J_s)
 =E_Q Cov_(nu_(Q,V_t))(J_r,J_s)
   +Var_Q(E_(nu_(Q,V_t)) J_r)
 >=-B_N(alpha).                                         (9)
```

The enlarged representation has the same prediction posterior as the
original gauge-invariant law, so no actual latent weight is lost in
(9). In particular the earlier normalized target satisfies
`chi_N^-<=2N q^d_N/(1-q)`. We do not infer an absolute actual-posterior
covariance bound from (5): between-component correlations can remain.

For a following fixed block shape L,J,K, (8) makes the actual source
cost negligible compared with the already proved commuting volume
term `v_(L,J) N^2/(32L^4)+O_(L,J,K)(1)`. This comparison requires the
**preceding** noise alpha to satisfy the gate. It does not show that
the construction's weak-coupling ultraviolet regime satisfies it.

### Small coupling also controls the paired slow flux source cost

The auxiliary estimate gives more than the flat seam bound. At the
same fixed gate `0<=alpha<=alpha_*<1/4`, the original varying flux
lift has a controlled **paired** actual-source cost in a sufficiently
small fixed chart. Combined with its positive paired volume, this
closes that local density-and-volume comparison in this regime.
All constants below may depend on alpha_* and the fixed L,J,K.

**Uniform derivatives for each component, before mixing.** Use real
link coordinates U_e=exp(u_e), |u_e|<epsilon_0, with imaginary
quaternions identified with R^3, and write
`l_Q(u)=log F_Q(exp u)`, `H_Q(u)=D^2 l_Q(u)`.
Uniformly in Q,N,u, the covariance estimate above implies

```text
sup_e sum_f exp(c d(e,f)) ||H_Q(u)_(e,f)|| <= C,
sup_e sum_(f,h) ||partial_h H_Q(u)_(e,f)|| <= C.           (10)
```

Here d uses periodic base-site distance; including endpoints changes
only a fixed constant. In (3) we may dominate all influences by
`C_*=(alpha_*/2) Adj`, so c>0 and C are independent of alpha and N.

For completeness, the third derivative in (10) does not require an
additional correlation assumption. Derivatives of the exponent in
(2) are bounded single-link functions of its two endpoint spins;
a derivative involving two different links is zero. The log-partition
Hessian is the expectation of the second exponent derivative plus
the covariance of its first derivatives. Its third derivative is
the expectation of the third exponent derivative, three covariances
of first and second derivatives, and the third cumulant of first
derivatives. Coincident-link terms obey the same bound by (4).

For three bounded single-link functions f,g,h, the identity

```text
kappa_3(f,g,h)
 =Cov(fg,h)-E(f) Cov(g,h)-E(g) Cov(f,h)
```

and (4) give exponential decay when h is separated from the other two.
Choose a pair of link bases realizing the largest distance R. One of
them is at distance at least R/2 from the third base, so it is separated
from both other links, up to their bounded endpoint diameters.
Permuting the cumulant thus bounds it by C exp(-cR). For a fixed first
link there are at most C(1+R)^8 pairs of other links within radius R,
uniformly on the torus. This proves the summability of the third
derivative in (10). In particular,

```text
||H_Q(u)-H_Q(0)||_(row l1)<=C ||u||_infinity.             (11)
```

These are component estimates. No decay assertion for derivatives
of the logarithm of the Q-mixture is being assumed.

**Gauge symmetry cancels a locally constant tangent.** Gauge invariance
of F_Q under constant site conjugations implies Dl_Q(0)=0. Differentiate
its full site-gauge invariance once more at zero to obtain

```text
H_Q(0) grad(phi)=0                                      (12)
```

for every periodic site Lie-algebra field phi. The derivative of the
gauge vector field contributes nothing because Dl_Q(0)=0.
Although a constant link tangent need not be a periodic gradient,
it is one in a ball of radius proportional to N. For a row based at e,
take a site field equal to a lifted coordinate times a fixed color
in that ball, taper it to zero before reaching the periodic cut,
and use a cutoff whose derivative is O(1/N). Its gradient is uniformly
bounded and equals the chosen constant direction/color near e.
Equations (10) and (12) then give, for every such constant field a,

```text
|(H_Q(0) a)_e|<=C exp(-cN) |a|.                         (13)
```

This is a rowwise conclusion and does not require translation
invariance of Q. It uses a periodic cutoff gauge, not a nonperiodic
gauge transformation on the physical lattice.

Let a_N be the slowly varying fine tangent from the preceding
slow-volume section, with `a_(x,j)=A_j(x/N)/(4N)`. Its periodic
Lipschitz bound gives size O(1/N) and variation O((1+d)/N^2).
Freeze its four direction values at the base of a row, apply (13),
and use the first spatial moment in (10) for the difference. Hence

```text
||H_Q(0) a_N||_infinity<=C/N^2.                          (14)
```

**Retain the actual corrected lift.** Write the coordinate velocity
of the original canonical lift as y(u;z), with the same fine/coarse
parameters z as in the slow-volume proof. They have size O(1/N).
That proof's weighted locality of T and its field derivatives implies

```text
y(0;z)=a_N+O_(L,J,K)(N^(-2)).                            (15)
```

To verify (15), freeze z at a fine row's coarse cell. Its constant
fine parameter a and coarse parameter La satisfy B a=La, so the
canonical correction is exactly zero for those frozen parameters.
The weighted first moment of T controls the error in unfreezing by
O(N^(-2)); the centered fine parameter already differs from a_N by
that amount. This argument keeps every fine alias. It does not
identify y(0;z) with the uncorrected centered parameter exactly.

For a starting point ||u||_infinity<=epsilon in the strict branch
chart, the coordinate flow u_tau, |tau|<=1, consequently satisfies

```text
||u_tau||_infinity<=epsilon+C/N,
||y(u_tau;z)||_infinity<=C/N,
||y(u_tau;z)-y(0;z)||_infinity<=C(epsilon+1/N)/N,
||d y(u_tau;z)/d tau||_infinity<=C/N^2.                  (16)
```

These follow from the fixed-shape derivative bounds for T and the
smooth local change from invariant to logarithmic coordinates. Reduce
the chart once so the complete trajectories stay in the strict branch.
From (10)--(16),

```text
||H_Q(u_tau)y(u_tau;z)||_infinity<=C(N^(-2)+epsilon/N),
||Dl_Q(u_tau)||_infinity<=C(epsilon+1/N).
```

There are 4N^4 link blocks. For h_Q(tau)=l_Q(u_tau), its exact second
derivative is therefore bounded by

```text
h_Q''=y^T H_Q(u_tau)y+Dl_Q(u_tau) dot (d y/d tau),
|h_Q''(tau)|<=C(N+epsilon N^2),                         (17)
```

uniformly in Q and in the starting point of the chart. At the gauged
flux background ||u||=O(1/N), the bound is simply CN. The acceleration
term in (17) is retained; the flow is not being replaced by a straight
or uncorrected rotation.

**Mix only after taking the paired lower bound.** Define the actual
paired log-density change

```text
P_F(U)=[log F(Phi_+ U)+log F(Phi_- U)-2 log F(U)]/2.
```

Twice integrating (17) bounds the absolute component paired change
by C(N+epsilon N^2). At the same starting U, the ratio for each flow
is the expectation of its component ratio under
`w_U(dQ)=rho(dQ) F_Q(U)/F(U)`. Apply Jensen separately to the two
logarithms and then add. Both use this identical w_U, so

```text
P_F(U)>=-C(N+epsilon N^2),
P_F(U_N^h)>=-CN.                                        (18)
```

This is the actual original source density, with all its latent
weights. It is a one-sided paired estimate; no uniform locality of
the logarithm of an arbitrary mixture is required.

The preceding positive-volume theorem now implies at the background

```text
P_F(U_N^h)+Vpair_M(U_N^h)
 >=v_(L,J) N^2/(32L^4)-C N,     N=LM.                   (19)
```

It also gave `Vpair_M(U)>=v_(L,J) N^2/(64L^4)` throughout a small
fixed chart. First choose epsilon so that the epsilon N^2 term in
(18) is at most `v_(L,J) N^2/(256L^4)`, and then take N large enough
for the CN term to have the same bound. Shrinking the previous chart
if necessary gives

```text
P_F(U)+Vpair_M(U)>=v_(L,J) N^2/(128L^4)>0.                (20)
```

For example, extend the lift smoothly to a global vector field with
a cutoff equal to one along these trajectories. Its two global flows
are diffeomorphisms. Cauchy--Schwarz and change of variables give,
for the normalized actual measure mu_F=F dHaar,

```text
E_(mu_F) exp(P_F+Vpair_M)<=1,
mu_F({||log U||_infinity<epsilon})
 <=exp(-v_(L,J) N^2/(128L^4)).                           (21)
```

This is a bound for one fixed gauge chart. It says nothing by itself
about the union of its gauge images or about coverage of typical
fluctuations. The cutoff extension does not match the predictor away
from this chart, and no claim about such matching is needed for (21).

The [gauge-posterior diagnostic](../../scripts/probe_yang_mills_gauge_posterior_mixing.py)
and [record](../../data/yang_mills_gauge_posterior_mixing_diagnostic.json)
check the SU2 covariance eigenvalues by independent Haar quadrature,
the single-neighbor total variation estimate, continuous cycle orbit
integrals and their mixture covariance decomposition, and the full
four-dimensional periodic resolvent summed over seam endpoints.
The cycle integrals are comparisons, not the actual RG posterior;
the resolvent is an influence bound, not a measured covariance.
The nonlinear slow-flow source estimate (18) is an analytic consequence
of locality and gauge symmetry, not a numerically integrated trajectory
or a new Lean theorem.

What remains is substantial: establish a usable estimate at the actual
noise couplings, control changing block shapes and branch charts along
the calendar, retain backgrounds outside this local chart, and derive
the physical-time decay estimate on a sufficiently rich state class.
Neither (8) nor (20) supplies a positive continuum mass or closes any
full-target requirement in the ledger.

### A narrowing alias transition gives an explicit volume lower bound

The positive commuting volume coefficient has a quantitative lower
bound, uniform in both shape parameters:

```text
v_(L,J) >= c_0 L^2 J,
c_0=9/(128 pi^2 log 8)>0,
odd L>=3, J>=9.                                         (1)
```

The original gauge-frame row is retained. The proof uses the movement
of three physical projector directions between neighboring aliases;
the remaining one-dimensional row cannot cancel their trace change.
No numerical integration is used to prove (1). The finite-period
volume expansion still has constants depending on L,J,K, and its
application to a lift retains the original strict branch hypotheses.

**Separate physical rows without replacing the frame.** Keep all L^4
aliases `q_a=(k+2pi a)/L` and the original symbol

```text
B(q)=diag_j[W(q) s_j(q)]-d_c(k) m(q),
s_j(q)=sum_(r=0)^(L-1) exp(i r q_j),
W(q)=product_j u_L(q_j)^J,
u_L(t)=sin(Lt/2)/(L sin(t/2)),
d_c(k)_j=exp(i k_j)-1.                                  (2)
```

The removable zeros have their original limits. L is odd, so u_L is
the real characteristic function of the centered uniform L-block.
The original frame mean m includes all route permutations and patch
weights. Let T be any 3-by-4 matrix with orthonormal rows satisfying
`T d_c=0`. On the frequency region below d_c is nonzero. Exactly,

```text
T B(q_a)=W(q_a) T diag_j s_j(q_a)=:M_a.                  (3)
```

Thus the three physical rows have a simple formula even when the
remaining original frame row is complicated. Concatenate the M_a
and let R be their rank-three orthogonal row projector. Let P be
the rank-four row projector of the full original concatenated symbol
X. Common factors L^(-2) do not affect either projector. Their nested
row spaces give

```text
P=R+g g*,       ||g||=1,       g orthogonal to range R.    (4)
```

The required ranks hold here: the dominant block in (3) is invertible
on the three transverse rows. Also the original gauge identity is
`B(q_a) d_f(q_a)=d_c`, with `d_f(q)_j=exp(i q_j)-1`.
The rows in (3) annihilate each such fine gradient, whereas the
coarse longitudinal row of B does not. That proves the fourth row
is independent, without needing a lower bound on a numerically
computed smallest singular value.

Multiplication by the midpoint phases from the positivity proof
changes P to P_0 by a diagonal unitary conjugation. In particular,
the trace on any single alias's four columns is unchanged.

**A dominant alias has nearly all three physical directions.** Suppose
an alias a_* has the largest |W| and every segment in that alias has
modulus at least 2L/pi. Every segment of every alias has modulus at
most L. For `G=sum_a M_a M_a*`, (3) gives

```text
G >= (4L^2/pi^2) |W(q_(a_*))|^2 I_3,
Tr R_(outside a_*)
 =Tr[G^(-1) sum_(a!=a_*) M_a M_a*]
 <=(3pi^2/4) sum_(a!=a_*) |W(q_a)/W(q_(a_*))|^2.        (5)
```

This bound is on the whole physical row space, not just one selected
vector. For a nearest alias whose wrapped coarse coordinate has
absolute value theta<=pi, the segment bound follows from
`sin(theta/2)>=theta/pi` and `sin(theta/(2L))<=theta/(2L)`.

Fix `k_perp in [-pi/2,pi/2]^3` and set

```text
h=pi log 8/J < pi/4,
k_-=pi-h,        k_+=pi+h.                              (6)
```

At k_-, the dominant alias is a_-=0; at k_+, it is
a_+=(L-1,0,0,0), with its first coordinate understood modulo 2pi.
All dominant segments satisfy the lower bound in (5).

We next bound the entire alias sum in (5), without a factor growing
with L. The numerator in the characteristic function (2) has equal
modulus for all aliases in a given direction. At either endpoint,
the closest competing alias in direction zero has one-roll ratio

```text
r(h)=sin((pi-h)/(2L))/sin((pi+h)/(2L)).
```

Its logarithmic derivative is
`-[cot((pi-h)/(2L))+cot((pi+h)/(2L))]/(2L)`.
On 0<=h<=pi/4, the elementary estimate `cot x>=1/(2x)` applies to
both arguments, giving `(log r)'<=-1/pi`. Hence

```text
r(h)^(2J)<=exp(-2Jh/pi)=1/64.                           (7)
```

For the other direction-zero aliases, order their wrapped distances
from zero. At most two lie at each distance level bounded below by
`(2r+3/4)pi`, r>=1. Using sin x<=x in the numerator and
sin x>=2x/pi in the denominator bounds their one-roll ratios by
`pi/(4r+3/2)`. The finite alias list is bounded by the infinite sum

```text
sum_(far direction-zero aliases) ratio^(2J)
 <=2 (2pi/11)^(2J) [1+11/(8(2J-1))] < 1/256.            (8)
```

The bracket follows by bounding a decreasing series by its first
term plus its integral. For each transverse coordinate |k_j|<=pi/2,
the two aliases at level r>=1 have distance at least `(2r-1/2)pi`.
The same argument gives

```text
sum_(nonzero transverse aliases) ratio^(2J)
 <=2 (pi/6)^(2J) [1+3/(4(2J-1))] < 1/256.               (9)
```

These estimates include coordinate zero by continuity. Both final
inequalities follow already at J=9 using pi<22/7; their left sides
decrease with J. They are independent of how many aliases exist.

The four-direction ratio factorizes, so (7)--(9) imply

```text
sum_(a!=a_*) |W(q_a)/W(q_(a_*))|^2
 <=(1+1/64+1/256)(1+1/256)^3-1
 =135401477/4294967296 < 1/30.                           (10)
```

Since pi^2<10, the leakage in (5) is less than 1/4 at both endpoints.

**The original gauge row cannot remove the trace change.** Define
`t(k_0)=Tr_(alias zero) P_0(k_0,k_perp)`. At k_-, (5) gives a
physical contribution greater than 3-1/4. At k_+, the physical
contribution to alias zero is less than 1/4, since alias zero is now
outside the dominant alias. The extra rank-one term in (4) contributes
between zero and one to either alias trace. Therefore, uniformly in
the chosen transverse cube,

```text
t(k_-)-t(k_+)>3/2.                                     (11)
```

This is independent of how the original frame varies in that interval.
It is not an approximation that discards its contribution.

**Convert the change into derivative energy.** The midpoint Fourier
argument proved the integrated inequality

```text
v_(L,J)>=4 integral [||E P_0' E||_HS^2
                    +||(I-E)P_0'(I-E)||_HS^2] dk/(2pi)^4,
prime=L partial_(k_0).                                 (12)
```

It is important to use (12), rather than assume pointwise positivity
of the original volume integrand. The four diagonal entries whose
sum is t all belong to these two diagonal direction blocks. Thus
their squared derivatives bound `L^2 |t'|^2/4` from below. By (11)
and Cauchy--Schwarz on the interval of width 2h,

```text
integral_(pi-h)^(pi+h) |partial_(k_0) t|^2 dk_0
 >= |t(k_+)-t(k_-)|^2/(2h) >=9/(8h).                    (13)
```

Use [0,2pi] for the first Brillouin coordinate, so this interval is
entirely inside it. The transverse cube has volume pi^3. Restrict
the nonnegative right side of (12) to this region. Its normalization
is pi^3/(2pi)^4=1/(16pi), and (13) gives exactly

```text
v_(L,J)>=9L^2/(128pi h)=9L^2J/(128pi^2 log 8),
```

which proves (1) for every odd L>=3 and J>=9.

**An explicit fixed-shape source budget, and its calendar limit.**
For any actual gauge-invariant original noisy source at preceding
coupling alpha>=0, the direct curvature formula in the source-seam
section gives `ell''(t)>=-alpha N^4`. Evenness and eta=1/(4N) imply

```text
log F(V_eta)-log F(1)>=-alpha N^2/32.
```

Combine this with the original commuting lift-volume expansion at
the following fixed shape L,J,K. Under its original branch assumptions,
the actual source-plus-volume ratio satisfies

```text
R_N >= (N^2/32)[c_0 J/L^2-alpha]-C_(L,J,K).              (14)
```

Consequently `alpha<c_0 J/L^2` is now an explicit sufficient condition,
with no small-alpha mixing assumption. For any fixed L and finite
alpha, choosing an integer `J>=max(9,2 alpha L^2/c_0)` makes the
leading bracket at least alpha (strictly positive when alpha>0).
For alpha=0 any J>=9 suffices. This is a numerical shape prescription
conditional on the original branch hypotheses, followed by the
large-period limit at that fixed shape. It supplies no uniform bound
on the remainder or the chart size as the shape changes.

In fact, holding L fixed while J tends to infinity violates the
original calendar. In pinned `YM/RG/History.lean`, `Calendar.Fits.logCost`
requires, at a step with J=`Calendar.J(m+1)` and L=`schedule.block m`,

```text
log(1+p.paths+p.width^(-1)+p.columns+p.clip.relaxation
      +p.supportExponent)/log L <=1/J^2,
p=Calendar.params(m+1).
```

The original Stage conditions give p.columns>=1 and positivity of
the other terms. Positivity of p.clip.relaxation also follows from
`12<=p.clip.relaxation*p.width` and p.width>0. The logarithm's
argument is therefore greater than two. Since L>=3, this implies

```text
log L>J^2 log 2,          L>2^(J^2).                     (15)
```

`Fits.deep` sends J to infinity. Thus the explicit sufficient threshold
provided by (14) obeys

```text
c_0 J/L^2 < c_0 J/4^(J^2) ->0.                          (16)
```

It cannot establish (14)'s positive margin along that calendar even
for a fixed positive alpha. Equation (16) is **not** an upper bound on
the actual coefficient v_(L,J)/L^4. It shows the limitation of this
guaranteed lower bound; a stronger volume estimate or an improved
actual-source estimate could still succeed. It would be incorrect
to vary J at fixed L and declare the original calendar obstruction
removed.

The [volume-growth diagnostic](../../scripts/probe_yang_mills_volume_growth.py)
and [record](../../data/yang_mills_volume_growth_diagnostic.json) check
the rational tail constants, the characteristic-function evaluation
against the existing original symbol, all-alias physical leakage,
the retained original frame's trace change, and discrete versions of
the endpoint energy inequality. They also evaluate the sufficient
fixed-shape budgets and the separate calendar limitation.

For larger J, direct SVD of the original symbol can lose its exponentially
small physical rows. The diagnostic instead constructs those rows by
the exact identity (3), rescales them by one common factor, and then
orthogonalizes the original gauge row against them. It compares with
direct SVD where that calculation still resolves the transverse rows;
unresolved comparisons are explicitly marked. Repeated convolution
also accumulates roundoff in the roll normalization, so the same
original roll law is evaluated through its exact characteristic
function. Neither numerical issue changes the predictor or the proof.

The actual varying-flux source cost at unrestricted alpha, calendar
uniform remainders, branch and gauge-chart coverage, and physical-time
exponential decay remain open. No new Lean endpoint or full-target
requirement is closed by (1).

### The original representation controls flat source costs at all couplings

The original `Rep.Lawful` bounds give a source estimate that does not
require small alpha or a new mixing hypothesis. It is conditional on
the represented density being the actual law, as supplied by
`History.Selected`. Work on an allowed torus of side N>=4.
The argument does not construct such a history.

The relevant pinned definitions are in `YM/RG/History.lean`,
`Activities.lean`, `Masks.lean`, `PathActions.lean`, and
`YM/Lattice/Support.lean`. Write the actual normalized density as

```text
F(U)=Z^(-1) exp(v N^4-path.inChannels(U)-activities.additive(U))
                 *activities.gas(U).                    (1)
```

At this level let `t=p.threshold>0`, `s=p.supportExponent>0`,
`B=p.B>=1`, and let delta be the regular-activity allowance.
The original `EBound` supplies nonnegative b_i, an anchor o_i in
each support X_i, and

```text
|E_i(U)|<=b_i whenever U is healthy on X_i,
sum_(i:o_i=x) exp(s coverNumber(B,X_i)) b_i <=delta,       (2)
```

with absolute summability. Each unmasked E_i is gauge invariant,
depends only on links with both endpoints in X_i, and satisfies
`E_i(1)=0`. These are existing clauses of `RegularFamily` and
`BudgetPoint.Regular`, not extra assumptions about the source.

**The native connected cover controls the anchored diameter.** If K
native B-balls have connected union and cover a support containing
o and x, then

```text
separation(o,x)<=(2B+1)K-1.                              (3)
```

Indeed, follow a nearest-neighbor path in the union and assign each
visited site to a covering ball. Consecutive assigned centers are at
distance at most 2B+1. The center graph is connected, so a simple path
between the endpoint balls uses at most K-1 steps. The two endpoint
distances add at most 2B. This uses the original max-distance grid
connectivity, including its periodic metric. Apply (3) to the realized
minimum cover from `coverNumber_realized`.

If X_i fails the original anchored `Nonwrapping` condition, it contains
x with `separation(o_i,x)>=N/10`. Thus

```text
coverNumber(B,X_i)>=N/[10(2B+1)].                        (4)
```

**Short regular activities vanish on every flat field.** Suppose all
plaquette holonomies of U equal one. On a nonwrapping support, use
the centered lift about o_i and coordinate-path transport from the
anchor as a site gauge. Any internal edge residual is the holonomy
of a cover-closed loop inside the local chart. Filling that loop by
plaquettes makes it exactly one. Extend the site gauge arbitrarily
outside the chart. Gauge invariance and `LocalOn X_i` then imply

```text
E_i(U)=E_i(1)=0 whenever Nonwrapping(X_i,o_i).             (5)
```

The gauge is a valid periodic site function. It only flattens the
links read by this one payload. Global winding holonomies have not
been set to one or discarded.

On a flat U, every flag is absent. The original theorem
`Activities.gas_one` therefore makes the full forced gas exactly one.
Every transported curvature slot is zero, so the clipped base term,
all row terms, and all quadratic, cubic and quartic path atoms vanish,
including after the signed-channel average. All masks are healthy.
The same facts hold at identity. Consequently (1) gives the exact formula

```text
log F(U)-log F(1)=-sum_(i not Nonwrapping) E_i(U).         (6)
```

Use (2)--(4), sum over all N^4 anchors, and retain the absolute
activity series. For every flat field, including every V_tau on
the commuting path and arbitrary tau,

```text
|log F(U)-log F(1)|
 <=delta N^4 exp[-s N/(10(2B+1))]=:Psi_N.                 (7)
```

This estimates the actual represented density, including its original
path terms, regular activities, and gas. It neither replaces it by
a Wilson law nor takes logarithms term by term inside the gas. The
gas is evaluated exactly on this all-good domain before taking the log.

**The bound survives the actual Selected calendar.** Conditional on
Selected, `Conv.vac` and `Conv.good` identify the parameters in (7):

```text
B_m=ceil((log hatBeta_m)^2),
delta_m=hatBeta_m^(-11/10)<=1,
s_m=(Calendar.params m).supportExponent >=s_0>0.         (8)
```

The last inequality uses `Fits.deepExp` and the positive initial
support exponent. Put D_m=`schedule.denominator m`. The fixed calendar
has `hatBeta_m=bar+slopeConstant log D_m`, so
`B_m=O(1+(log log D_m)^2)`. Every allowed period gives
`N=period(p) D_m>=4D_m`.

For large m, the function `N^4 exp[-s_0 N/(10(2B_m+1))]` is decreasing
throughout N>=4D_m: its logarithmic derivative is
`4/N-s_0/[10(2B_m+1)]`. Substituting N=4D_m therefore proves

```text
sup_(p,H>=m) sup_(U flat)
 |log F_(H,p,m)(U)-log F_(H,p,m)(1)| ->0 as m->infinity.   (9)
```

Here F is the normalized actual represented law. The bound is uniform
in finer starting depth H because the original caps in (8) depend only
on the level and calendar. At a fixed level it also tends to zero as
the physical period grows. No bound on the preceding noise alpha is
required. This is a spatial finite-volume source estimate; it is not
an imaginary-time correlation estimate or a mass-gap theorem.

### Small curvature controls the original represented source along the flux lift

The same activity budget gives a bound beyond exactly flat fields.
Specialize to the original normalized SU2 colors. Suppose

```text
sup_(plaquettes f) chord(U_f)<=epsilon<=t,
0<epsilon,       0<t<=1,
r=min(N/20, sqrt(t/(2048 epsilon)))>=1.                  (10)
```

Let d=`clip.direct`, let C be the original row/cubic/quartic cap in
`PathData.Bounds`, let Lambda be its quadratic-loop cap, and assume
the represented beta is nonnegative. Keep s,B,delta from (2).
Then the actual normalized density satisfies

```text
|log F(U)-log F(1)| <=
 N^4 { [3 beta(d+C^2)+Lambda] epsilon^2
        +beta C(epsilon^3+epsilon^4)
        +8192 delta epsilon^2/t^2
        +delta exp[-s r/(2B+1)] }.                       (11)
```

All constants in this estimate are explicit original representation
parameters. No auxiliary high-temperature condition is used.

**Gauge a short payload, then keep the interpolation healthy.** Split
regular labels according to whether every vertex of X_i is at distance
less than r from its original anchor. For a short label, use coordinate
transport on that lifted chart. At an internal edge based at x, with
`a=separation(x,o_i)`, its residual loop has length at most
`8(a+1)`. Sorting its steps and cancelling reverse pairs fills it with
at most `64(a+1)^2` plaquettes. Bi-invariance and the triangle inequality
therefore give

```text
chord((U^g)_e)<=64 epsilon (1+a)^2.                      (12)
```

The original normalized SU2 norm is the Euclidean imaginary-quaternion
norm. For a group element of chord at most 1/8 its principal logarithm
has norm at most twice its chord. Set A_e equal to that logarithm on
internal edges of X_i and zero elsewhere. By (10),

```text
||A_e||<=128 epsilon (1+separation(e.base,o_i))^2,
||A||_infinity<=128 epsilon (r+1)^2<=t/4.                 (13)
```

To check the last inequality, use r>=1 and
`r^2<=t/(2048 epsilon)`. Equation (12) then lies within the stated
logarithm chart. The zero extension includes boundary edges; no
uncontrolled interpolation across the support boundary is omitted.
Every plaquette of `U_z=increment(1,z A)`, 0<=z<=1, has chord at most
`4||A||_infinity<=t`. Hence every U_z is globally healthy, including
the flags inspected at sites bordering X_i. On the internal edges,
U_1 agrees with U^g, so gauge invariance and locality give
`E_i(U)=E_i(U_1)`.

The global first derivative of E_i at identity is zero. To see this,
use constant site conjugations: its derivative in any individual link
color must be an invariant linear functional for the adjoint SU2
action, and that action has no nonzero fixed vector. This uses the
original smooth unmasked representative at the healthy identity.

Set `lambda=128 epsilon/t`. Since p.power>=2, (13) implies that
A/lambda satisfies the original `p.dirBound o_i` on **every** edge.
The `supBounds` clause for two ordered left derivatives, applied along
the healthy interpolation, bounds its scalar second derivative by
`b_i lambda^2`. The exponential increments along a fixed A add exactly,
so no acceleration or change-of-coordinate term is missing here.
Twice integrating, with E_i(1)=0 and its first derivative zero, gives

```text
|E_i(U)| <= b_i lambda^2/2
          =8192 b_i epsilon^2/t^2.                       (14)
```

No use of the additional affine-Hessian cancellation is necessary
for this bound. Long labels have a vertex at distance at least r,
so (3) gives `coverNumber(B,X_i)>=r/(2B+1)`. Their zeroth-order
bound in (2) applies directly to the original healthy U. Summing
short and long labels using the same anchored mass budget proves

```text
|activities.additive(U)|
 <=delta N^4 [8192 epsilon^2/t^2+exp(-s r/(2B+1))].        (15)
```

**Bound every original path channel.** All plaquettes have chord at
most t, so all flags vanish, all masks are healthy, and every `kept`
test is true. The clipped base term is on its quadratic branch.
The curvature norm bound and the weighted row cap give
`||ell(U,f)||<=C epsilon`. There are 6N^4 faces. The atom bounds,
using the actual sums of absolute coefficients, are C epsilon^3,
C epsilon^4, and Lambda epsilon^2 per site. Thus

```text
|path.inChannels(U)|
 <=N^4 {[3 beta(d+C^2)+Lambda] epsilon^2
          +beta C(epsilon^3+epsilon^4)}.                 (16)
```

Signed pullbacks preserve the plaquette-chord bound, so averaging
the whole channels does not change (16). The forced gas is again
exactly one. At identity both path and additive terms vanish.
Equations (15)--(16) establish (11), with the normalization and
vacuum constant cancelling in the ratio.

**Apply the bound to the original slow lift at fixed shape.** For
epsilon=a/N^2 with a fixed positive a, define

```text
rho_a=min(1/20, sqrt(t/(2048a))),        r=N rho_a,
K_N(a)=a^2 [3 beta(d+C^2)+Lambda+8192 delta/t^2]
          +beta C(a^3/N^2+a^4/N^4).
```

For N large enough that (10) holds, (11) becomes

```text
|log F(U)-log F(1)|
 <=K_N(a)+delta N^4 exp[-s N rho_a/(2B+1)].               (17)
```

At a fixed represented level, its original caps, threshold, and
beta band are independent of physical period and finer starting
depth. Equation (17) is therefore bounded uniformly in these
variables when a is fixed.

The prior fixed-shape canonical lift has such an a along its entire
gauged flux trajectory. Its invariant velocity satisfies

```text
Y(U_tau;z)=a_N+O_(L,J,K)(N^(-2)),       |tau|<=1,
||a_N||_infinity=O(N^(-1)),
||a_N(x+e_i,j)-a_N(x,j)||=O(N^(-2)).                     (18)
```

Indeed, the earlier weighted-locality proof gives the same estimate
at identity, and its field derivatives give an O(N^(-2)) change along
the trajectory since `||U_tau-1||_infinity=O(1/N)`. Invariant and
logarithmic coordinate velocities differ by O(N^(-2)) here.
Differentiate a plaquette product along the actual flow. Its linear
part is the difference of neighboring velocities, bounded by (18);
the transports of those velocities contribute at most
`C||U_tau-1||_infinity ||Y||_infinity=O(N^(-2))`.
The starting flux plaquettes also have chord O(N^(-2)). Integrating
for |tau|<=1 proves

```text
sup_(tau,f) chord((Phi_tau U_N^h)_f)
 <=a_(L,J,K)/N^2                                       (19)
```

for a finite constant depending on the fixed shape and branch.
The flow is the original corrected one; its predictor correction
and fine aliases have not been removed.

Use (17) at both endpoints and at the starting flux field, with the
same a from (19). The paired actual source term therefore obeys

```text
|P_F(U_N^h)|
 <=2 K_N(a)+2 delta N^4 exp[-s N rho_a/(2B+1)]=O(1)       (20)
```

at that fixed level and shape, uniformly over represented finer
histories and periods. Combining with the earlier volume asymptotic
gives

```text
P_F(U_N^h)+Vpair_M(U_N^h)
 >=v_(L,J) N^2/(32L^4)-O_(L,J,K)(N)-O_(level,a)(1),
N=LM.                                                   (21)
```

This removes the small-alpha gate from this fixed-shape, background
source comparison, conditional on the original Selected representation.
It does not assert a corresponding bound on a fixed-radius chart
of arbitrary fluctuating configurations.

**What can already be said along the changing calendar.** For the
source level m+1 of the next block, let D=D_m and L=L_m. `Fits.logCost`
implies `C<=L^(1/J^2)` for its paths cap, while `metric_zero` gives
0<d<=1. The original caps also imply

```text
beta<=2 hatBeta_(m+1)=O(log D),
delta/t^2=hatBeta_(m+1)^(-1/10)/monitor_(m+1)^2<=1,
Lambda=2 monitor_(m+1)^theta <=2 monitor_(m+1),
monitor_(m+1)=exp((log log hatBeta_(m+1))^2).              (22)
```

Here `Fits.mesh` gives log L=o(log D). If a sequence of curvature
numerators satisfies `log(1+a_m)=o(log D_m)`, (22) makes K_N(a_m)
grow more slowly than every fixed positive power of D, uniformly
over H and allowed periods. Also `t>=hatBeta^(-1/2)`, and the lower
bound s>=s_0>0 still holds. Thus the long-support term in (17) tends
to zero uniformly: its negative exponent grows at least as
`N/D^(o(1))`, while its prefactor is at most N^4. As for (9), the
minimum allowed N is eventually beyond the maximum of that function.

The known positive *leading* volume term is at least
`c_0 J M^2/32`, since N=LM and v>=c_0 L^2 J. With M>=4D, this
dominates the source bound just described. This identifies two
concrete remaining geometric tasks: prove the required growth bound
on the **original** lift numerator a_(L,J,K), and control its volume
remainder and branch neighborhood along the same calendar. Their
current fixed-shape estimates alone do not supply those conclusions.

The [represented-source diagnostic](../../scripts/probe_yang_mills_represented_source.py)
and [record](../../data/yang_mills_represented_source_diagnostic.json)
check the native four-dimensional cover geometry, local flattening
with nontrivial winding holonomy retained, and noncommuting SU2
fields with a healthy logarithmic interpolation including all
support-boundary faces. A quartic plaquette payload checks the
local comparison, while a winding-loop payload illustrates why
the large-support term cannot simply be dropped. The budget
evaluations are parameter comparisons, not a constructed calendar.
No actual Selected density or nonlinear predictor-flow trajectory
is numerically evaluated, and these are not new Lean theorems.

The construction of a Selected history, quantitative calendar
geometry, coverage of the retained fluctuating backgrounds, and
physical-time exponential correlation decay remain unresolved.
The spatial estimates (9) and (20) do not establish a mass gap.

### Polynomial branch bounds and an exponential-in-depth canonical lift bound

The shape dependence in the preceding flux comparison can be bounded.
Fix the original KernelChoices K once, put `R=(J+3)L`, and keep its
selected frames, roll weights, best predictors and canonical all-alias
right inverse. There are finite constants A,c,C_K, independent of
period and shape, such that a common envelope can be chosen as

```text
T(L,J)=C_K (1+R)^A exp(c J),       T>=2.                  (1)
```

After increasing the fixed constants, T bounds the inverse branch
radius, the required inverse spatial decay rates, and the weighted
kernel bounds through three field derivatives of the exact lift.
It also bounds the curvature numerator and volume remainder described
in the next section. The exponents are finite existence bounds;
no useful numerical onset is claimed. This is an analytic argument,
not a new Lean verification. Here are the steps that track the
dependence and exclude hidden exponential-in-patch-volume costs.

**Localize every global minimizing frame.** Write fine links as
`U_e=exp(u_e)`, with `||u||_infinity<=epsilon`, and let
`S=(2R+1)^4` be the number of patch sites. Each coordinate transport
between patch sites has length at most 8R, so its chord is at most
`delta=8R epsilon`. The constant-frame score is at most delta^2/2.
The previously proved minimizing-row bound applies to *every* global
minimizer, including the original classically selected one. If delta
is small, its distance to the normalized mean is at most 4delta.
The pin h_center=1 then gives

```text
max_x chord(h_x)<=8delta,
max_x ||log h_x||<=16delta.                              (2)
```

This uses the incoming and outgoing row terms and the positive self
term in [MinimizingFrameRows.lean](MinimizingFrameRows.lean). It is
not a claim that a numerical stationary solver finds the global minimum.

For pinned log coordinates xi_center=0, the flat score Hessian is

```text
H_0=[(2/S) I_(S-1)-(2/S^2) 11*] tensor I_3,
lambda_min(H_0)=2/S^2.                                  (3)
```

At arbitrary pinned frames with max|xi_x|<=r, not just stationary
frames, a useful quantitative comparison is

```text
||D_xi^2 score_U(exp xi)-H_0||_2 <= (4/S)(delta+2r).       (4)
```

To verify (4), regard a quaternion exponential as a unitary matrix
exponential. Its fixed-order Frechet derivatives have operator norm
at most the product of the direction norms, by the ordered-simplex
integral formula. A pair term contains exp(xi_x), one transport,
and exp(-xi_y). Replacing the transport by 1 costs at most delta;
moving both frame coordinates from zero costs at most 2r. Thus its
second derivative difference on directions eta,zeta is bounded by
`(delta+2r)(|eta_x|+|eta_y|)(|zeta_x|+|zeta_y|)`.
For counting l2 norms,
`average_(x,y)(|eta_x|+|eta_y|)^2<=4||eta||_2^2/S`.
Cauchy--Schwarz proves (4), with the original order average still
of total mass one.

Choose

```text
r_0=1/(32S),       epsilon<=1/(8192 R S).
```

Then delta<=1/(1024S), all global minima lie in the inner log ball
of radius r_0/2 by (2), and throughout the convex product ball of
radius r_0 the perturbation in (4) is at most `65/(256S^2)`.
The Hessian is therefore at least `S^(-2) I`. Strict convexity on
this ball proves uniqueness of the global pinned minimizer.

The actual branch tests also hold on an explicit neighborhood.
A center-rooted axial via has length at most 16R. Selected-frame
connectors have chord at most `2(8delta)+L epsilon<=129R epsilon`.
Their original weighted quaternion mean M satisfies the same bound
on |M-1|; its norm exceeds 3/4 and the unique best predictor is
M/|M|. Its cost is `1-|M|<=|M-1|`. Consequently a sufficient
strict branch radius in link logarithms is

```text
rho_frame=min(1/(8192 R S),
              K.frame_cut/(32R), K.predictor_cut/(1024R)). (5)
```

Its reciprocal is bounded by `C_K(1+R)^5`. All original unused
frame/predictor tags retain their normalized masses on this region.
No claim of global branch uniqueness outside it is needed or made.

**Fixed-order derivatives have polynomial costs.** The pinned Hessian
inverse has l2 norm at most S^2; conversion to l-infinity costs at
most a further square root of 3S. A patch has O(R^4) link and frame
coordinates. Differentiating a transport a fixed number of times
costs at most that power of its length O(R). All site, order, and
roll averages have total mass one, so enumerating L^(4J) rolls is
not an analytic cost.

For example, a sufficiently large `P_0=C(1+R)^40` bounds the pinned
Hessian inverse in l-infinity and all summed joint derivatives of
the score gradient through order four on the preceding ball.
This loose exponent follows by counting at most six local coordinate
indices and five differentiated path factors; their costs are at
most O(R^24) and O(R^5), respectively. Finite color factors enter C.
If Q_r bounds the r-th derivative of the selected log frame, the
implicit differentiation formulas give the sufficient recurrence

```text
Q_r <= C_r P_0^2 (1+sum_(j<r) Q_j)^r,       1<=r<=4.     (6)
```

The term containing the highest frame derivative is isolated using
the Hessian inverse. All other partitions use lower derivatives,
which proves (6) inductively. These four steps produce a polynomial
in R. Normalizing the best mean costs only fixed powers of 4/3.
Products, original roll averages, and conversions between invariant
and logarithmic derivatives preserve polynomial bounds. Thus all
local predictor derivatives through order four, including summed
input indices and finite-overlap column bounds, have a common
polynomial bound P(R). Neither a determinant expansion nor a
dimension-dependent iterative convergence estimate is used.

**Quantify the canonical inverse without changing it.** The earlier
low-alias calculation already gives

```text
H=[1+12pi(J+3)] (pi/2)^(4J+1)/L,
G=B B* >= kappa I,       kappa=L^(-4) H^(-2),
R_0=B*G^(-1).                                            (7)
```

The low alias proves a lower bound; R_0 still uses every fine alias.
The finite-range B has row and column sums bounded by P(R). Choose
`Lambda=1+2P(R)^2`, `g=kappa/Lambda`, and a range bound
`r_G=C(1+R)` for G, in fine lattice units. For
`A_0=I-G/Lambda`, one has `||A_0||_2<=1-g` and 0<g<1.
Each row or column of A_0^n has at most C(1+n r_G)^4 nonzero
entries, also on finite tori where supports can wrap. With
`mu=g/(4r_G)`, row Cauchy--Schwarz therefore gives

```text
||G^(-1)||_mu
 <=(C/Lambda) sum_(n>=0) (1+n r_G)^2 exp(-3gn/4)
 <=(C/Lambda) [4/g+32r_G/g^2+128r_G^2/g^3].             (8)
```

The weighted norm is the maximum row/column norm from the slow-volume
section. We used `(1-g)exp(g/4)<=exp(-3g/4)` and
`1-exp(-3g/4)>=g/4`. Since kappa^(-1) is a polynomial in L,J
times exp(cJ), the same is true of g^(-1), mu^(-1), and (8).
Multiplying by B* proves this bound for the actual R_0.

For `A_U=dP_U P(U)^(-1)`, the local derivative bounds imply

```text
||A_U-B||_mu<=P_1(R)||u||_infinity.
```

The exponential weight on each local derivative support is bounded
because mu R is bounded. Shrink the chart further to
`||u||_infinity<[2P_1(R)||R_0||_mu]^(-1)`. The inverse in

```text
R_U=R_0[I+(A_U-B)R_0]^(-1),
Y(U;v,b)=v+R_U(b-A_U v)=T_U(v,b)                         (9)
```

then converges in the weighted norm with ratio at most 1/2.
Differentiating it up to three times gives finite products of these
inverse factors and local predictor derivatives through order four.
The connecting-tree bound for these products is the one in the
slow-volume proof: each internal index is summed using a weighted
row or column bound, and a connecting tree for a composed term has
length at most the sum of those of its factors. This also sums the
field-derivative indices; tracing an index only restricts the sum.

After decreasing mu by a fixed factor for the finitely many orders,
the weighted kernel bounds for T_U through three derivatives, and
their first spatial moments, all have the form (1). Taking a moment
costs a factor O(mu^(-1)); the reciprocal chart radius has the same
form. There are only finitely many sums and products in this
argument, so their exponents can be absorbed in fixed A,c,C_K.
There is no exp(T) or other iterated exponential loss.

### The flux source and paired volume comparison survives the calendar

Use the original slowly varying parameters, the fixed small-link
gauge of the quantized-flux field, and the original lift (9). Enlarge
T from (1) finitely as needed. For even coarse period M, N=LM,
and M>=T^2, the following estimates are uniform in period:

```text
max_(|tau|<=1) ||log(Phi_tau U_N^h)||_infinity <= C/N,
Y(Phi_tau U_N^h)=a_N+error,       ||error||_infinity<=T/N^2,
max_(|tau|<=1,f) chord((Phi_tau U_N^h)_f)<=T/N^2,          (10)
|Vpair_M(U_N^h)-v_(L,J) M^2/(32L^2)|<=T M.              (11)
```

Here C is independent of shape after the onset is increased. The
condition M>=T^2 is sufficient, not a claimed sharp onset. T can
also dominate R, so the patch and periodic-buffer conditions hold.

To check (10), freeze the fine and coarse parameters at one row.
The frozen pair is (a,La), for which B a=La and the correction is
zero. The original centered fine parameter differs from a_N by
O(L/N^2), while a_N is O(1/N) and has nearest-neighbor variation
O(1/N^2). The weighted first moment established above bounds
`Y(1)-a_N` by T/N^2, absorbing the factors L in T. Field derivatives
give `||Y(U)-Y(1)||<=T||log U||/N`. The initial log field is O(1/N).
A Gronwall estimate with coefficient T/N<=1, followed by the
usual exit-time argument, keeps the complete trajectory O(1/N)
inside the strict chart. It also gives the stated velocity error.
The difference of neighboring velocities is then O(T/N^2).
Differentiating a plaquette adds transport terms
O(||U-1|| ||Y||)=O(1/N^2); integrate from the starting flux,
whose plaquette chords are O(1/N^2). This proves the last line
of (10) with the original nonlinear predictor correction retained.

For (11), each error in the earlier quadratic trace argument has
now been quantified. The coefficient kernel of
`Q_M=Y div_Haar Y` and its first spatial moment are bounded by T.
One more field derivative uses at most three derivatives of T_U.
Grouping the 4L^4 fine links into each coarse cell costs a power
of L, already absorbed in (1). Thus freezing the slowly varying
parameters has error at most T M, and evaluating Q_M along the
O(1/N) trajectory changes it by at most T M.

The finite-frequency-grid error needs no uniform complex strip.
The original periodic full-alias integrand kappa(k) is a finite
sum of products of symbol derivatives and G(k)^(-1). Symbol
derivatives of the needed fixed orders have polynomial R bounds;
there are L^4 aliases and the trace matrices have dimension four.
Equation (7) therefore gives `||grad kappa||_infinity<=T`.
The periodic Riemann-sum estimate supplies

```text
|v_M-v_(L,J)|<=T/M.                                     (12)
```

Alias permutations across the coarse frequency boundary leave
this scalar integrand unchanged. Pointwise orthogonality of the
two active profile colors removes mixed tensor terms, and their
exact norm sum is M^2/(16L^2). Combining these facts yields
`Q_M(1)=v_(L,J)M^2/(16L^2)+error`, with |error|<=T M.
Finally apply the exact paired Jacobian identity
`Vpair=(1/2) integral_(-1)^1 (1-|tau|) Q_M(Phi_tau U) d tau`.
This proves (11); it does not assert positivity of a single-sign
Jacobian or of the pointwise Fourier integrand.

**Apply the actual calendar assumptions.** Write
`L=L_m`, `J=Calendar.J(m+1)`, and `D=D_m`. The original Fits
conditions give

```text
log L > J^2 log 2,       log L=o(log D),       J -> infinity.
```

Consequently `log(1+R)=O(log L)` and
`log T=O_K(1)+A log(1+R)+cJ=o(log D)`. In other words,
`T_m=D_m^(o(1))`. With M=period(p)D_m>=4D_m, the onset M>=T_m^2
holds at every sufficiently late level, uniformly over allowed
periods. No fixed-L, increasing-J sequence is being substituted
for the original calendar.

Conditional on the original Selected representation, take its actual
source density at level m+1, produced from any finer starting depth
H>m+1. Apply the preceding represented-source bound with curvature
numerator a=T_m from (10). Its original caps give

```text
|P_F(U_N^h)| <= D_m^(o(1)) + tail_m(N),
sup_(allowed p,H) tail_m(N) -> 0.                       (13)
```

The small-curvature threshold and chart conditions hold eventually:
the threshold is at least a negative fixed power of log D, whereas
T/N^2 is D^(-2+o(1)). The connected-support tail has negative
exponent at least N/D^(o(1)), and its polynomial N^4 prefactor
is uniformly dominated above the minimum allowed period.

For J>=9 the earlier all-shape lower bound is
`v_(L,J)>=c_0 L^2 J`, with `c_0=9/(128pi^2 log 8)`.
The volume error T M is o(J M^2), uniformly over allowed periods,
and (13) is smaller still. Hence, for all sufficiently large m,

```text
P_F(U_N^h)+Vpair_M(U_N^h) >= c_0 J M^2/64 > 0,           (14)
```

uniformly in p and H, for this specified gauged flux background
and its original canonical lift. This closes the deterministic
calendar comparison left open immediately above; it supplies no
typical-background probability or orbit-covering theorem.

The [calendar-lift diagnostic](../../scripts/probe_yang_mills_calendar_lift.py)
and [record](../../data/yang_mills_calendar_lift_diagnostic.json) check
the original low-alias inverse at 110-digit precision, small full-alias
canonical inverses, the pinned Hessian formula against independent
finite differences, exact two-site global minima, weighted geometric
moments, and rational branch-budget inequalities. Small transport
arrays are comparisons, not valid original patches. An illustrative
geometric schedule checks scaling for arbitrary fixed test exponents;
those exponents are not claimed bounds for the actual lift. The
nonlinear flow and a Selected density are not numerically evaluated.

The remaining analytic problem is to control the retained fluctuating
backgrounds with their actual law, including gauge selection and
coverage, and convert that control into a physical-time exponential
heat-correlation bound. A Selected history has not been constructed
by this argument. The estimates (10)--(14) are spatial and conditional;
they establish neither a positive continuum mass nor the mass gap.

### Gauge symmetry forces an orientation to remain in the transport

The calendar flux estimate does not by itself permit selection of a
gauge from the input. There is a structural restriction on one proposed
way to do this: a deterministic gauge-equivariant flow cannot choose
the charged direction at the commuting flux configuration.

Write an invariant velocity as `dot U_e=Y_e(U) U_e`. Gauge equivariance
requires

```text
Y_(x,j)(U^g)=Ad_(g_x) Y_(x,j)(U).                         (1)
```

All links of the original flux template U_N lie in the circle
generated by k. Constant gauges `c_theta=exp(theta k)` fix U_N.
Equation (1) therefore makes every Y_e(U_N) fixed by their adjoint
action: it lies in the neutral line R k. The charged escape vectors
in the i,j plane have zero projection onto that line. The statement
persists in the small-link gauge, with the neutral axis transported
at each site. Equivariant flows preserve this entire fixed-point
set, so their endpoints cannot implement the charged escape either.

At the identity field, the stabilizer includes every constant SU2
conjugation. Thus Y(1)=0 for any such equivariant vector field.
Its flow fixes 1. At that point
`log J_(Phi_t)=t div Y(1)`, and the paired log Jacobian is exactly
zero. This does not forbid randomized transports or flows carrying
an additional color variable.

In particular, averaging velocities is different from retaining a
random orientation. The canonical lift is linear in its prescribed
parameters z, so averaging z over a sign or a full color orbit gives
the zero vector field. Its quadratic response `Y div Y` need not
average to zero. The earlier single-link comparison P(U)=U^L makes
this explicit: each retained unit orientation with displacement eta
has, at identity,

```text
Vpair=2 log[L sin(eta)/sin(L eta)]>0,       0<L eta<pi,
Vpair for the averaged zero velocity = 0.                 (2)
```

Equation (2) is a comparison model, not a calculation for the original
predictor. The distinction between the two averaging operations is
general. A phase law retained as an auxiliary variable, as in the
earlier anchored tree escape, avoids the deterministic restriction.
That earlier map preserves Haar by conditional rotations. Its proof
does not supply the Jacobian of the present canonical lift after a
configuration-dependent gauge selection.

There is a slightly broader domain for the new deterministic estimate
before making this selection. Fix a constant C large enough to contain
the gauged flux, and a curvature numerator A_m>=1 satisfying
`log A_m=o(log D_m)`. Use the same fixed slow parameters as in the
calendar proof. Uniformly for starting configurations in

```text
E_m={U : ||log U||_infinity<=C/N,
          max_f chord(U_f)<=A_m/N^2},                     (3)
```

the trajectory stays O(1/N) from identity, its curvature is bounded
by `(A_m+T_m)/N^2`, and its paired volume has the same leading term
with an error at most T_m M. Indeed the trajectory, field-derivative,
and quadratic-trace estimates used only the initial small-link bound;
the curvature estimate additionally uses the stated initial curvature.
The represented-source estimate applies with a=A_m+T_m. Increasing
the subpower envelope and the onset gives the actual-law bound

```text
P_F(U)+Vpair(U)>=gamma_m,
gamma_m=c_0 J M^2/64,       U in E_m,                     (4)
```

conditional on the same original Selected representation. This is a
thin, fixed-gauge class, not a typical-fluctuation statement. The next
section identifies precisely what is needed to use its gauge images.

### Normalized gauge selection has an exact additional density cost

The cost can be exposed without choosing a gauge section or replacing
the actual source law. Let X be the finite configuration space with
product Haar measure dU, let G be the full site gauge group with
probability Haar dg, and let F(U)>0 be the normalized gauge-invariant
original source density. Extend the canonical vector field smoothly
outside its local chart, so its two time-one maps Phi_+,Phi_- are
global inverse diffeomorphisms. Matching the predictor is only claimed
on the chart where that extension agrees with the original lift.

For each **retained** gauge g, set

```text
Psi_+^g(U)=(Phi_+(U^g))^(g^(-1)),
Psi_-^g(U)=(Phi_-(U^g))^(g^(-1)).                         (5)
```

Gauge transformations preserve product Haar, so the Jacobian of (5)
is J_(Phi_+)(U^g) or J_(Phi_-)(U^g). In the joint map on (U,g), g is
kept fixed; its derivative is triangular and introduces no extra
Jacobian. The density used to *select* g still matters.

Take any strictly positive smooth weight chi on X and define

```text
Z_chi(U)=integral_G chi(U^g) dg,
w_chi(U,g)=chi(U^g)/Z_chi(U),
dmu_chi(U,g)=F(U) w_chi(U,g) dU dg.                       (6)
```

Z_chi is gauge invariant, and integrating g in (6) recovers exactly
F(U)dU. Thus this construction changes no original input, noise, or
tag law. It only augments the probability space. Positivity and
compactness make the following ratios well defined.

For a function h on X and V=U^g, write
`P_Phi h(V)=[h(Phi_+V)+h(Phi_-V)-2h(V)]/2`. Define the unselected
paired source-plus-volume quantity

```text
A(V)=P_Phi log F(V)
       +[log J_(Phi_+)(V)+log J_(Phi_-)(V)]/2.
```

The **exact** joint-density paired ratio is

```text
R_chi(U,g)=A(V)+P_Phi log chi(V)-P_Phi log Z_chi(V).       (7)
```

To prove (7), apply change of variables separately to the two maps
`(U,g)->(Psi_+^g U,g)` and `(U,g)->(Psi_-^g U,g)` with the density
(6). Gauge invariance replaces F(Psi U) and Z_chi(Psi U) by their
values at Phi V. The numerator chi becomes chi(Phi V). Each full
one-sign density ratio has integral one. Cauchy--Schwarz gives

```text
integral_X integral_G exp(R_chi(U,g)) w_chi(U,g) dg F(U)dU
 <=1.                                                     (8)
```

The conditional average
`K_chi(U)=integral w_chi(U,g) R_chi(U,g) dg` is gauge invariant:
under U->U^h, replace g by gh and use right Haar invariance.
Jensen also gives `E_F exp(K_chi)<=1`. No independence between
the selected gauge and the field is assumed.

A version useful when only some orientations are controlled follows
directly from (8). Suppose that on an event B, selected gauges with
total conditional probability at least p_0>0 satisfy

```text
A(U^g)>=gamma,
P_Phi log Z_chi(U^g)-P_Phi log chi(U^g)<=d.
```

Then, without any condition on the other orientations,

```text
mu_F(B)<=min(1, exp(-gamma+d)/p_0).                        (9)
```

The integral in (8) over those gauges is at least
`p_0 exp(gamma-d)` for each U in B. This proves (9) and displays
both costs: d from selection normalization and log(1/p_0) from
coverage. In the part of a chart where chi is constant at the
starting point and both endpoints, the entire extra cost is
`P_Phi log Z_chi`. Such a plateau or its selected probability has
not been assumed for a constructed weight.

**Uniform gauge sampling loses the currently certified gain.** Taking
chi=1 makes both selection terms vanish. However, the set of gauges
bringing a field into a small-link chart has an exponentially small
Haar fraction. On any connected lattice with V vertices, choose a
spanning tree. For each fixed field U, and 0<epsilon<=1,

```text
Haar_G{g : max_e chord((U^g)_e)<=epsilon}
 <=v(epsilon)^(V-1),
v(epsilon)=[theta-sin(theta)cos(theta)]/pi,
theta=2 arcsin(epsilon/2),       v(epsilon)<=epsilon^3.   (10)
```

Conditional on the root gauge, expose the other site gauges in tree
order. Each new gauge is independent Haar, and its parent tree link
imposes a Haar ball of probability v(epsilon), regardless of all
previous values and of U. The tree constraints therefore have exactly
the product probability in (10); the other edges only restrict it.
The SU2 radial density is `(2/pi) sin(theta)^2 d theta`.
For epsilon<=1, theta<=pi epsilon/3, so
`v<=2pi^2 epsilon^3/81<epsilon^3`.

On the four-dimensional torus, V=N^4. The chart in (3) has chord
radius at most C/N. Thus its gauge fraction is at most
`(C/N)^(3(N^4-1))`. The corresponding negative log fraction grows
as N^4 log N, much faster than the currently certified gain
`gamma_m=c_0 J M^2/64`, N=LM. Retaining only the known chart
contribution in (8) with uniform dg consequently cannot produce a
useful orbit-probability bound from that certified gain. This is not
an upper bound on the true transport ratio, or a prohibition on a
different transport or additional information outside the chart.

**The normalization cost has no automatic favorable sign.** A small
SU2 example tests this point exactly. On a two-link cycle put
W=U_0 U_1 and choose
`chi_lambda(U)=exp(lambda(Re U_0+Re U_1))`. Integrating both site
gauges leaves

```text
Z_lambda(U)=H(lambda |1+W|),
H(r)=integral_SU2 exp(r Re q) dq=2 I_1(r)/r,       H(0)=1. (11)
```

Indeed one gauge integral is a constant global conjugation; the
remaining integral is the exponential of the quaternion linear
functional with vector lambda(1+W). Along `W_t=exp(t k) W_0`,
write `A(r)=H'(r)/H(r)=I_2(r)/I_1(r)`. Direct differentiation gives

```text
(log Z_lambda)''(0)=-lambda A(2lambda)/2     if W_0=1,
(log Z_lambda)''(0)= lambda^2/4             if W_0=-1.     (12)
```

For the second line, `|1-exp(t k)|=2|sin(t/2)|` and
`log H(r)=r^2/8+O(r^4)`. The apparent absolute value causes no
nonsmoothness. Both signs in (12) occur for strictly positive smooth
selection weights and gauge-invariant source measures. The sign in
(7) is the negative of this curvature. The two-link example does not
estimate the normalization of a four-dimensional small-link chart.

**A linear comparison identifies a compensation mechanism.** On a
finite connected graph let D be its real gradient with one vertex
pinned, and put

```text
K=(D*D)^(-1)D*,       P_L=DK,       P_T=I-P_L.
```

This paragraph uses additive Euclidean gauge variables phi, not SU2.
The Gaussian selection integral is exactly

```text
Z_lambda(A)=integral exp[-lambda ||A+D phi||^2/2] d phi
 = (2pi/lambda)^(n/2) det(D*D)^(-1/2)
       * exp[-lambda ||P_T A||^2/2],
w_lambda(A,phi)=C_lambda exp[-lambda ||D(phi+KA)||^2/2].  (13)
```

Here n is the number of unpinned vertices and C_lambda is independent
of A. Orthogonally split A into its gradient and transverse parts
and complete the square to obtain (13). For a fixed displacement v,
keeping phi unchanged gives the paired selection log ratio

```text
[log w(A+t v,phi)+log w(A-t v,phi)]/2-log w(A,phi)
 =-lambda t^2 ||P_L v||^2/2.                             (14)
```

It is the vertical part that costs selection probability. Instead
transport the auxiliary coordinate simultaneously:

```text
A_t=A+t v,       phi_t=phi-t Kv.
```

Then `phi_t+K A_t=phi+KA`, so w is exactly unchanged. This joint
map has Jacobian one, and its displayed representative evolves as
`A_t+D phi_t=A+D phi+t P_T v`. Thus the selection cost is exactly
zero for this compensated linear transport, for every initial A,phi.
No approximation or sampling assertion enters this cancellation.

For constant v, additive translation commutes with the linear gauge
action, so the physical displacement is independent of phi. The
conjugated canonical SU2 field in (5) generally depends on g. Its
conditional gauge law also has no fixed-covariance Gaussian form.
Consequently this calculation proposes a target, not a transfer
theorem: a non-Abelian compensation must retain the joint Jacobian,
the dependence of the fine velocity on the gauge, and the transformed
coarse target. Ignoring any of those is not justified by (13)--(14).

**Tree weights give an exact non-Abelian compensation identity.** Fix
the original rooted tree and any positive smooth functions k_e on SU2
with Haar integral one. They may be concentrated near prescribed tree
link values. Choose

```text
chi_T(V)=product_(e in tree) k_e(V_e).
```

Exposing the site gauges along the tree, as in (10), gives
`Z_(chi_T)(U)=1` for every U, with no restriction on the concentrations
of the k_e. This avoids a normalization cost exactly. It controls only
tree links, however, and the canonical flow does not fix those links.

Here is the appropriate compensation, including its remaining
Jacobian. For any smooth invariant velocity Y(V), set zeta_root=0
and recursively, on a tree edge e from parent x to child y, define

```text
zeta_y=Ad_(V_e^(-1))(Y_e(V)+zeta_x),
barY_e=Y_e(V)+zeta_x-Ad_(V_e) zeta_y.                     (15)
```

Then barY vanishes on every tree link. The recursion is global and
smooth, since it uses a fixed finite tree and group multiplication;
no gauge-fixing inverse or uniqueness assumption is required.
It defines barY on all links by the second formula in (15).

In the coordinates V=U^g, evolve the augmented variables by

```text
dot V_e=barY_e(V) V_e,       dot g_x=zeta_x(V) g_x.        (16)
```

The induced original-field velocity is
`dot U_e U_e^(-1)=Ad_(g_x^(-1)) Y_e(V)`. The compensating terms
cancel by differentiating U=V^(g^(-1)). Thus (16) is a coupled
field-and-gauge flow; it is not the fixed-g family (5).
Along it chi_T(V) is exactly constant, and gauge invariance gives
`barY log F=Y log F`.

Let G_(x,a) denote the invariant vector field on configurations
generated by a gauge rotation in color a at site x. These fields
have zero product-Haar divergence. In (V,g) coordinates, the g
velocity is left invariant for each fixed V and also has divergence
zero. The **full weighted divergence** is therefore

```text
div_(F chi_T dV dg)(barY,zeta)
 =Y log F+div_Haar Y+C_T(V),
C_T(V)=sum_(x,a) G_(x,a)(zeta_(x,a)(V)).                  (17)
```

In particular, the configuration-dependent vertical correction is
not a divergence-free gauge rotation: its coefficients are being
differentiated in C_T. Equation (17) identifies the exact extra
term. Set D_T equal to the right side of (17). The exact paired
joint-density ratio along (16) is
`(1/2) integral_(-1)^1 (1-|t|) (barY D_T)(V_t) dt`.
It obeys the same change-of-variables inequality (8).
The old positive canonical volume coefficient cannot be inserted
without estimating C_T and the changed trajectory.

For a two-link cycle with the first link as its tree, take
Y_0=a, Y_1=0 with fixed imaginary a. Then
`zeta_1=Ad_(V_0^(-1))a`, V_0 stays fixed, and
`V_1(t)=exp(t zeta_1)V_1(0)`. Its holonomy is
`V_0 V_1(t)=exp(t a)V_0 V_1(0)`. Conditional on V_0 this is a
Haar rotation of V_1, so C_T=0 in this example and the tree weight
is unchanged exactly. For the canonical four-dimensional field,
zeta depends on many links and no such zero-divergence assertion
has been established. The coarse target must also be transformed
by the induced coarse-root gauge motion. Original matching is
retained only where the underlying Y lies in its valid branch.

The [gauge-selection diagnostic](../../scripts/probe_yang_mills_gauge_selection.py)
and [record](../../data/yang_mills_gauge_selection_diagnostic.json) check
the actual flux stabilizer and charged profile, the retained-orientation
power-map comparison, the SU2 Haar cap formula, and finite entropy
budgets. Independent radial quadrature and finite differences check
(11)--(12). Product-Haar quadrature on the two-link cycle checks the
normalized joint density, both one-sign transport integrals, and (8),
including its selection normalizer. Pinned finite-graph Laplacians
check the fixed-gauge penalty and compensated cancellation in
(13)--(14), and exact SU2 cycle maps check (15)--(16). These examples
are not the original Selected law or
interval certificates of universal bounds.

For the original lift, (9) reduces the gauge-orbit step to a concrete
remaining target: construct a selection or quotient transport with
`d_m+log(1/p_0,m)<gamma_m`, on an actual retained event. The new
source and volume bounds supply gamma_m on (3); they do not supply
d_m or p_0,m. The compensated tree construction (15)--(17) supplies
an alternative exact flow; its projected canonical Jacobian and
its coverage of small-link representatives still need bounds.
Typical-field coverage and physical-time exponential
decay remain open, and no mass-gap claim follows from this reduction.

### The pointwise least-norm lift loses the positive commuting volume coefficient

There is a useful comparison before estimating the compensated tree
Jacobian. Keep the **original predictor** P and its invariant derivative
`A_U=dP_U P(U)^(-1)`, but compare two auxiliary right inverses:

```text
R_f(U)=R_0[A_U R_0]^(-1),       R_0=B*(B B*)^(-1),
R_p(U)=A_U*(A_U A_U*)^(-1),
Y_f(U)=a+R_f(U)(b-A_U a),
Y_p(U)=a+R_p(U)(b-A_U a).                                 (1)
```

R_f and Y_f are the previously analyzed lift. R_p is the pointwise
Moore--Penrose right inverse, defining a **different** lift. Both
retain every fine alias and obey `A_U Y=b`. No RG kernel, selected
frame, tag weight, or previous definition is replaced in this comparison.

The pointwise inverse has a covariance advantage. If a gauge change
acts orthogonally on the fine and coarse tangent spaces by O_f,O_c,
predictor covariance gives
`A_(U^g)=O_c A_U O_f^(-1)`, and hence
`R_p(U^g)=O_f R_p(U) O_c^(-1)`. This is covariance of the operator
and of the parameterized family when a,b are also transported. With
fixed nonzero parameters, Y_p is not a gauge-equivariant vector field
at the vacuum; the stabilizer restriction above still applies.

**The bracket trace now vanishes.** On the same constant commuting
path `U_tau=exp(tau a)`, with `a_0=eta k`, other a_i=0, and b=La,
one has `A_(U_tau)a=b`. Both vector fields in (1) equal a on this
path, so they have exactly the same trajectory from identity. The
previous Maurer--Cartan calculation applies to either right inverse:

```text
div Y(U_tau)=-Tr_R R_U[A_tau'+A_tau ad_a-ad_b A_tau].       (2)
```

The derivative of R_U is multiplied by the zero residual when
differentiating the vector field for this divergence. For R_p,
`R_p A_U` is an orthogonal projector, whereas ad_a is skew-adjoint
for the original invariant metric. Their real trace product is zero.
The other bracket trace is `Tr_R ad_b=0`, since A_U R_p=I. Therefore

```text
div Y_p(U_tau)
 =-Tr_R R_p A_tau'
 =-(1/2) d/dtau log det_R(A_tau A_tau*).                  (3)
```

The second equality follows by differentiating the Gram determinant;
it is valid for a full-row-rank real matrix. The operator is
rectangular, so no determinant of A_U itself is being taken.

For the charged color pair, use the original four-row full-alias
symbol X(k) and G(k)=X(k)X(k)* from the preceding volume calculation.
The complex charged field represents two real colors. Its real Gram
determinant is the squared complex determinant. The neutral block is
independent of tau. The shifted-symbol identity consequently gives

```text
G_tau(k)=G(k+2L eta tau e_0),
kappa_p(k)=-4L^2 partial_(k_0)^2 log det G(k),
integral kappa_p(k) dk/(2pi)^4=0.                         (4)
```

The last equality is exact periodic integration. In particular, the
original non-derivative surplus V(k) has disappeared:

```text
kappa_f(k)=kappa_p(k)+V(k),
integral kappa_f=v_(L,J)>0,       integral kappa_p=0.      (5)
```

This does not contradict the positive coefficient of the original
lift: the two inverse choices have different derivatives away from
their common path. Nor does (4) assert that kappa_p vanishes pointwise
or that every finite grid has zero sum.

**The finite displacement is an exact Gram-determinant ratio.** Let
K_M be the M^4 coarse frequency grid, and let J_p,M(eta) be the Haar
Jacobian at identity of the time-one pointwise lift. Integrating (3),
with the original branches valid along the path, proves

```text
log J_p,M(eta)
 =-sum_(k in K_M) [log det G(k+2L eta e_0)-log det G(k)].  (6)
```

For fixed shape the scalar log det G is periodic real analytic, so
the difference is exponentially small in M up to the factor M^4.
One can obtain the needed changing-calendar bound without estimating
a complex strip. For a fixed derivative order six, the finite-range
symbol, its Gram lower bound, and differentiation of G^(-1) give

```text
||(1-Delta_k)^3 log det G||_L1 <= T_6(L,J),
T_6=C_K (1+(J+3)L)^(A_6) exp(c_6 J),                    (7)
```

with finite fixed constants. Every derivative of G is a finite alias
sum of differentiated finite-range kernels. Fixed-order derivatives
of log det G are finite products of such derivatives and G^(-1).
The earlier lower bound on G and polynomial row bounds control each
factor. Its zeroth-order logarithm is also bounded by the logarithms
of the same spectral upper and lower bounds. Thus no derivative
order grows with L,J,M in (7).

For a periodic scalar f satisfying (7), its Fourier coefficients obey
`|f_hat(n)|<=T_6(1+|n|^2)^(-3)`. Grid averaging keeps only multiples
of M, and a shift changes a Fourier coefficient by a factor of
absolute value at most two. Since `sum_(n!=0)|n|^(-6)<infinity`
in four dimensions, (6) gives, uniformly in the shift,

```text
|log J_p,M(eta)|<=C T_6/M^2.                              (8)
```

The earlier calendar inequalities imply T_6=D_m^(o(1)), while
M>=4D_m. Hence (8) tends to zero uniformly over allowed periods.
For eta=1/(4LM), the branch chart holds at every sufficiently late
level. The actual Selected source also has vanishing log-density
change along this flat path by the represented flat-source bound.
Thus its source-plus-volume ratio for Y_p tends to zero here. This
comparison does not supply the positive margin of order J M^2
obtained for Y_f.

### Exact matching allows different signs for the auxiliary volume term

The dependence on the inverse can be exhibited without changing the
predictor or even the fine trajectory in the commuting calculation.
For a fixed real s define

```text
R_s=(1-s)R_f+s R_p,
Y_s=a+R_s(b-A_U a)=(1-s)Y_f+sY_p.                        (9)
```

Every R_s is a right inverse, including s outside [0,1]. The
difference between two such vector fields lies in ker A_U at every
point. Consequently all of them match the same prescribed coarse
velocity b while their trajectories remain in the original branch.
On the constant commuting path the residual is zero, so the fine
trajectory is identical for every s as well.

Divergence is linear in the vector field. Since that common
trajectory is independent of s, integration gives the exact identity

```text
log J_s,M(eta)=(1-s)log J_f,M(eta)+s log J_p,M(eta),
kappa_s=(1-s)kappa_f+s kappa_p,
v_s=(1-s)v_(L,J).                                        (10)
```

The source-density change along this common path is also identical
for every s. Thus the positive leading auxiliary volume coefficient
can be reduced to zero at s=1 or made negative at s>1, while keeping
both exact matching and that fine-field path. No assertion of
invariance of a Jacobian under such a change of vector field is valid.

**The same leading comparison holds for the slow flux profile.** The
pointwise lift has the locality needed for the earlier slow-volume
argument. On a sufficiently small original branch chart,
`||A_U-B||_2<=sqrt(kappa)/2`, so
`A_U A_U*>=kappa I/4`. This Gram matrix has uniformly bounded range
and a polynomial-in-R spectral upper bound. The weighted Neumann
argument from the calendar section works for this non-translation-
invariant matrix as well: only its range and spectral bounds were
used in summing powers. Differentiate its inverse up to order three
and multiply by A_U*. The resulting kernel derivatives and first
spatial moments have another envelope of the form (7).

For each fixed s the same is true of R_s and of the linear parameter
kernel of Y_s. The strict chart radius, small-link trajectory estimate,
and curvature numerator have reciprocal or direct bounds of this
form. Original predictor derivatives through order four suffice;
no new smoothness assumption on a Selected density is introduced.

Freeze the slowly varying fine/coarse parameters in the quadratic
trace as before. Its diagonal constant-direction coefficient is now
the grid average of kappa_s. The two active profile colors remain
pointwise orthogonal, so mixed coefficients do not enter. The same
finite-moment and trajectory errors yield

```text
Vpair_s,M(U_N^h)
 =(1-s)v_(L,J) M^2/(32L^2)+error,
|error|<=T_s(L,J) M.                                     (11)
```

Here T_s has polynomial-in-R, exponential-in-J growth for each
fixed s. The statement concerns each vector field's own flux
trajectory; those nonconstant trajectories are not being identified.
In particular the pointwise lift satisfies only
`|Vpair_p,M(U_N^h)|<=T_1 M` from this argument. Its leading M^2
coefficient is zero, but the remaining term has no established sign.

Along the actual calendar T_s=D_m^(o(1)). The represented-source
bound still applies to each trajectory with its own subpower
curvature numerator. For fixed s<1 the old positive leading term
therefore dominates; for fixed s>1 the leading source-plus-volume
term at this same flux background is instead negative eventually.
This is a statement about auxiliary transports. It does not change
the original measure or provide opposite physical conclusions.

The [pointwise-lift diagnostic](../../scripts/probe_yang_mills_pointwise_lift.py)
and [record](../../data/yang_mills_pointwise_lift_diagnostic.json) check
(4)--(5) using independent Gram derivatives, pseudoinverse derivatives,
and finite differences of the original symbol. They integrate the
commuting-path divergence and compare it with (6), retain all fine
aliases, and test the exact affinity in (10). Refined periodic
sections approach zero for kappa_p while the original integral
remains positive. Small full four-dimensional grids test evenness
and the finite determinant ratio; they do not satisfy the original
patch buffer. The zero-integral and calendar conclusions are proved
by periodicity and fixed-order bounds, not by these quadratures.

The positive volume estimate for Y_f remains valid. The comparison
shows why it must be combined with the actual probability of the
covered configurations and the gauge-selection Jacobian before it
can imply a physical contraction. The compensated tree term C_T
has not been bounded by this calculation, and replacing R_f with
R_p does not solve that problem. No mass gap or new Lean endpoint
is claimed.

### A block-forest quotient retains the original predictor and product Haar law

The full-period tree above can have paths of length comparable to the
lattice period. Instead, put a rooted tree in **each** L^4 cell, with
root at its coarse site. In local coordinates r in {0,...,L-1}^4,
the parent of a nonzero vertex subtracts one from its first nonzero
coordinate. A tree edge in direction j therefore starts at
`r_0=...=r_(j-1)=0`, with `r_j<L-1`. There are L^4-1 tree links
and 3L^4+1 remaining links per cell. Paths have length at most 4(L-1).

For any fine field U, set g_root=1 and recursively set
`g_y=g_x U_(x,y)` on tree edges. Then q=U^g has all tree links equal
to identity. The correspondence between U and the pair consisting
of q's remaining links and the internal g_x is a global bijection,
with inverse `U_(x,y)=g_x^(-1) q_(x,y) g_y`. Successive use of left
and right Haar invariance gives the **exact** factorization

```text
dU = product_(internal sites) dg_x product_(off-tree links) dq_e.
F(U)=F(q) for gauge-invariant F.                          (1)
```

There is no small-Haar-ball conditioning in (1). The internal gauges
are integrated over their whole group. Gauges at coarse roots remain;
this is not a quotient by the entire gauge group. On the original
strict minimizing/best-predictor branch, uniqueness and covariance
give P(U)=P(q), since every coarse-root gauge is identity. No arbitrary
selection outside that branch is assumed covariant in this statement.

Write B(k) for the full original linear predictor in the periodic
cell basis. If X(k) is its earlier full-alias matrix, the unitary
alias-to-cell matrix has entries

```text
C(k)_(r,a)=L^(-2) exp(i(k+2pi a).r/L),       B(k)=X(k)C(k)*,
```

with direction indices retained. Let D(k) take internal site
potentials phi_root=0 to link differences, including exp(i k_j)
on links crossing a cell boundary. Let H integrate link velocities
along the internal tree. The original Ward identity and tree
telescoping give

```text
B D=0,       H D=I,       T=I-DH,
(T v)_tree=0,             B=B_Q T_off,                  (2)
```

where B_Q is B restricted to off-tree columns and T_off keeps the
off-tree rows of T. In particular B_Q has full row rank, because
B does. This does not discard any aliases of the original predictor.

**Choose a different auxiliary inverse on the quotient itself.** For
the original derivative A_Q(q) restricted to off-tree velocities, set

```text
R_Q0=B_Q* (B_Q B_Q*)^(-1),
R_Q(q)=R_Q0[A_Q(q) R_Q0]^(-1).                           (3)
```

This is frozen at the identity, not the pointwise pseudoinverse.
It is also different from projecting the earlier full-space frozen
inverse with T. Neither earlier inverse is redefined by (3).

For a prescribed full fine velocity v, let zeta_root=0 and integrate
v along the tree, so zeta_y=zeta_x+v_(x,y). On quotient coordinates
these zeta values are constants. Define

```text
W_e(q;v)=v_e+zeta_x-Ad_(q_e) zeta_y,
Y_Q(q;v,b)=W(q;v)+R_Q(q)[b-A_Q(q)W(q;v)].                (4)
```

W vanishes on tree links. On every free link its flow consists of
fixed left and right group rotations, so div_Haar W=0. Equations
(3)--(4) give A_Q Y_Q=b wherever the inverse exists. Smooth cutoff
extensions can be used away from a smaller valid chart, with exact
matching asserted only while trajectories stay inside that chart.
Holding g fixed in (1) lifts such a quotient flow to the original
configuration space with exactly the same quotient Jacobian.

This construction incorporates the internal gauge-coordinate volume
by a change of variables. It does not claim that the old field-dependent
correction C_T vanishes, or prove a sign for the projected old inverse.

**The quotient volume coefficient has a nonnegative Fourier formula.**
Take a constant velocity only in direction i, equal to eta times a
fixed unit color, and take b=L v. The quotient of its commuting flat
path has boundary-i links exp(L eta tau color) and all other links
equal to identity. W generates precisely this path, and the residual
in (4) vanishes on it. In the charged color block,

```text
A_Q(q_tau)(k)=B_Q(k+2L eta tau e_i).
```

For a free link a=(r,j), put `c_a=r_i+1_(j=i)` and
C_i=diag(c_a); importantly, 0<=c_a<=L. Use A=B_Q(k),
prime=L partial_(k_i), R=A*(AA*)^(-1), and G_Q=AA*.
The Maurer--Cartan divergence calculation, including the derivative
of W, leaves `A_tau'+A_tau ad_ell-ad_b A_tau`, with
`ell_e=(r_i+1_(j=i))v_i`. The coarse bracket has trace zero. The
two charged real colors give the following curvature for the
coefficient of eta^2 in the derivative of the divergence:

```text
kappa_Q,i=-8 Re Tr[A''R-(A'R)^2
                   +i A'C_i R-i(A'R)(A C_i R)]
          =-4L^2 partial_(k_i)^2 log det G_Q+V_Q,i.      (5)
```

Let P=A*G_Q^(-1)A be the orthogonal projector onto the four original
rows after restriction to the remaining links. Matrix differentiation
of (5) gives

```text
V_Q,i=4||P'||_HS^2+4i Tr(P'[P,C_i]).                    (6)
```

For example, set `F=G_Q^(-1/2) A'(I-P)` and
`K=G_Q^(-1/2) A C_i(I-P)`.
Then `||P'||^2=2||F||^2` and (6) equals
`8||F||^2+8 Im Tr(F K*)`. A unitary change of output basis does
not affect these expressions. This also fixes the sign of the
commutator term.

The cell symbol and P are periodic in each coarse frequency; the
basis-change derivative is included in A'. For fixed transverse
frequency expand `P_ab(k_i)=sum_n p_ab,n exp(i n k_i)`. Parseval gives

```text
integral V_Q,i dk_i/(2pi)
 =4 sum_(a,b,n) L n [L n-(c_a-c_b)] |p_ab,n|^2 >=0.      (7)
```

Every coefficient is nonnegative because n is an integer and
`|c_a-c_b|<=L`. This proof uses neither midpoint reflection nor an
assumed pointwise sign of V. The determinant derivative in (5)
integrates to zero. Consequently the normalized four-dimensional
coefficient `v_Q,i=integral kappa_Q,i dk/(2pi)^4` is nonnegative
in every direction for every admissible shape. The forest need
not be invariant under permutations of the directions.

### The quotient coefficient grows at least linearly with roll depth

Nonnegativity alone would allow a vanishing coefficient. For the
direction zero of the specific forest above, the original alias
switch gives a strict lower bound, uniformly over odd L>=3:

```text
c_E=3/[16 pi^2 log(1024) 64^3],
v_Q,0 >= (2 c_E J-4)L^2,                 J>=4096,
v_Q,0 >= c_E L^2 J,
        J>=max(4096,ceil(4/c_E)).                         (8)
```

The sufficient threshold is about 3.83 times 10^8 rolls. It is a
deliberately loose analytic threshold, not a practical onset or a
calculation at the corresponding patch sizes. The original calendar
has J tending to infinity, but (8) alone supplies no probabilistic
or physical-time estimate.

Here is a proof that retains the original frame row. Restrict the
transverse frequency to `[-pi/64,pi/64]^3`, and put

```text
h=pi log(1024)/J < 1/100,
k_-=(pi-h,k_perp),          k_+=(pi+h,k_perp).            (9)
```

The dominant aliases are respectively (0,0,0,0) and (L-1,0,0,0).
As in the original volume-growth proof, choose three orthonormal
output rows T annihilating the coarse gradient d_c. The frame term
in the original symbol is exactly -d_c m, and hence disappears
from T B. These three physical rows remain a subspace of the full
quotient row space. The remaining part of that row space has rank
one; it will be allowed arbitrary orientation throughout the bound.

Divide the physical matrix by its dominant roll weight and normalize
its segments by L. At either endpoint the squared ratio of the
nearest competing roll weight is at most 1024^(-2). The earlier
infinite-alias estimates apply on this smaller transverse cube:

```text
far direction-zero sum <=2(4/7)^(2J)[1+11/(8(2J-1))],
each transverse sum   <=2(11/21)^(2J)[1+3/(4(2J-1))].
```

Already at J=32 the latter two bounds are less than 2^(-24).
Thus, for the endpoints (9), the total relative alias mass S obeys

```text
S<=(1+2^(-20)+2^(-24))(1+2^(-24))^3-1 < 2^(-19).        (10)
```

Before restricting columns, different aliases are orthogonal. Each
normalized segment has modulus at most one. The Frobenius norm
epsilon of the entire physical tail is therefore at most sqrt(3S),
and column restriction can only decrease it: epsilon<1/400.

For direction j=1,2,3 the fraction of cell links not in the tree is
`f_j=1-(L-1)/L^(j+1)>=7/9`; in direction zero it is f_0=1/L.
For u in the physical output plane at (9),
`|u_0|<||u_(1,2,3)||/20`, since |d_c,0|=2 cos(h/2) whereas
`||d_c,perp||<=sqrt(3) pi/64`. All dominant segments have modulus
at least 2L/pi. The dominant restricted three-row matrix therefore
has least singular value sigma satisfying

```text
sigma^2 >= (7/9)(4/pi^2)(1/2)=14/(9pi^2)>1/9.            (11)
```

The operator-norm distance between its row projector and the actual
physical projector is at most
`epsilon/(sigma-epsilon)<3/397<1/100`. This follows directly by
projecting the perturbed matrix orthogonally off the original row
space and using its least singular value, which is at least
sigma-epsilon. Both spaces have dimension three.

Let R_test be the rank-three projector onto the separate input
directions j=1,2,3 with plane wave k_-/L, restricted to their
off-tree links and normalized. At k_- the dominant physical space
is a graph over these three vectors. The norm of its direction-zero
component relative to its other components is at most

```text
(pi/40) sqrt(9/(7L)) < 1/16.                            (12)
```

Its trace against R_test is therefore at least 3-3/256. At k_+,
the corresponding waves have first-coordinate phase separation
`2(pi-h)/L`. At exact separation 2pi/L their normalized overlap
on off-tree links of direction j is
`t_j/(1-t_j)<=2/7`, where `t_j=(L-1)/L^(j+1)`.
Indeed the full-cell wave sum vanishes and the removed tree links
all have r_0=0. Changing the phase by 2h/L costs at most 2h<1/50,
so each overlap is less than 1/3. The direction-zero graph component
is orthogonal to R_test. Thus the dominant physical trace at k_+
is at most 3(1/3)^2=1/3.

The physical projector perturbations cost at most 3/100 in either
trace. The one remaining original row can increase the k_+ trace
by at most one and cannot reduce the k_- trace. Consequently the
full rank-four quotient projector satisfies

```text
Tr(R_test P(k_-))-Tr(R_test P(k_+))
 >=3-3/256-3/100-(1+1/3+3/100)
 =30623/19200 > 3/2.                                    (13)
```

No deep-J numerical inversion of the exponentially ill-conditioned
full Gram is used in (13). In particular the gauge/frame row has
not been silently dropped.

For each fixed transverse frequency R_test is constant as k_0
varies across the interval. Cauchy--Schwarz gives
`|partial_0 Tr(R_test P)|^2<=3||partial_0 P||_HS^2`.
Using the contrast (13), the interval length 2h, and the normalized
transverse volume 64^(-3) yields

```text
integral ||P'||_HS^2 dk/(2pi)^4
 >= [3 L^2/(16 pi h)] 64^(-3) = c_E L^2 J.              (14)
```

Finally, Young's inequality in (6) gives
`V_Q,0>=2||P'||^2-2||[P,C_0]||^2`. Since P has rank four and
the spectrum of C_0 is in [0,L], subtracting (L/2)I shows
`||[P,C_0]||^2=2||(I-P)C_0 P||^2<=2L^2`.
Integrate this bound and use (14) to obtain (8).

The [quotient diagnostic](../../scripts/probe_yang_mills_quotient_lift.py)
and [record](../../data/yang_mills_quotient_lift_diagnostic.json) contain
22 checks: nine original-symbol forest/factorization and curvature
cases, four refined Fourier sections, one exact rational constant
check, and eight deep-roll endpoint cases. The latter evaluate only
the stable physical rows and allow the fourth row its full worst-case
cost; they never invert an underflowed Gram. The small-shape Fourier
checks retain all aliases and include the derivative of the cell
basis. They check formulas, not the original calendar or universal
inequalities by sampling.

This establishes an analytic positive commuting-volume coefficient
for the new quotient lift. Internal gauge coordinates in (1) cost
no selection entropy. It does not establish the needed estimate on
typical quotient backgrounds, control residual coarse-root gauges,
or supply a uniform contraction of the actual retained posterior.
In particular no heat-decay rate, mass gap, new Selected history,
or new Lean endpoint is claimed. Extending the estimate to a useful
event under the actual law remains the next obligation.

### The quotient gain must be tested against the actual retained posterior

There is an exact way to state that next obligation without replacing
the original conditional law. Work with an original lawful level and
its gauge-invariant positive input density F. Let K(q,V) be the
original StepData density, including the sum of all original tag
likelihoods and the original noise. The `BlockControl.gauge` field
of the original [History.lean](../../tmp/ym-20261028-upstream/submissions/openai-20261028/submission/YM/RG/History.lean)
gives K(U,V)=K(q,V) for the internal forest gauge, whose coarse
restriction is identity. Thus (1) also integrates the **joint**
input-output law exactly. Write

```text
F_out(V)=integral F(q) K(q,V) dq,
dPi_V(q)=F(q) K(q,V) dq/F_out(V).                         (1)
```

Pi_V is the actual posterior of the quotient configuration given V.
It is not a comparison Gaussian or a posterior with reweighted tags.
The noise is everywhere positive, and normalized tag masses sum to
one, so F_out is positive for a positive normalized input density.

Let Phi_+ and Phi_- be globally defined smooth quotient
diffeomorphisms, with positive Haar Jacobians J_+ and J_-. A cutoff
of (4) gives such maps; exact matching is required only on an event
E whose trajectories remain in the smaller strict branch. Let
`psi_+ V=exp(b)V` and `psi_- V=exp(-b)V`, link by link, with fixed b.
Assume, for each sign and q in E, that

```text
P_t(Phi_+/- q)=psi_+/- P_t(q),
likelihood(Phi_+/- q,t)=likelihood(q,t) for all tags t.   (2)
```

On the strict branch all original unused tags keep their normalized
constant masses and all predictions agree, as in the earlier lift
construction. The original noise depends on V_e P_t(q)_e^(-1)
through a conjugation-invariant penalty. Simultaneously applying psi
to V and P_t(q) conjugates this argument. Hence (2) implies
`K(Phi_+/- q,psi_+/- V)=K(q,V)` on E.

Define the **full input density ratios**

```text
r_+/- (q)=F(Phi_+/- q) J_+/- (q)/F(q).
```

Changing variables separately for each sign gives the exact identity

```text
E_(Pi_V)[1_E r_+/-]
 = [F_out(psi_+/- V)/F_out(V)]
     Pi_(psi_+/- V)(Phi_+/- E).                           (3)
```

Indeed the numerator on the left is
`integral_E F(Phi q) J(q) K(Phi q,psi V) dq`; substitute q'=Phi q
to obtain the right side. Matching outside E is unnecessary. The
image event Phi E in (3) cannot be silently replaced by E or by
the entire space.

If `(log r_++log r_-)/2>=gamma` throughout E, conditional
Cauchy--Schwarz and (3) imply

```text
Pi_V(E) <= exp(P_psi log F_out(V)-gamma)
           sqrt(Pi_(psi_+ V)(Phi_+ E)
                Pi_(psi_- V)(Phi_- E)),
P_psi h(V)=[h(psi_+ V)+h(psi_- V)-2h(V)]/2.              (4)
```

This exposes the required output-density cost and image-event
probabilities under the original law. The event in full fine
coordinates includes every internal gauge represented by its
quotient point; there is no artificial small-gauge Haar factor.
However (8) in the preceding section is a commuting quadratic
coefficient, not a proof of the hypothesis of (4) on typical
quotient fields. A uniform useful event, control of the output
density cost, and a bridge from such a posterior estimate to the
common one-time heat contraction are still required. This exact
conditional identity does not close any mass-gap requirement.

### The new quotient lift controls slow flux through the calendar

The coefficient of the new quotient lift extends to the original
slow parameters and to a whole shrinking chart. This statement
uses the frozen quotient inverse (3), not either older inverse.
Fix a constant C>=1. With even coarse period M, N=LM, let

```text
E_(L,J,M)(A,C)={q: q_tree=1,
                  max_e ||log q_e||<=C L/N,
                  max_f chord(q_f)<=A/N^2},             (1)
```

where A>=1. All logarithms in (1) are principal logarithms in the
small chart. The original small-link gauged flux belongs to such
a set for fixed C,A: multiplying at most 4(L-1) small tree links
gives the O(L/N) quotient bound, while plaquette chords are gauge
invariant. More generally (1) includes all internal gauge copies
when pulled back to the original field space by the forest map.

Use the preceding centered fine velocity v and coarse velocity b
from the original two-color slow profile. In fine units they obey

```text
||a_N||_infinity<=C_0/N,
||a_N(x+e_j)-a_N(x)||<=C_0/N^2,
||v-a_N||_infinity<=C_0 L/N^2,
b_X=L a_N(LX).                                         (2)
```

There are fixed exponents and constants, independent of M,A and
finer starting depth, such that a bound of the form

```text
T=T_(K,C)(L,J)=C_(K,C)(1+(J+3)L)^a exp(cJ),       T>=2,  (3)
```

can be enlarged finitely to control the inverse chart, the locality
moments below, and all remainders. For sufficiently large M, a
sufficient condition being M>=T^2 after that enlargement, the
quotient flow through every q in (1) has

```text
sup_(|tau|<=1) ||log q_tau||_infinity<=C_1 L/N,
Y_Q(q_tau)=Z(q_tau)+G_zeta(q_tau),
Z=v+embed_off R_Q(q_tau)[b-A_full(q_tau)v],
||Z-a_N||_infinity<=T/N^2,
sup_(tau,f) chord((q_tau)_f)<=(A+T)/N^2.                 (4)
```

Here zeta is the fixed tree sum of v, G_zeta is the corresponding
infinitesimal gauge action, and A_full is the original predictor
derivative with all fine link directions available, evaluated at q.
The gauge part in (4) is retained exactly; it is not a small-error
term whose spatial derivatives are ignored.

**The quotient inverse has the required bounds.** In the notation
of (2) in the forest section, H has row sum at most 4L and column
sum at most L^4. The internal gradient has row sum at most two and
column sum at most eight. Thus, uniformly in period and Bloch mode,

```text
||T_off||_2<=1+8 L^(5/2)<=1+8L^3=:K_T.
```

If the earlier original full Gram satisfies BB*>=kappa I, then
`BB*=B_Q T_off T_off* B_Q*<=K_T^2 B_Q B_Q*`. Consequently

```text
B_Q B_Q* >= (kappa/K_T^2) I.                            (5)
```

The reciprocal kappa bound was polynomial in R=(J+3)L times
exp(cJ). Restricting link columns changes no predictor derivative
bound or finite support. The weighted Neumann-power proof from
the original calendar section therefore applies to (5), with
only additional polynomial factors in L. It bounds R_Q0 and the
inverse in R_Q(q) on a chart of radius at least 1/T. Differentiating
that inverse through order three uses at most four original
predictor derivatives. W is a fixed left/right rotation with
tree sums of length at most 4L. Hence all these derivatives,
summed indices, and first spatial moments are bounded by (3).
Grouping the off-tree coordinates by cells costs only a further
power of L. No exponential in the number of cell links is introduced.

**The cell jumps do not cause a first-order residual.** Since
zeta vanishes at all coarse roots, the original Ward identity is
`A_full(q)G_zeta(q)=0`. As W=v+G_zeta and W_tree=0, it follows
that `A_Q(q)W=A_full(q)v`. Freezing the slow pair in (2) at a row
uses B a=L a for a constant fine field. The weighted first moment
then gives

```text
||b-Bv||_infinity<=T/N^2,
||[A_full(q)-B]v||_infinity
 <=P(R)||log q||_infinity ||v||_infinity.                (6)
```

On the bootstrap chart ||log q||<=C_1 L/N, the second line is
O(P(R)L/N^2), which can be absorbed in T/N^2. No estimate of
neighboring q links is needed for (6). In particular the boundary
jumps are allowed. Multiplying by the bounded R_Q proves the
velocity error in (4), after enlarging T.

The baseline W is bounded by C_2 L/N. Before using the bootstrap,
the same estimates give a bound for Y_Q by
`C_2 L/N+T/N^2+(T/N)||log q||`. Gronwall and the exit-time argument
keep the trajectory within C_1 L/N for |tau|<=1 when M>=T^2.
It remains strictly inside the predictor and inverse charts.

Neighboring Z values differ by at most T/N^2, using (2) and the
uniform error in (4). In a plaquette derivative the transported
Z factors cost at most
`C||q-1||_infinity ||Z||_infinity=O(L/N^2)`. These terms and the
neighboring differences bound the nongauge plaquette speed by
T/N^2. The G_zeta contribution conjugates each plaquette at its
base point and preserves its chord exactly. Removing that base
rotation, or integrating its norm-preserving differential equation,
proves the last estimate in (4), including at zero plaquette chord.

**The asymmetric forest requires two diagonal coefficients.** Let
v_Q,0 and v_Q,1 be the integrated coefficients from the preceding
quotient calculation. They need not be equal. The exact paired
quotient Jacobian satisfies, uniformly for q in (1),

```text
|Vpair_Q(q)-(v_Q,0+v_Q,1) M^2/(64L^2)|<=T M.             (7)
```

To verify the normalization and error in (7), write
`Q=Y_Q div_Haar Y_Q`. It is quadratic in the prescribed parameters.
Its coefficient kernel, first moment, and one additional field
derivative are controlled by (3). Coarse parameters can be measured
as b/L, with the extra L absorbed in these fixed bounds. Freezing
v and b/L to a_N at each cell changes Q by at most T M. Moving
its field argument from identity to q_tau changes it by at most
`T M^4 (1/N)^2 (L/N)<=T M`. These estimates sum all free links;
they are not estimates on one selected cell.

At identity, constant color conjugation invariance makes every
color coefficient proportional to the Euclidean color inner
product. The two active profile colors are pointwise orthogonal,
so their mixed spatial-direction terms vanish after freezing.
Each direction separately has the exact squared-profile sum
`sum_X |a_N(LX,i)|^2=M^2/(32L^2)`. Each diagonal coefficient is
the corresponding finite coarse-frequency average of kappa_Q,i.
The same inverse bound (5) and fixed-order symbol derivatives give
`||grad kappa_Q,i||_infinity<=T`, so its average differs from
v_Q,i by at most T/M. Finally use the paired identity

```text
Vpair_Q(q)=(1/2) integral_(-1)^1 (1-|tau|) Q(q_tau) d tau.
```

This gives the factor 1/64 in (7). It uses each trajectory of the
new quotient flow, not a trajectory of an earlier lift.

**Apply Selected on its original calendar.** Take L=L_m,
J=Calendar.J(m+1), D=D_m and M=period(p)D_m>=4D_m. The original
conditions `log L>J^2 log 2`, `log L=o(log D)`, and J tending to
infinity make every bound (3) satisfy T=D^(o(1)). Thus M>=T^2
eventually holds uniformly over allowed periods. Allow also
A=A_m>=1 with log(1+A_m)=o(log D_m). Applying the earlier actual
represented-source bound to curvature (A_m+T_m)/N^2 gives

```text
sup_(q in E) |P_Phi log F_(H,p,m+1)(q)|
 <=S_m+tail_m(N),       S_m=D_m^(o(1)),
sup_(allowed p,H>=m+2) tail_m(N) ->0.                   (8)
```

This uses the original representation, caps and healthy activities,
not a replacement source density. It is conditional on Selected.
The chart condition and small-curvature threshold both hold at
sufficiently late levels. Since v_Q,1>=0 and eventually
v_Q,0>=c_E L^2J, (7)--(8) imply the uniform paired density gain

```text
P_Phi log F(q)+Vpair_Q(q)>=gamma_(m,p),
gamma_(m,p)=c_E J M^2/128,             q in E.            (9)
```

The threshold for J is the very conservative fixed threshold in
the preceding section; no useful numerical calendar onset is
claimed. Equation (9) is a spatial transport estimate on the
shrinking chart (1), not a bound on generic fluctuating fields.

### The controlled quotient chart is rare under the original law

There is now a probability conclusion, but it is a smallness bound
for the thin chart, not coverage of a typical posterior. Let mu_F
be the normalized original input law presented in forest quotient
coordinates. Choose a smooth cutoff of the quotient vector field
which equals it on the entire trajectory region in (4). Its
globally defined flows Phi_+ and Phi_- are diffeomorphisms. The
cutoff has no derivative contribution along the trajectories in E.
For the full input density ratios r_+,r_- defined in the posterior
section, each change-of-variables integral is exactly one:

```text
E_(mu_F) r_+=E_(mu_F) r_-=1,
E_(mu_F) sqrt(r_+ r_-)<=1.
```

Combining this with (9) gives the conditional-on-Selected theorem

```text
mu_F(E_(m,p)(A_m,C))<=exp(-c_E J M^2/128)                (10)
```

at all sufficiently late levels, uniformly in p and H>=m+2. In
full fine coordinates E includes every internal gauge orbit
represented by the quotient event. Its small probability in (10)
is therefore not an artificial penalty for choosing internal gauges.

The exact posterior identity yields a corresponding bound at
smooth outputs. For fixed C_out and A_out,m=D_m^(o(1)), define

```text
B_(m,p)={V: max_e ||log V_e||<=C_out/M,
              max_f chord(V_f)<=A_out,m/M^2}.            (11)
```

The prescribed coarse velocity b in (2) has norm O(1/M) and
neighboring differences O(1/M^2). Thus the exact left rotations
`psi_tau V=exp(tau b)V` have plaquette chords bounded by
`[A_out,m+C_(C_out)]/M^2` for |tau|<=1 and V in B. Apply the
same represented-source estimate at output level m to obtain

```text
sup_(V in B) |P_psi log F_out(V)|<=S_out,m+tail_out,m(M),
S_out,m=D_m^(o(1)),          sup_p tail_out,m(M)->0.       (12)
```

Here F_out is exactly the original push of the input law, as
identified by the lawful Selected history. Its level-m cap
estimates use the preceding block length L_(m-1). This costs no
new scale assumption: `D_m=L_(m-1)D_(m-1)` and Gentle imply
`log D_m/log D_(m-1)->1`, so the preceding subpower estimates are
also subpower in D_m. Bounds remain uniform in the finer depth.

The posterior inequality (4) retains the two image events. Bounding
their probabilities by one and using (9),(12) gives, after a further
uniform onset if necessary,

```text
sup_(V in B_(m,p)) Pi_V(E_(m,p)(A_m,C))
 <=exp(-c_E J M^2/256).                                 (13)
```

In particular this E cannot simultaneously be proposed as a chart
of posterior probability bounded below by a positive constant at
those outputs. Equations (10)--(13) do not exclude other charts,
larger curvature scales, or a multiscale argument. They do not
establish whether the smooth output set B is typical either.

The [quotient-calendar diagnostic](../../scripts/probe_yang_mills_quotient_calendar.py)
and [record](../../data/yang_mills_quotient_calendar_diagnostic.json)
check 17 cases: six directional curvature comparisons with the
same asymmetric forest, six exact non-Abelian forest and plaquette
jet comparisons, and five full-alias flat quotient inverses applied
to the original slow parameters. The plaquette comparisons retain
the vertical conjugation term. Their added off-tree correction is
an arbitrary test velocity of size N^(-2), not a numerically
integrated predictor correction. The flat inverse checks separately
test original matching and both profile normalizations. Small grids
do not satisfy the original patch buffer and do not simulate a
Selected density or certify calendar inequalities by sampling.

These analytic estimates settle the cell-jump and internal-gauge
cost for this thin-event transport. The missing mass-gap step is
control at the fluctuation scales of the actual retained law and
its relation to a common one-time heat contraction. No mass gap,
new Selected history, or new Lean verification is claimed.

### The actual noise has a joint plaquette-energy variance floor

The scalar plaquette energy retains a noise contribution that is
useful for normalized contraction. This calculation uses the actual
compact SU2 noise, arbitrary predicted configurations, and every
original tag weight. It needs no small-link gauge or smooth-field
event. Assume the coarse torus has side at least three, so distinct
elementary plaquettes share at most one stored edge.

Conditional on the input and original tags, fix the prediction P
and write V_e=eta_e P_e. The independent original noises have
concentration alpha=beta_fine kappa. Write eta=(s,v) and set

```text
A=I_2(alpha)/I_1(alpha),       b=A/alpha,
E s=A,       Var(s)=u=1-3b-A^2,
E v=0,       Cov(v)=b I_3,       E[(s-A)v]=0.
```

Let H_f be the predicted plaquette holonomy, x_f=Re H_f and
h_f=Im H_f. Let D_P be the covariant plaquette derivative defined
in the earlier noise section. Define two real matrices, whose
columns are respectively stored edges and stored edge-color pairs:

```text
K_(f,e)=x_f 1_(e in f),
J_(f,e,a)=-<h_f,(D_P)_(f,e) e_a>.
```

J is the derivative of Re H_f under imaginary left increments of
the stored links. Denote the actual output energy by
`E_f(V)=price(H_out,f)=1-Re H_out,f`. Then its exact conditional
covariance matrix is

```text
Cov_noise(E | P)
 =A^6 [u K K*+b J J*]+diag_f[r+c x_f^2],               (1)
r=[1-(1-4b)^4]/4-4A^6 b,
w=u-b=1-4b-A^2,
c=w^2(6A^4+4A^2 w+w^2)
 =w^2[(w+2A^2)^2+2A^4]>=0.
```

To see the off-diagonal formula, hold one eta_e fixed and average
the other three around a face. The centered conditional mean of
Re H_out,f is exactly
`A^3[x_f(s_e-A)+(J v_e)_f]`. Faces sharing that edge are independent
after conditioning on it; faces without a common edge are independent.
The radial and imaginary parts of eta_e are uncorrelated. This
proves every off-diagonal entry of the displayed Gram matrix.

For the diagonal, moving deterministic links through the independent
central noise gives the same four-noise law followed by H_f. Its
scalar variance is

```text
Var_noise(Re H_out,f | P)
 =t+[d-A^8]x_f^2,
d=(1-4b)^4,       t=(1-d)/4.                            (2)
```

The diagonal of the first term in (1) is
`4A^6[u x_f^2+b(1-x_f^2)]`. Subtracting it from (2) proves the
residual in (1), including the coefficient c. Equivalently, expand
each noise as A times identity plus a centered quaternion. The
terms containing at least two distinct centered noises have zero
conditional mean given any one edge. Their covariance between
different faces is zero. The diagonal residual is their variance,
not an independence claim between different terms of the update.

**A quantitative positive lower bound.** Put z=u+3b=1-A^2.
For a product of n independent centered quaternion noises, its
scalar second moment is `(z^n+3w^n)/4` and each imaginary second
moment is `(z^n-w^n)/4`. This follows by quaternion multiplication
and the diagonal one-link second moments. Expanding the n=2,3,4
terms of the imaginary residual gives the positive polynomial

```text
r=12A^4 b(u+b)
   +4A^2 b(3u^2+6ub+7b^2)
   +4u^3 b+12u^2 b^2+28u b^3+20b^4
 >=12A^4 b^2+28A^2 b^3+20b^4>0.                        (3)
```

There is a geometric explanation for the leading term. Project
onto products of two imaginary noise coordinates on two different
edges of a face. The corresponding 3 by 3 coefficient matrix has
squared Frobenius norm `A^4(2+x_f^2)`. Its six edge pairs therefore
contribute at least 12A^4 b^2 to that face's residual variance.
Each pair belongs to only one elementary face, and different
pairs give orthogonal functions of the independent noises. These
contributions cannot cancel in a linear combination of face energies.

The earlier spherical-integral bound `A>=1-3/(2alpha)` implies
A>=29/32 for alpha>=16. Since `12(29/32)^6>6`, (1)--(3) yield

```text
Cov_noise(E | P) >= r I >= (6/alpha^2) I,   alpha>=16.   (4)
```

This is a joint counting-l2 bound, uniform in volume and P. The
identity matrix indexes distinct elementary plaquettes once each.
No comparison between gauge-related predictions is required.

Let mu be any input probability, nu its actual pushed law, and
`T E_f(U)=E[E_f(V)|U]`, including the original tag average. Total
covariance first over noise and then over tags preserves (4):

```text
Cov_nu(E)-Cov_mu(T E) >= r I.                           (5)
```

The extra conditional tag covariance is positive semidefinite.
Thus for any real face weights a, including signed weights,
`Var_nu(sum a_f E_f)-Var_mu(T sum a_f E_f)>=r sum a_f^2`.
This already concerns the actual input/output channel. No hypothesis
about the input being Wilson, Gaussian, or Selected is needed.

### Single-plaquette contraction improves to a polynomial noise loss

For one plaquette the best bound over arbitrary distributions of
the predicted holonomy can be calculated explicitly. Set

```text
s_4=(1+3d)/4,       u_4=s_4-A^8,
q_energy(alpha)=A^8/s_4=4A^8/[1+3(1-4b)^4] < 1.          (6)
```

Let X=Re H_f under the actual input/tag distribution. Before
discarding the tags, the conditional output mean is A^4 X. Its
variance is A^8 Var X, whereas total output variance is exactly

```text
Var_nu(E_f)
 =A^8 Var X+u_4+(A^8-d)(1-E X^2).                      (7)
```

The earlier proof that b(alpha) is decreasing gives
`u=A'(alpha)<=b`, hence `A^2>=1-4b>=0` and A^8>=d.
Since Var X<=1, (7) implies

```text
Var_mu(T E_f)<=q_energy(alpha) Var_nu(E_f).              (8)
```

Averaging tags cannot increase the numerator. Equal weights on
predicted holonomies +1 and -1 attain (6) for the central-noise
mixture channel, so the coefficient is optimal over arbitrary
prediction mixtures. It is not asserted that this extremal mixture
is realized by the original selected predictor or its actual law.

The [standard large-argument Bessel expansion](https://dlmf.nist.gov/10.40.E1)
gives A=1-3/(2alpha)+3/(8alpha^2)+O(alpha^(-3)). Substitution
in (6) yields the derived asymptotic

```text
1-q_energy(alpha)=24/alpha^2+O(alpha^(-3)).               (9)
```

This improves the earlier density-floor loss exp(-8alpha) for
this particular observable. It is not a bound for all bounded
functions of the four links. For two plaquette energies with
disjoint endpoint supports, the existing exact conditional
factorization and (8) give normalized absolute correlation at
most q_energy(alpha). This bound still has no decay with their
separation.

Useful nonasymptotic bounds are

```text
9/alpha^2 <=1-q_energy(alpha)<=232/alpha^2,   alpha>=16.  (10)
```

For the lower bound, at H=+1 the six two-imaginary-noise terms
alone contribute 18A^4 b^2 to u_4. Since s_4<=1 and
`18(29/32)^6>9`, this proves the first inequality. For the upper
bound, write t=1-s for one link. Its density is proportional to
`exp(-alpha t) t^(1/2)(2-t)^(1/2)` on [0,2]. Relative to the
Gamma density proportional to `exp(-alpha t)t^(1/2)` on [0,infinity),
the extra factor is decreasing. Pairwise covariance of decreasing
and increasing functions is nonpositive, so
`u=Var(s)<=E t^2<=15/(4alpha^2)`. The previous upper bound is
r<=36/alpha^2. Also -b<=w<=0 and b<=1/4 imply
`c<=7/alpha^2`. The exact identity
`u_4=4A^6u+r+c` now gives u_4<=58/alpha^2; use s_4>=1/4.

**These stronger noise-only losses are still summable.** For any
sequence alpha_j>=c_0(j+1), (10) gives a finite sum of losses.
Choose a tail with 232/alpha_j^2<=1/2. Since log(1-x)>=-2x on
[0,1/2], every finite tail product has the positive lower bound

```text
product_(j=j_0)^n q_energy(alpha_j)
 >= exp(-464 sum_(j>=j_0) alpha_j^(-2)) > 0.              (11)
```

The original Selected coupling bands and D_j>=3^j give such a
linear lower bound for alpha_j=kappa beta_(j+1) at late levels,
uniformly over allowed periods and finer starting depths. Thus
even if (8) were available for every successively transferred
observable, multiplying these noise-only coefficients would not
force the bound to zero along the ultraviolet tail. This is a
lower bound on upper-bound coefficients, not on actual correlations.
Moreover, a transferred plaquette energy is a nonlinear function
of the fine prediction; the linear energy class is not closed.

### An actual energy covariance ceiling would give a uniform one-step loss

The joint floor (5) identifies an actual-law target that avoids
the summable coefficient (6). Suppose at output coupling beta>0
one can prove the **joint** bound

```text
Cov_nu(E) <= (K/beta^2) I                               (12)
```

with K independent of volume and the relevant level. Then (5)
implies for every linear combination F of plaquette energies

```text
Var_mu(TF)<=[1-r beta^2/K] Var_nu(F).                    (13)
```

Indeed (12) gives `sum a_f^2>=beta^2 Var_nu(F)/K` in (5).
Consistency of (5),(12) ensures r beta^2<=K. This is a bound using
the actual output variance; no reference measure has been substituted.
A bound only on the mean energy, or a variance bound for each
plaquette separately, does not supply the joint operator estimate
(12).

Along the original Selected calendar, beta is beta_m and
alpha=kappa beta_(m+1). The coupling bands and Gentle give
`hatBeta_(m+1)/hatBeta_m->1`. In particular, eventually
`beta_m/beta_(m+1)>=1/8`. Combining this with (4) gives the
sufficient uniform coefficient

```text
Var_mu(TF) <= (1-delta) Var_nu(F),
delta=min(1/2, 3/(32 K kappa^2))>0,                     (14)
```

provided (12) holds uniformly. This discharges the noise part of
that conditional one-step argument. It does not prove (12).

The proposed ceiling is not itself a mass-gap assumption. For
example, let three independent massless Gaussian curvature fields
on a finite periodic lattice have covariance P/beta, where P is
the orthogonal projection onto exact two-forms after omitting the
zero potential modes. For `E_f=(1/2)sum_a F_(f,a)^2`, Wick's
identity gives

```text
Cov(E)=(3/(2 beta^2))(P circ P) <= (3/(2 beta^2)) I.      (15)
```

Here circ is entrywise multiplication. The Schur product theorem
and 0<=P<=I give `P circ P<=I circ P=diag(P)<=I`.
This comparison remains massless. It neither handles physical
winding modes by itself nor identifies the nonlinear Yang--Mills
law with a Gaussian. Transferring a bound such as (12) to the
actual law is still an analytic obligation.

The [energy-noise diagnostic](../../scripts/probe_yang_mills_energy_noise.py)
and [record](../../data/yang_mills_energy_noise_diagnostic.json)
contain 44 cases: 12 local scalar decompositions and pair tensors,
six joint covariance matrices with 240 shared-edge comparisons,
18 actual-noise prediction mixtures, six high-precision coefficient
checks, one summable-loss example, and one finite massless Gaussian
benchmark. The one-link cubature is exact through second quaternion
moments, which suffices for the tested multiaffine-loop covariances;
it is not an exponential-moment quadrature. The original input
distribution is not numerically sampled, and no finite examples
certify the universal inequalities in place of their analytic proofs.

The remaining requirements include proving the actual joint ceiling,
controlling an observable class through the original nonlinear
transfer, and converting the resulting spatial or conditional
estimates into the common heat contraction. A one-step result for
linear energy observables does not supply those steps. No mass
gap, new Selected history, or new Lean verification is claimed.

### Energy moments pass through the actual noise with an explicit budget

The preceding joint lower bound has a complementary upper bound. It
reduces a uniform output energy covariance ceiling to estimates on the
original prediction under the actual joint input/tag law. All statements
about the noise in this section hold for arbitrary predictions, without
a Gaussian substitution or a small-field restriction. Use coarse side
at least three and the same notation A,b,u,r,c,K,J as above; below the
matrix J in the noise formula is unrelated to the integer roll depth.

Each face has four stored edges and each edge belongs to six faces.
For real face weights a, Cauchy--Schwarz on the at most six incident
faces gives

```text
||K* a||^2 <= 24 sum_f x_f^2 a_f^2 <= 24 ||a||^2,
||J* a||^2 <= 24 sum_f |h_f|^2 a_f^2.
```

The four blocks of D_P are orthogonal rotations with signs, so every
local row in J has length |h_f|. Moreover
`|h_f|^2=(1-x_f)(1+x_f)<=2 E_f(P)`. Put
`m_P=sup_f E_input,tags E_f(P)`. The already proved coefficient
bounds `u<=15/(4 alpha^2)`, `b<=1/alpha`, `r<=36/alpha^2`, and
`c<=7/alpha^2` therefore imply

```text
E_input,tags Cov_noise(E | P)
 <= [133/alpha^2+48 m_P/alpha] I.                       (1)
```

Here 133=24*(15/4)+36+7, and A^6<=1 was used. These are joint
counting-l2 inequalities, including signed face sources. The exact
conditional expectation and total covariance are

```text
E_noise E_f(V)=1-A^4+A^4 E_f(P),
Cov_output(E)=A^8 Cov_input,tags(E(P))
                 +E_input,tags Cov_noise(E | P).        (2)
```

Since `1-A^4<=4(1-A)<=6/alpha`, (1)--(2) show

```text
sup_f E_output E_f <= m_P+6/alpha,
Cov_output(E) <= A^8 Cov_input,tags(E(P))
                      +[133/alpha^2+48 m_P/alpha] I.    (3)
```

The covariance on the right includes fluctuations of the tags.
Replacing it by covariance of the tag-averaged prediction would
omit a positive conditional covariance and would not prove (3).

For alpha=kappa beta_f, suppose the prediction satisfies

```text
m_P <= M_P/beta_f,
Cov_input,tags(E(P)) <= K_P/beta_f^2 I.
```

Writing theta=beta_c/beta_f, the dimensionless output budgets obey

```text
M_c <= theta [M_P+6/kappa],
K_c <= theta^2 [A^8 K_P+133/kappa^2+48 M_P/kappa].       (4)
```

This is an exact sufficient reduction for the actual channel. For
example, if theta<=1 and an independent argument supplied
`M_P<=eta_M M_f+epsilon_M`, `K_P<=eta_K K_f+epsilon_K`, with
nonnegative errors and `0<=eta_M,eta_K<1` uniformly, then

```text
Mbar >= (epsilon_M+6/kappa)/(1-eta_M),
Kbar >= [epsilon_K+133/kappa^2
           +48(eta_M Mbar+epsilon_M)/kappa]/(1-eta_K)    (5)
```

are invariant upper budgets, provided the starting law fits them.
The original Selected drift estimate supplies theta<=1 on its
eventual tail: the drift/log L bound is at most J^(-2), which is
eventually smaller than the positive slopeConstant. Initial budgets
and the prediction inequalities are still additional requirements.
If only eta_M=eta_K=1 is available, (5) is unavailable; the fixed
additive noise terms cannot simply be discarded. This argument does
not establish the required strict prediction contraction.

### The original linear predictor smooths Gaussian energy at order J inverse squared

There is a volume- and block-length-uniform bound stronger than the
earlier constant Gaussian energy ceiling. It extends the previous
single-face, nonwrapping roll estimate to the joint energy covariance,
including wrapped finite tori and the full original frame derivative.
It concerns the quadratic energy
of the full original predictor's derivative at the identity on its
minimizing branch. It does not approximate the actual input/tag law
without further estimates. In particular, no fallback tags or
physical harmonic sectors are discarded from the nonlinear problem.

Take odd L>=3, integer J>=2, a fine torus of side LM and a coarse
torus of side M>=2. Use three independent centered real Gaussian
link fields with covariance G/beta, where in Fourier coordinates
`G(q)=lambda(q)^(-1) I_4` for nonzero q and G(0)=0, and
`lambda(q)=sum_i |exp(i q_i)-1|^2`. This is a specified massless
comparison law. Omitting its zero potential modes is not a gauge
argument eliminating physical winding modes in Yang--Mills.

Let d_f(q) and d_c(k) be the fine and coarse curl matrices. The
original derivative has symbol `B(q)=diag(W(q) S_i(q))-d_c,grad(k)m(q)`
as derived in the exact-lift section, including the original frame
row m(q). For every alias `q=(k+2pi a)/L`, coarse curl annihilates
that row exactly and `d_c,grad,i=S_i d_f,grad,i`. Consequently

```text
(d_c B A)_(ij)(q)=W(q) S_i(q) S_j(q) (d_f A)_(ij)(q).   (6)
```

This cancels the frame only after taking curl; it does not change
the original link predictor. The fine curvature covariance at
beta=1 is the projection `P(q)=d_f(q)d_f(q)*/lambda(q)`, with
`0<=P(q)<=I_6` and P(0)=0. With D_S diagonal on face orientations
and entries S_i S_j, the coarse curvature spectrum per color is

```text
Gamma(k)=L^(-4) sum_(a in Z_L^4)
            |W(q_a)|^2 D_S(q_a) P(q_a) D_S(q_a)*.       (7)
```

The normalization is the unitary Fourier normalization; each
downsampling alias has amplitude L^(-2). All L^4 aliases remain.
Since |S_i|<=L, (7) gives

```text
0<=Gamma(k)<= product_i g_J(k_i) I_6,
g_J(k)=sum_(a=0)^(L-1) |u_L((k+2pi a)/L)|^(2J).         (8)
```

Also Gamma(0)=0 exactly: the coarse curl is zero there. In (7),
the zero fine mode has P=0, and every other alias at k=0 has
a vanishing roll factor.

**A uniform alias estimate.** Discrete Fourier orthogonality gives
`sum_a |u_L((k+2pi a)/L)|^2=1`. For principal k in [-pi,pi], the
largest absolute alias value occurs at q=k/L: all aliases have
the same absolute sine numerator, and this one has the smallest
absolute sine denominator. If X,Y are independent uniform integers
in {0,...,L-1}, then

```text
1-|u_L(k/L)|^2
 =E[1-cos(k(X-Y)/L)]
 >= (2/pi^2)(k^2/L^2) E[(X-Y)^2]
 = (L^2-1) k^2/(3 pi^2 L^2)
 >= a_0 k^2,           a_0=8/(27 pi^2).                 (9)
```

The cosine inequality applies because |k(X-Y)/L|<=pi. Multiplying
the alias Parseval identity by the largest (2J-2)-th power gives

```text
g_J(k)<=exp[-a_0(J-1) k^2],
0<=Gamma(k)<=exp[-a_0(J-1)|k|^2] I_6,   Gamma(0)=0.    (10)
```

**A finite-volume heat sum with the zero mode removed.** For t>0,
extend the centered Fourier grid to (2pi/M) Z^4. The max-norm
shell of radius r>=1 has `64r^3+16r<=80r^3` points. With
`lambda=4pi^2 t/M^2`, for x in [r-1,r] we have
`r^3 exp(-lambda r^2)<=(x+1)^3 exp[-lambda(x+1)^2/4]`.
Integrating and summing yields

```text
M^(-4) sum_(k!=0) exp(-t |k|^2)
 <= (80/M^4) sum_(r>=1) r^3 exp(-lambda r^2)
 <= 640/(M^4 lambda^2)=40/(pi^4 t^2).                  (11)
```

Let C be the real coarse curvature covariance per color at beta=1,
including all faces and positions. Equations (10)--(11) imply

```text
0<=C<=I,       max_f C_ff<=h_J,
h_J=min{1,3645/[8(J-1)^2]}.                            (12)
```

There is no finite-volume zero-mode floor in (12), because Gamma(0)
vanishes before applying the sum estimate. For the quadratic
linearized predicted energy `Q_f=(1/2)sum_(a=1)^3 F'_(f,a)^2`,
Wick's formula and the Schur product theorem give

```text
sup_f E Q_f <= 3h_J/(2 beta),
Cov(Q)=3/(2 beta^2) (C circ C)
      <=3/(2 beta^2) diag(C)
      <=3h_J/(2 beta^2) I.                             (13)
```

The middle inequality follows from `(I-C) circ C>=0`. Thus both
normalized moments of this particular original linear prediction
are O(J^(-2)), uniformly in L and M. This improves the constant
Gaussian comparison ceiling; it is not an actual-law prediction
estimate, a spatial exponential bound, or a physical mass gap.

### What remains to transfer the energy estimate beyond Gaussian inputs

The preceding formulas give a precise sufficient next target. In
centered real coordinates, suppose the actual fine law satisfied
the already described weighted Poincare inequality

```text
Var_mu(f)<=P_0/beta E_mu[grad(f)^T G grad(f)]
```

for linear and quadratic polynomials, with a uniform P_0 and the
same zero-mode-removed Green matrix. The linear tests give
`Cov_mu(A)<=P_0 G/beta`. Applying the inequality to each real
quadratic source gives `Var_mu(Q_source)<=2P_0^2 Var_Gaussian(Q_source)`.
Therefore (13) would imply

```text
sup_f E_mu Q_f<=3P_0 h_J/(2 beta),
Cov_mu(Q)<=3P_0^2 h_J/beta^2 I.                        (14)
```

If actual prediction energies could then be written as E(P)=Q+R
under the full input/tag law with

```text
sup_f |E R_f|<=epsilon_M/beta,
Cov(R)<=epsilon_K/beta^2 I,
```

then for every delta>0 the sourcewise variance triangle inequality
would give

```text
M_P<=3P_0 h_J/2+epsilon_M,
K_P<=(1+delta)3P_0^2 h_J+(1+1/delta)epsilon_K.           (15)
```

Small, uniform errors in (15) would fit the actual-noise budget
(4). Neither the required real-coordinate comparison nor the
remainder estimates are proved. They must include branch/tag
fluctuations, nonlinear frame and predictor terms, and physical
harmonic backgrounds. The earlier shrinking smooth-field events
are rare under the relevant law, so their deterministic Taylor
bounds cannot be used as typical-field remainder estimates. In
particular, fixed-patch constants growing with L do not by themselves
establish uniformity along the original calendar.

The [energy-propagation diagnostic](../../scripts/probe_yang_mills_energy_propagation.py)
and [record](../../data/yang_mills_energy_propagation_diagnostic.json)
check 71 cases: 16 alias Parseval/decay cases, 12 full original-frame
curl identities, 20 finite heat sums, 13 complete finite Gaussian
covariance spectra, nine actual-noise upper bounds over arbitrary
prediction mixtures, and one conditional budget recursion. The
Gaussian checks retain every alias and use Fourier inversion and
Wick covariance of all face pairs. Their small tori do not meet
the original patch buffer. The prediction mixtures are not samples
from a Selected input law, and the budget parameters are illustrative
hypotheses. Finite checks validate implementation and normalization;
the universal bounds above are written analytic derivations.

The remaining physical steps also include closure of an observable
class under transfer and a bridge to the common heat contraction.
Even a full energy covariance ceiling alone would not prove a mass
gap, as the massless comparison demonstrates. No new Lean theorem,
Selected history, nonlinear covariance ceiling, or mass gap is
claimed by this calculation.

### A joint energy ceiling does not close the linear quadratic observable class

The energy-ceiling route has two separate requirements: the ceiling
itself and control of the observables generated by transfer. There is
an explicit obstruction to replacing the latter requirement by a
uniform contraction on **all quadratic observables of linear curvature**.
The obstruction persists when the additive noise uses the exact compact
SU2 distribution instead of Gaussian coordinates. It concerns the
linear additive comparison, not the actual nonlinear group channel.

Keep the original full linear predictor and its aliases from the
preceding section. Start with three independent Gaussian fine potentials
of covariance G/beta, with their zero modes removed. Let X denote the
predicted coarse curvature. Add independent original noise imaginary
coordinates v_e linearly:

```text
Z=X+d v,          alpha=kappa beta.
```

Here d is the coarse curl. This is the same additive comparison used
earlier. Products of SU2 links, nonlinear frame and predictor terms,
and the actual input/tag law have not been identified with this model.

**The exact fourth cumulant of the compact noise is nonpositive.**
Let `b=A(alpha)/alpha` as before. Rotational invariance in the three
imaginary coordinates and the spherical partition function give

```text
E v_a v_b = b delta_ab,
E v_a v_b v_c v_d
 =t_4 (delta_ab delta_cd+delta_ac delta_bd+delta_ad delta_bc),
t_4=(1-4b)/alpha^2,
d_4=t_4-b^2=b'(alpha)/alpha<0.                         (1)
```

For example, expand
`E exp(h v_1)=H(sqrt(alpha^2+h^2))/H(alpha)` through h^4.
The identity `H''+3H'/alpha=H` gives `E v_1^4=3t_4`.
The earlier proof that b is strictly decreasing gives the sign of
d_4. This uses fourth moments of the actual law; the earlier
second-moment cubature would not justify (1).

For deterministic real edge coefficients w_e put
`Y=sum_e w_e v_e`, `n=b sum_e w_e^2`, and `s_4=sum_e w_e^4`.
Independence and (1) imply

```text
Cov(Y)=n I_3,
E |Y|^4=15 n^2+15 d_4 s_4.                            (2)
```

Let an independent three-dimensional Gaussian X_0 have covariance
s I_3, with s>0, and set `Q=|X_0+Y|^2/2`. Direct expansion gives

```text
Var(Q)=(3/2)(s+n)^2+(15/4)d_4 s_4,
Var(E[Q|X_0])=(3/2)s^2,
q_quad := Var(E[Q|X_0])/Var(Q)
        =s^2/[(s+n)^2+(5/2)d_4 s_4]
        >= [s/(s+n)]^2.                              (3)
```

The denominator is positive; total variance also gives q_quad<=1.
Thus using the exact compact noise in this additive model does not
improve the following long-wavelength upper bound on the variance
loss over the Gaussian-noise comparison.

**An exact original-predictor mode.** Take a coarse torus of side
M>=5, `k=2pi/M`, and the real normalized face test

```text
f(x)=sqrt(2/M^4) cos(k x_0)
```

on orientation (0,1), zero on other orientations. For this axial
frequency the full predicted curvature covariance per color is

```text
s=g_(J+1)(k)/beta,
g_(J+1)(k)=sum_(a=0)^(L-1)
             |u_L((k+2pi a)/L)|^(2J+2).               (4)
```

To obtain (4), retain all four-dimensional aliases in (7) of the
preceding section. Every nonzero transverse alias has a vanishing
roll factor. For the remaining aliases, `P_(01,01)=1`,
`S_1=L`, and `|S_0|=L|u_L|`. This gives (4), including its L^(-4)
normalization. The frame cancels only after curl, as before.

The Fourier test applied to d v has weights `w=d* f` only on
direction-1 edges. Summing the squared and fourth powers of their
sine profile gives

```text
lambda=4 sin(k/2)^2,
sum_e w_e^2=lambda,
sum_e w_e^4=3 lambda^2/(2M^4),
n=b lambda.                                          (5)
```

The fourth-power formula uses M>=5, so the second and fourth
harmonics average to zero. The observable in (3) is now
`Q=|sum_x f(x) Z_(01)(x)|^2/2`. It is a bilocal quadratic
observable of nonzero linear curvature modes. It is invariant
under linear gradient gauge changes and common color rotations;
it is not being asserted to be an exact non-Abelian local-gauge
observable of group-valued links.

For the nearest alias, `1-cos(t)<=t^2/2` gives
`|u_L(k/L)|^2>=1-k^2/12`. Bernoulli's inequality therefore gives

```text
g_(J+1)(k)>=1-(J+1)k^2/12>=1/2
```

whenever `(J+1)k^2<=6`. The original patch buffer
`100((J+3)L+1)<=LM` implies this condition. Since `beta b<=1/kappa`,
(3)--(5) then imply

```text
0<=1-q_quad <=2n/s<=4 beta b lambda
                     <=16pi^2/(kappa M^2).            (6)
```

At fixed L,J,beta,kappa, the sharper asymptotic is

```text
M^2(1-q_quad) -> 8pi^2 beta b>0.                       (7)
```

Indeed g_(J+1)(k)->1, M^2 lambda->4pi^2, and the fourth-cumulant
term in (3) is O(M^(-8)). These are nonzero modes at every finite M.
Consequently no q<1 independent of volume contracts every quadratic
observable for this linear comparison channel. Removing the exact
zero mode does not fix the obstruction.

**The joint local energy ceiling nevertheless holds in the same model.**
Let C be the full scalar curvature covariance of Z for one color,
and let H_(f,e)=d_(f,e)^2 be the unsigned face-edge incidence matrix.
For local quadratic energies `E_f=|Z_f|^2/2`, (1) gives exactly

```text
Cov(E)=(3/2)(C circ C)+(15/4)d_4 H H*.                 (8)
```

The second term is negative semidefinite. The Gaussian predictor
has covariance at most I/beta, and `d d*<=16 I`, so

```text
0<=C<=(1+16/kappa) I/beta,
Cov(E)<=(3/2)(1+16/kappa)^2 I/beta^2.                  (9)
```

The last step is the Schur product bound used earlier. Thus the
desired form of joint local energy ceiling coexists with (6) in
this comparison. Enlarging to all quadratic observables loses a
uniform contraction. This does not characterize the smallest
class generated by repeated original transfer, and does not rule
out a smaller class with quantitative localization costs. Those
are separate analytic questions.

### The actual nonlinear noise dominates the linear noise sufficiently far in the infrared

The preceding obstruction cannot simply be transferred to the
group update. Even at the identity prediction P_e=1, the already derived exact
covariance of actual output imaginary plaquette holonomies is

```text
Cov(Im H_out)=b A^6 d d*+r I,
r=[1-(1-4b)^4]/4-4A^6 b>0.                            (10)
```

In an axial transverse mode the linear term is b A^6 lambda,
whereas the residual term is r, including at zero momentum.
At large alpha, `b A^6=alpha^(-1)+O(alpha^(-2))` and
`r=12alpha^(-2)+O(alpha^(-3))`. Hence for large M,

```text
r/(b A^6 lambda) ~ 3M^2/(pi^2 alpha).                 (11)
```

The terms become comparable at `M ~ pi sqrt(alpha/3)`. More
precisely, for every fixed alpha>0 the ratio in (11) diverges
with M. Therefore this residual cannot be treated as a uniformly
small relative error in the linear noise covariance over all
nonzero modes. Keeping the exact one-link noise distribution but
adding its imaginary coordinates linearly, as above, still omits
this term.

This identifies a necessary issue for an infrared argument:
nonlinear plaquette fluctuations must be retained when comparing
the relevant variances. A positive covariance floor is not by
itself a spectral gap. Equations (10)--(11) do not bound the
actual prediction law, quadratic transfer on that law, spatial
decay, or the physical heat operator. They explain why the linear
quadratic obstruction is not a proof that the Yang--Mills theory
is gapless and why an error estimate must use the full covariance.

The [quadratic-closure diagnostic](../../scripts/probe_yang_mills_quadratic_closure.py)
and [record](../../data/yang_mills_quadratic_closure_diagnostic.json)
check 55 cases: five independent radial fourth-moment quadratures,
two two-noise vector quadratures, 12 full original-symbol axial
covariances, four real-mode weight identities, 12 long-wavelength
losses satisfying the actual patch buffer, eight joint energy
spectra for the additive comparison, and 12 actual nonlinear
noise crossover values. The angular quadrature is exact through
degree four; its radial part is numerical. The finite full-energy
spectra use small tori that do not satisfy the patch buffer. No
Selected law is sampled. The all-volume statements are the written
arguments above, not conclusions from these finite checks.

The next analytic target is a nonlinear transfer estimate in an
observable class broad enough for the physical heat criterion,
retaining the residual in (10). The full-law energy ceiling and
its prediction remainder are still open. No new Lean theorem,
actual-channel no-go result, or mass-gap certificate is claimed.

### The actual noise controls fixed-degree products on disjoint faces

The nonlinear scalar-energy floor extends to a larger class of
gauge-invariant observables. Fix elementary plaquettes f_1,...,f_n
whose stored edge sets are pairwise disjoint. Conditional on the
original input U and all original tags, their output energies E_i
are independent under the actual compact group noise. Their
conditional variances v_i(P) obey the earlier bound

```text
v_i(P)>=r(alpha)>=6/alpha^2,     alpha>=16.             (1)
```

Let d>=1 and choose deterministic centers c_i, such as the actual
output energy means. For each d-element subset S of {1,...,n}, put
`Phi_S=product_(i in S)(E_i-c_i)`. Let `F_a=sum_S a_S Phi_S`,
allowing arbitrary real coefficients. Conditional on U and the tags,
write `E_i-c_i=eta_i+m_i`, where eta_i is conditionally centered and
`m_i=E_noise E_i-c_i`. Expand the product in the independent eta_i.
Different subsets of eta coordinates are orthogonal: some independent
coordinate appears once in their product and has mean zero. In
particular, the degree-d part of F_a is exactly
`sum_S a_S product_(i in S) eta_i`. It follows that

```text
Var_noise(F_a | U,tags)
 >= sum_S a_S^2 product_(i in S) v_i(P)
 >= r(alpha)^d sum_S a_S^2.                            (2)
```

No independence of the predictions or tags is used. Averaging over
the actual input/tag law and applying total variance gives, for the
actual backward operator T and pushed probability nu,

```text
Var_nu(F_a)-Var_mu(T F_a)>=r(alpha)^d ||a||_2^2.        (3)
```

Thus if the actual centered-product covariance satisfies

```text
Cov_nu((Phi_S)_(|S|=d)) <= K_d beta_c^(-2d) I,          (4)
```

then (3) gives a contraction with loss at least
`(r(alpha) beta_c^2)^d/K_d`. Along the eventual Selected tail,
`alpha=kappa beta_f` and `beta_c/beta_f>=1/8`, so a sufficient
uniform coefficient at this fixed degree is

```text
Var_mu(T F_a)<=(1-delta_d) Var_nu(F_a),
delta_d=min{1/2, [3/(32 kappa^2)]^d/K_d}>0.             (5)
```

Equation (4) remains a hypothesis. The result is uniform in the
number of chosen faces if K_d is, but it does not give a constant
uniform in d. Edge disjointness is essential to this proof; shared
edges, repeated energy factors, and arbitrary mixtures of degrees
are not covered by its top-degree argument. Nor are these
homogeneous classes known to be closed under the original nonlinear
backward operator. Plaquette traces alone do not represent every
gauge-invariant observable needed for the physical heat criterion.

### Energy pairs have an exact noise decomposition and a third-moment budget

For d=2 the noise contribution can also be written exactly. Index
unordered pairs i<j once each, set `Phi_(ij)=(E_i-c_i)(E_j-c_j)`,
and let

```text
B(m)_((i,j),k)=m_j 1_(k=i)+m_i 1_(k=j).
```

The conditional degree-one part is `m_i eta_j+m_j eta_i`, and the
degree-two part is eta_i eta_j. Orthogonality gives

```text
Cov_noise(Phi | P)
 =B(m) diag(v) B(m)*+diag_((i,j))(v_i v_j),
Cov_nu(Phi)
 =Cov_input,tags((m_i m_j)_(i<j))
   +E[B(m) diag(v) B(m)*]+diag_((i,j)) E[v_i v_j].       (6)
```

This retains every conditional tag fluctuation. The first term is
the prediction-pair covariance, not the covariance of separately
tag-averaged factors.

Here is an explicit sufficient upper budget for (6). Write
`e_i=E_i(P)`, `e_bar_i=E_input,tags e_i`, and `y_i=e_i-e_bar_i`.
Take c_i equal to the actual output mean. Then `m_i=A^4 y_i`.
The scalar conditional variance, using the earlier noise
decomposition, satisfies

```text
v_i <= 4u+r+c+4b |Im H_i(P)|^2
    <= 58/alpha^2+8 e_i/alpha.                         (7)
```

Assume the following estimates under the full prediction law,
at fine coupling beta>0:

```text
sup_i E e_i <= M/beta,
Cov(e) <= K_1/beta^2 I,
Cov((y_i y_j)_(i<j)) <= K_2/beta^4 I,
E[e_i (sum_j z_j y_j)^2] <= K_31/beta^3 sum_j z_j^2
                     for every i and real vector z.  (8)
```

The last bound is a weighted third moment; it is an additional
requirement, not implied here by the preceding covariance ceiling.
For a pair source a, put a_ij=a_ji and a_ii=0. Its degree-one
conditional variance in (6) is
`sum_i v_i (sum_j a_ij m_j)^2`. Applying (7)--(8) and
`sum_(i,j) a_ij^2=2 sum_(i<j) a_ij^2` gives the bound

```text
E[B(m) diag(v) B(m)*]
 <= A^8 [116 K_1/kappa^2+16 K_31/kappa] beta^(-4) I.   (9)
```

Also `E e_i e_j<=(M^2+K_1)/beta^2`, so (7) gives

```text
E[v_i v_j] <= D_2/beta^4,
D_2=58^2/kappa^4+928 M/kappa^3
                       +64(M^2+K_1)/kappa^2.          (10)
```

Combining (6), (9), and (10), with theta=beta_c/beta, yields
the dimensionless output pair-covariance budget

```text
K_(2,out) <= theta^4 [A^16 K_2
                +A^8(116 K_1/kappa^2+16 K_31/kappa)
                +D_2].                               (11)
```

Thus the exact nonlinear noise can be included in a degree-two
moment iteration. The prediction bounds in (8), their propagation,
and any strict improvement needed to stabilize the iteration are
not supplied by (11).

### A realizable nonlinear-noise mixture separates first and second degree control

There is a concrete reason that K_2 cannot be dropped. The following
family uses genuine SU2 prediction configurations and the original
nonlinear group-noise kernel. Its observables are actual plaquette
energies. The prediction law is deliberately constructed; it is
not asserted to be the image of the original predictor, a Selected
law, or a translation-invariant law.

Fix beta>=16, kappa=1, and let Z be uniform on the binary vector
space F_2^k. Index n=2^k-1 signals by its nonzero vectors and set
`xi_v=(-1)^(v dot Z)`. Then

```text
E xi_v=0,       E xi_u xi_v=1_(u=v),
xi_u xi_v=xi_(u+v).                                   (12)
```

Choose n direction-0 links at sites separated by at least three
lattice units. Set all other predicted links to identity, and on
link v choose the unit quaternion

```text
P_v=(x_v,sqrt(1-x_v^2),0,0),
x_v=1-(1+xi_v)/beta.                                  (13)
```

No elementary face contains two changed links. Each changed link
affects exactly six faces, all with predicted energy
`e_v=(1+xi_v)/beta`. Select its (0,1) face; these selected faces
have pairwise disjoint stored edges. Enlarging the torus provides
arbitrarily many such isolated links.

Let D be the incidence matrix from changed links to affected
faces. Its columns have disjoint supports and squared norm six.
Consequently the **full lattice**, not only the selected faces,
has predicted energy covariance at most `6 beta^(-2) I` and
maximum mean predicted energy 1/beta. The actual-noise upper
bound from the energy-propagation section gives

```text
Cov_output(E_all_faces) <= 187 beta^(-2) I.             (14)
```

Here 187=6+133+48, using A^8<=1. This ceiling is independent
of k and volume. The construction can also be averaged over
independent Haar gauge transformations at the sites: central
noise is gauge covariant, and every energy observable is gauge
invariant, so its energy law and all the following formulas are
unchanged. No translation symmetry or Selected-history property
is inferred from this gauge averaging.

For a selected face, center its output energy at its unconditional
mean and write Y_v for the result. Put epsilon=1/beta and define

```text
a=A^4 epsilon,
h_0=t+(d_noise-A^8)[(1-epsilon)^2+epsilon^2]+a^2,
h_1=-2(d_noise-A^8)(1-epsilon)epsilon,
d_noise=(1-4b)^4,        t=(1-d_noise)/4.
```

The exact scalar-noise formulas give

```text
E_noise[Y_v|Z]=a xi_v,
E_noise[Y_v^2|Z]=h_0+h_1 xi_v,
Cov((Y_v)_v)=h_0 I.                                  (15)
```

Fix a nonzero w. The unordered pairs {u,v} of distinct nonzero
labels with u+v=w form a matching of size p=(n-1)/2: every label
except w occurs in exactly one pair. Define the normalized
degree-two source

```text
F_w=p^(-1/2) sum_({u,v}: u+v=w) Y_u Y_v.
```

Conditional independence of all selected face noises and (12)--(15)
give the exact identities

```text
E_noise[F_w|Z]=a^2 sqrt(p) xi_w,
Var(E_noise[F_w|Z])=a^4 p,
E Var_noise(F_w|Z)=h_0^2-a^4>0,
Var(F_w)=a^4 p+h_0^2-a^4.                             (16)
```

In particular,

```text
Var(E_noise[F_w|Z])/Var(F_w)
 =a^4 p/[a^4 p+h_0^2-a^4] -> 1 as k->infinity.         (17)
```

The conditional variance loss is consistent with (2):
`h_0^2-a^4>=r^2`. Its size does not grow with p, while the
between-prediction variance does. Since the source coefficient
vector has squared norm one, any K_2 ceiling in (4) would require

```text
K_2 >= beta^4 Var(F_w) >= A^16 p,                      (18)
```

which diverges. Thus even the full first-degree ceiling (14),
gauge-invariant observables, and actual nonlinear compact noise
do not imply a uniform degree-two covariance ceiling or contraction
over arbitrary prediction mixtures. This is a limitation of the
proposed inference, not a counterexample to the original Selected
Yang--Mills construction.

### The missing degree-two estimate is a connected fourth-moment bound

For any centered real energy vector Y with covariance C, the exact
pair-covariance identity is

```text
Cov(Y_i Y_j,Y_k Y_l)
 =C_ik C_jl+C_il C_jk+cum_4(Y_i,Y_j,Y_k,Y_l).           (19)
```

On unordered off-diagonal pairs, the first two terms have operator
norm at most `||C||^2`: writing a pair source as `Y^T B Y` with
`B_ij=B_ji=a_(ij)/2` gives
`2 tr(B C B C)<=||C||^2 sum_(i<j) a_(ij)^2`.
Therefore a sufficient additional estimate is

```text
(cum_4(Y_i,Y_j,Y_k,Y_l))_((i,j),(k,l))
     <= K_4 beta^(-4) I,                              (20)
```

which would imply `K_2<=K_1^2+K_4`. A uniform absolute row-sum
bound on the matrix in (20) would suffice, but is not established.
Centering alone does not bound it, as the mixture above shows.

For four distinct edge-disjoint output faces, the original noise
also gives an exact transfer identity:

```text
cum_4(E_i,E_j,E_k,E_l)_output
 =A^16 cum_4(e_i,e_j,e_k,e_l)_input,tags.               (21)
```

Conditional independence factors each distinct-coordinate product
moment; the conditional means are `1-A^4+A^4 e_i`. Cumulants
of order at least two ignore the constant shift, which proves
(21). Repeated coordinates introduce conditional-noise terms and
are not covered by (21). The full matrix estimate (20) must also
control those entries. In the explicit mixture, four distinct
labels with xor zero have output cumulant `A^16/beta^4`, despite
their vanishing pairwise covariances.

This locates an additional actual-law requirement for the product
route. Noise formulas alone do not supply it; the original
prediction distribution must exclude or control such higher-order
correlations. Obtaining this estimate, propagating the relevant
observable class, and relating it to the physical heat criterion
remain necessary before a mass-gap argument can follow.

The [energy-product diagnostic](../../scripts/probe_yang_mills_energy_products.py)
and [record](../../data/yang_mills_energy_products_diagnostic.json)
check 44 cases: 12 quaternion-to-scalar moment comparisons, 12
product covariance floors, four explicit pair budgets, four
finite character-pair covariance matrices, three realized lattice
prediction geometries and gauge transformations, six growing-pair
formulas, and three distinct fourth-cumulant identities. Scalar
two-node cubature matches the first two energy moments on [0,2];
this suffices because each face energy has exponent at most two
in the tested multilinear-product variances. It is not a claim
about the full energy distribution or higher powers of one energy.
The large character-family examples use exact formulas, not
large-lattice simulations. No actual Selected distribution is
sampled or identified with the counterexample.

All new universal statements here are written analytic arguments.
No new Lean verification, full-law moment ceiling, observable
closure, or mass-gap proof is claimed.

### The weighted third moment follows from pair covariance and a marginal moment

The previous pair budget can be simplified. This step is a general
probability inequality for nonnegative energy variables; it does not
assume Gaussian inputs, independence, a gauge chart, or a particular
density. Let e_i>=0, let y_i=e_i-E e_i, and suppose

```text
sup_i E e_i <= M/beta,
sup_i E e_i^3 <= M_3/beta^3,
Cov(e) <= K_1/beta^2 I,
Cov((y_i y_j)_(i<j)) <= K_2/beta^4 I.                 (1)
```

Then the weighted third-moment hypothesis used in the pair-noise
budget follows with

```text
E[e_i (sum_j z_j y_j)^2]
 <= [M_3+M K_1+sqrt(2 K_1 K_2)] beta^(-3) ||z||_2^2.  (2)
```

Here is a proof retaining the volume dependence. For a nonnegative
random variable X of mean mu, the pointwise inequality

```text
|x-mu|^3 <= x^3+mu^3-mu^2 x,       x,mu>=0            (3)
```

implies `E|X-E X|^3<=E X^3`. For x<=mu, the difference between
the right and left sides of (3) is
`x[2(x-3mu/4)^2+7mu^2/8]`; for x>=mu it is
`mu[3(x-2mu/3)^2+2mu^2/3]`. Holder's inequality therefore gives
`E[e_i y_j^2]<=M_3/beta^3` uniformly in i,j. This bounds the
diagonal part of the left side of (2) by
`M_3 beta^(-3) sum_j z_j^2`.

Let `Q_off=2 sum_(j<k) z_j z_k y_j y_k`. Its mean contribution
satisfies

```text
(E e_i)(E Q_off)
 =(E e_i)[z^T Cov(e) z-sum_j z_j^2 Var(e_j)]
 <= M K_1 beta^(-3) ||z||_2^2.
```

For its centered contribution, the pair coefficient vector
`a_(jk)=2z_jz_k` has squared norm at most `2||z||_2^4`.
Cauchy--Schwarz and (1) give

```text
|Cov(e_i,Q_off)|
 <= sqrt(Var(e_i) Var(Q_off))
 <= sqrt(2 K_1 K_2) beta^(-3) ||z||_2^2.
```

Adding these estimates proves (2). A marginal third moment is
still needed; a covariance bound alone supplies no such uniform
beta^(-3) scale. Conversely, the weighted third condition is no
longer a separate obstruction once all of (1) is proved.

The previous character-mixture control makes this distinction
explicit. For its normalized prediction energies `e_v=1+xi_v`,
the mean is one, the marginal third moment is four, and the
covariance is I. For each fixed i,

```text
E[e_i xi_j xi_k]=1_(j=k)+1_(i+j+k=0),                  (4)
```

with nonzero binary-vector labels. This is I plus the matching
matrix j<->i+j, with the unmatched coordinate i left alone.
Its operator norm is exactly two, independently of the number
of labels. Thus this control has bounded marginal and weighted
third moments while its pair-covariance norm `(n-1)/2` diverges.
The fourth-moment issue is real even after the third moments
have been controlled. This remains a control over arbitrary
prediction mixtures, not an identified Selected history.

### Actual compact noise has a cubic energy bound with the correct scaling

The marginal third moment can be propagated through the actual
group noise with an explicit constant. For a unit quaternion Q,
write `e(Q)=1-Re Q`. Let eta_1,...,eta_n be independent original
SU2 noises at concentration alpha>0, and let W_n be their ordered
product. Then

```text
E e(W_n)   <= 3n/(2alpha),
E e(W_n)^2 <= 15n^2/(4alpha^2),
E e(W_n)^3 <= 105n^3/(8alpha^3).                       (5)
```

In particular, the four-link noise in an actual plaquette obeys

```text
E e(W_4)^3 <= 840/alpha^3.                            (6)
```

This is a bound for the nonlinear SU2 product. It is not obtained
by replacing group multiplication with addition of imaginary
coordinates.

**One-link bounds and an exact recurrence.** Write eta=(s,v),
`A=E s`, `b=E v_1^2=A/alpha`, and `c=E(s v_1^2)`. Put
`m_j=E(1-s)^j`. The density of t=1-s is proportional to
`exp(-alpha t)t^(1/2)(2-t)^(1/2)` on [0,2]. Relative to the
Gamma density of shape 3/2 and rate alpha, the extra factor
`sqrt(2-t) 1_(t<=2)` is decreasing. Its covariance with an
increasing function is nonpositive, so the normalized tilt
decreases each positive moment. Evaluating the Gamma moments
with the [Gamma integral](https://dlmf.nist.gov/5.9.E1) gives

```text
m_1<=3/(2alpha),
m_2<=15/(4alpha^2),
m_3<=105/(8alpha^3).                                  (7)
```

Also `0<=c<=b<=1/alpha`. The first inequality follows by pairing
s and -s in the spherical integral for `E(s v_1^2)`; the
remaining inequalities use s<=1 and A<=1.

For a fixed quaternion Q with energy e, rotational symmetry of v
and quaternion multiplication give the exact conditional moments

```text
E e(eta Q)   =m_1+A e,
E e(eta Q)^2 =m_2+(5b-m_2)e+(1-4b)e^2,
E e(eta Q)^3 =m_3+(7m_2-5m_3)e
                   +(3m_1-12b+18c)e^2+(A-6c)e^3.       (8)
```

For example, if x=Re Q, then
`E(Re(eta Q))^3=(A-6c)x^3+3cx`; expanding `(1-Re(eta Q))^3`
gives the third identity. Since e>=0, (7)--(8) imply

```text
E e(eta Q)^2 <= e^2+(5/alpha)e+15/(4alpha^2),
E e(eta Q)^3 <= e^3+(21/(2alpha))e^2
                      +(105/(4alpha^2))e+105/(8alpha^3).
```

The coefficient bounds use `7m_2-5m_3<=7m_2`,
`3m_1-12b+18c<=3m_1+6b`, and `A-6c<=1`. Iterating
from W_0=1 proves (5): the second-moment increment is at most
`(15/(4alpha^2))(2n+1)`, and the third-moment increment is at
most `105(3n^2+3n+1)/(8alpha^3)`.

For each fixed n, the leading constant is attained as
alpha tends to infinity. After changing variables y=alpha t,
the one-link radial weight tends to the Gamma(3/2,1) density;
dominated convergence applies to all three moments because the
extra factor is bounded by sqrt(2). Substitution in (8) and
induction give
`alpha^3 E e(W_n)^3 -> 105n^3/8`. This asymptotic sharpness
concerns the noise moment, not a mass-gap estimate.

**Transfer to arbitrary predictions and all tags.** Conditional
on the original input and tags, the output plaquette holonomy
has the law W_4 H_pred: centrality and inversion symmetry allow
the four deterministic links to be moved through the noises.
The quaternion chord triangle inequality gives

```text
sqrt(e(W_4 H_pred))<=sqrt(e(W_4))+sqrt(e(H_pred)).
```

Minkowski in L6, followed by (6), therefore gives under the full
input/tag/noise distribution

```text
(E e_output^3)^(1/6)
 <=(E e_pred^3)^(1/6)+840^(1/6)/sqrt(alpha).            (9)
```

No small-field or independence assumption on the prediction
distribution is needed. With alpha=kappa beta_f and
theta=beta_c/beta_f, the normalized marginal budgets satisfy

```text
M_(3,out)^(1/6)
 <=sqrt(theta)[M_(3,pred)^(1/6)+840^(1/6)/sqrt(kappa)]. (10)
```

Equation (10) does not supply M_(3,pred). Without an additional
prediction estimate its additive term also need not remain
bounded under arbitrarily many blocking steps.

### The reduced pair budget has a finite conditional invariant bound

Substitute (2) into the exact pair-noise budget. If the prediction
mean, first-degree covariance, and marginal third moment have
uniform budgets M,K_1,M_3, and if an independent argument supplied

```text
K_(2,pred)<=eta K_(2,fine)+epsilon,
0<=eta<1,       epsilon>=0,       theta<=1,             (11)
```

then dropping A^8,A^16<=1 gives a sufficient recursion

```text
K_(2,out)<=eta K_(2,fine)+B sqrt(K_(2,fine))+C,
B=(16/kappa)sqrt(2 K_1 eta),
C=epsilon+116K_1/kappa^2
   +(16/kappa)[M_3+M K_1+sqrt(2K_1 epsilon)]+D_2,       (12)
```

where D_2 is the preceding explicit diagonal noise budget.
Thus any starting budget below

```text
Kbar=[(B+sqrt(B^2+4(1-eta)C))/(2(1-eta))]^2             (13)
```

remains below Kbar under this sufficient recurrence. A larger
Kbar may be chosen to include a larger initial budget. The
square-root term from the weighted third moment does not prevent
closure when eta<1. The strict prediction contraction (11), the
uniform marginal input budgets, and the physical heat bridge
are not proved by this algebraic reduction.

### The inspected upstream moment interfaces do not yet provide this input

The source review for this step distinguishes probability moments
from several similarly named constructions. In
`MultiNext/SIGNED_SOURCE_CONTINUATION/PMOM.lean`, `Mom.wiped`
is a real-jet cancellation theorem for polynomially positioned
link variations. It is not the expectation estimate (1).
`Orchestral.lean::Amplitude` supplies integrable domination for
differentiation at a finite regulator; its inspected interface
does not supply a uniform normalized moment denominator.
`Factory.lean::carries` is an unnormalized signed-source push,
with additional local accuracy interfaces `Chorus` and `Mute`.

In `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Many.lean`,
`Poll.rectangle` is a bound under the specifically defined
multivariate Gaussian `sweep A`, assuming its covariance ceiling.
`Weaving.lean::Cash.statements` bounds component integrals under
the Coat reference measure, and `Fairground.lean::rides` and
`red_carpet` factor component reference integrals under their
disjointness and Cash/Coat hypotheses. These inspected conclusions
do not themselves assert the centered energy-pair covariance
bound under the full retained probability.

Likewise, `RG/History.lean::Rep.eval` includes the canonical
action, additive activities, and gas. The `Lawful` interface
controls path and activity budgets. The clipped term in
`RG/PathActions.lean` is quadratic below threshold and a different
linear expression above it; its stated clip parameters even
permit a downward jump in this individual term. It cannot simply
be read as a global smooth convex potential. This observation is
about the individual representation term, not a claim that the
full represented probability density is discontinuous: other
factors remain part of that density.

The [third-moment diagnostic](../../scripts/probe_yang_mills_third_moment.py)
and [record](../../data/yang_mills_third_moment_diagnostic.json)
pin the eight reviewed source files and record this limited scope.
This is not a claim that no other upstream theorem could help,
or that an upstream construction obligation lacks a producer.
It identifies why the specific interfaces inspected here cannot
be substituted directly for the needed full-law moment estimate.

The diagnostic checks 110 cases: 28 independent radial/angular
moment recurrences, 35 compact-noise convolutions against the
character formula, nine nonflat prediction mixtures, 20 exact
rational centering identities, nine weighted-third inequalities
for finite laws, five character-family controls, and four
conditional invariant budgets. The convolution comparisons use
80-digit arithmetic. No Selected law is sampled, and none of
the finite tests replaces the all-parameter analytic arguments.
No new Lean verification or mass-gap proof is claimed.

### A weighted Poincare inequality controls energy pairs with the squared smoothing scale

The preceding pair budget need not take a connected fourth-moment
estimate as an independent assumption. A weighted Poincare inequality
on the **whole law** supplies it for quadratic energies of centered
linear coordinates. The following implication is analytic and
conditional; it is not a new Lean theorem or an established inequality
for a Selected Yang--Mills history.

Let `X=(X_i)` be a finite real vector with `p` coordinates per face,
`E X=0`, and `E ||X||^8 < infinity`. Fix `beta>0`, `P>0`, and a
positive semidefinite, deterministic matrix `C0` with

```text
C0 <= K I,                 (C0)_ii <= h I_p.
```

Assume the following inequality for every real polynomial `f` of
degree at most four:

```text
Var(f(X)) <= (P/beta) E[ grad f(X)^T C0 grad f(X) ].       (PI)
```

Set `e_i=|X_i|^2/2`, `y_i=e_i-E e_i`, and let pair coordinates
be indexed by unordered distinct pairs `i<j`. Then

```text
beta max_i E e_i                     <= p P h/2,
beta^2 ||Cov(e)||                    <= p P^2 K h,
beta^3 max_i E e_i^3                 <= p(p+6)^2 P^3 h^3/8,
beta^4 ||Cov((y_i y_j)_(i<j))||      <= (18p^2+4p) P^4 K^2 h^2.    (1)
```

All norms on covariance matrices are Euclidean operator norms. For
three colors, the last two constants are `243/8` and `174`.
No Gaussian factorization, reflection symmetry of the law, or
independent bound on its fourth cumulant is used. The assumed eighth
moment ensures that every variance and derivative expectation below
exists; no integrability is inferred without a truncation argument.

Here is a proof, including the terms that survive for asymmetric
non-Gaussian laws. Put `s=P/beta`. Linear tests give
`Cov(X)<=s C0`, and hence the first bound. For a scalar energy source,
`grad_X(sum z_i e_i)=(z_i X_i)_i`. Applying (PI) and `C0<=K I`
gives

```text
Var(sum z_i e_i) <= s K sum z_i^2 E|X_i|^2
                  <= p s^2 K h ||z||^2.                 (2)
```

For the marginal third moment, fix a block, write `mu=E e_i`,
and put `t=s h`. The same local calculation gives
`Var(e_i)<=2t mu` and `E e_i^2<=mu^2+2t mu`. Apply (PI) to
each of the `p` cubic polynomials `X_(i,a) e_i`. Their squared
Euclidean gradients within that block sum to `(p+8)e_i^2`.
Also, covariance Cauchy--Schwarz and `Cov(X_i)<=t I` give
`||E[X_i e_i]||^2<=t Var(e_i)<=2t^2 mu`. Thus

```text
2 E e_i^3 <= (p+8)t E e_i^2 + 2t^2 mu
           <= (p+8)t(mu^2+2t mu)+2t^2 mu.
```

Substitute `mu<=p t/2` to obtain the third bound in (1). Only
polynomial instances of (PI) have been used.

For the pair estimate, (PI) on linear functions and `E X=0`
imply that `X` is almost surely in the range of `C0`, including
when this matrix is singular. On that range write `X=L u`,
`L L^T=C0`, using its positive square root and inverse on the
range. The induced law of `u` is centered and obeys ordinary
Poincare with constant `s` for polynomials through degree four.
Let `L_i` be its block rows and `A_i=L_i^T L_i`. Then

```text
||L||^2 <= K,       ||A_i|| <= h,       tr(A_i)<=p h,
sum_i A_i <= K I.
```

For `F=sum_(i<j) a_ij y_i y_j`, extend `a` symmetrically with
zero diagonal; its ordered squared norm is `2||a||^2`, where
the latter norm is over unordered pairs. Iterating (PI) on every
coordinate of the successive derivative tensors gives

```text
Var(F) <= s ||E D F||_HS^2 + s^2 ||E D^2 F||_HS^2
        + s^3 ||E D^3 F||_HS^2 + s^4 ||D^4 F||_HS^2.    (3)
```

Derivatives here are with respect to `u`. This follows by repeatedly
writing `E||D^r F||^2=||E D^r F||^2+sum Var((D^r F)_I)`;
the fourth derivative is constant. Since `F` is a quartic polynomial
plus quadratic and constant terms, `E D^3 F=0` follows from
centering. `E D F` need not vanish.

For that first derivative set
`b_i=E[X_i sum_j a_ij y_j]`; then `E D F=L^T b`.
Covariance Cauchy--Schwarz, `Cov(X_i)<=s h I`, and (2) give

```text
||b_i||^2 <= s h Var(sum_j a_ij y_j)
           <= p s^3 K h^2 sum_j a_ij^2,
||E D F||^2 <= 2p s^3 K^2 h^2 ||a||^2.                  (4)
```

For the mean Hessian, its diagonal blocks in the `X` coordinates
vanish because `E y_i=0`; its off-diagonal blocks are
`B_ij=a_ij E[X_i X_j^T]`. Positivity of the coordinate covariance
and its diagonal block bound imply
`||E[X_i X_j^T]||_HS^2<=p s^2 h^2`. Consequently

```text
||E D^2 F||_HS^2 = ||L^T B L||_HS^2
                 <= 2p s^2 K^2 h^2 ||a||^2.            (5)
```

Finally let `U_ij=tr(A_i A_j)`. This is a nonnegative-entry Gram
matrix with row sums at most `K tr(A_i)<=p K h`, so
`||U||<=p K h`. The quartic part of `F` is
`sum_(i<j) a_ij (u^T A_i u)(u^T A_j u)/4`. If
`b_ij=a_ij/2` off the diagonal, its fourth derivative is
`6 Sym(sum_ij b_ij A_i tensor A_j)`, where `Sym` is the
orthogonal projection onto fully symmetric fourth-order tensors.
Therefore

```text
||D^4 F||_HS^2 <= 36 ||U||^2 ||b||_HS^2
                <= 18p^2 K^2 h^2 ||a||^2.               (6)
```

Combining (3)--(6) proves the last bound in (1). This avoids the
weaker self-consistent estimate obtained by inserting the general
weighted-third bound into a single Poincare application.

The power `h^2` cannot be improved in general. For a comparison
Gaussian with `X_i=Z/sqrt(n)` and `Z` a standard `p`-component
Gaussian, `K=1`, `h=1/n`, and `P=beta=1`. All centered energies
equal `(chi_p^2-p)/(2n)`. Direct moments give

```text
||Cov((y_i y_j)_(i<j))|| = p(p+6)(n-1)/(4n^3),
```

whose ratio to `h^2` tends to `p(p+6)/4>0`. The constant in
(1) is not asserted sharp. Centering is also necessary: independent
`X_1,X_2 ~ N(R,1)` retain Poincare constant one, but the variance
of their centered energy product is `(R^2+1/2)^2`, which is
unbounded with `R`.

### What this supplies for the original linear predictor

For the original identity-branch linear curvature map `T`, the
previous alias-summed bound gives

```text
C0=T G T^* <= I,
(C0)_ii <= h_J I_3,
h_J=min(1,3645/[8(J-1)^2]).
```

Here `G` is the stated zero-mode-removed massless Green metric.
If the **whole centered input law** obeys weighted Poincare with
metric `G` and constant `P/beta` for degree-four polynomials,
its pushforward under `T` obeys (PI). Thus its quadratic predicted
energies have budgets

```text
M  <= (3/2)P h_J,
K1 <= 3P^2 h_J,
M3 <= (243/8)P^3 h_J^3,
K2 <= 174P^4 h_J^2.                                    (7)
```

The previous weighted-third reduction then supplies `K31` as well.
This upgrades the earlier quadratic-source Poincare comparison to
energy pairs: the normalized pair covariance decreases as `J^(-4)`
for a fixed uniform `P`, without assuming an independent connected
fourth-moment bound.

These are quadratic energies of the original **linear** predictor.
They are not yet the exact nonlinear plaquette energies used in the
noise budget. A comparison must handle the centered energy-pair
remainder, the actual law and normalization, frame branches, and
flat background sectors. In particular, centering cannot be imposed
by subtracting a physical mean while silently replacing the
observable. No weighted Poincare constant uniform in geometry and
along Selected histories has been produced here. The massless
Gaussian already satisfies the weighted condition with `P=1`, so
this inequality alone is not a physical Hamiltonian mass gap.

### Conditional Gaussian Poincare bounds do not control their mixture

There is an explicit smooth counterexample to promoting a good
reference-sector inequality to the whole law, even with centered
components and a uniform energy covariance. This is a comparison
law, not a Selected-history counterexample.

Let `Z` be uniform in `F_2^k`, index faces by its nonzero characters
`v`, and write `xi_v=(-1)^(v dot Z)`. Conditional on `Z`, take
independent vectors

```text
X_v ~ N(0,(1+epsilon xi_v) I_p),       0<epsilon<1.
```

Every conditional law is centered and satisfies Euclidean Poincare
with constant at most `1+epsilon`. The mixture has a smooth,
strictly positive density, is centered, and has coordinate covariance
`I`. Put `e_v=|X_v|^2/2`, `y_v=e_v-p/2`, and define

```text
c=p epsilon/2,
d=(p/2)(1+epsilon^2)+c^2.
```

Character orthogonality gives `Cov(y)=d I`, uniformly in the number
of faces. The marginal third energy moment is also uniform:
`E e_v^3=p(p+2)(p+4)(1+3epsilon^2)/8`. In fact each fixed
marginal moment is bounded independently of that number.

Fix a nonzero character `w`. The unordered pairs `u+v=w` form a
matching of size `m=(2^k-2)/2`. For the normalized source
`F=m^(-1/2) sum_(u+v=w,u<v) y_u y_v`, conditional independence
and `xi_u xi_v=xi_w` give the exact identities

```text
E[F | Z] = c^2 sqrt(m) xi_w,
Var(F) = c^4 m+d^2-c^4,
E||grad_X F||^2 = 2p d.                                 (8)
```

For completeness, `E[y_v^2|Z]=d+p epsilon xi_v`. Conditional
variances of different matching terms add, yielding `d^2-c^4`
after averaging. Each gradient component is
`X_v y_(partner(v))/sqrt(m)`; pairwise character orthogonality
then gives the last identity in (8).

Any whole-law Euclidean Poincare constant must consequently be at
least `(c^4 m+d^2-c^4)/(2p d)`, which grows with volume.
Uniform componentwise Poincare, centering, local moments and
first-degree energy covariance are insufficient. The missing term
is visible in the exact variance decomposition

```text
Var(F) = E[Var(F | sector)] + Var(E[F | sector]).
```

This identifies what a reference-Gaussian argument must additionally
control: the second term, with the actual sector weights and
normalizations. Suppressing it would assume away the obstruction.

### The whole-law functional inequality remains an explicit research target

The inspected upstream
`CONNECTED_ACTIVITY_JETS_E6/Currents.lean::replies` uses the words
local Poincare for a deterministic bound on a tangent response in a
hot shell. Its displayed hypotheses and conclusion are not (PI).
`Many.lean::Poll.rectangle` concerns its specified Gaussian sweep,
while `RG/History.lean::Rep.eval` includes the full retained density.
These three inspected interfaces do not by themselves supply the
whole-law polynomial inequality above; this is a scoped review,
not a claim that every upstream file lacks relevant estimates.

A possible way to seek that inequality is the multiscale criterion
in [Bauerschmidt--Bodineau--Dagallier, Theorem 3.6](https://arxiv.org/html/2307.07619v2).
It requires a lower bound on the Hessian of the renormalized
potential relative to a covariance decomposition, together with
the stated continuity and integrability conditions. It gives a
log-Sobolev inequality and hence Poincare. Applying it here would
require constructing that flow for the actual measure and bounding
its full potential; a bound for one Gaussian component is not
enough. This application has not been established.
The [Shen--Zhu--Zhu lattice result](https://arxiv.org/abs/2204.12737)
proves functional inequalities under a small-inverse-coupling
condition. It does not supply the needed bound along this
weak-coupling trajectory.

The [diagnostic](../../scripts/probe_yang_mills_poincare_pairs.py)
and [record](../../data/yang_mills_poincare_pairs_diagnostic.json)
check 105 cases: 20 exact polynomial-moment comparisons, 60
successive-derivative checks, 12 exact rational mixture controls,
three centering controls and ten rank-one scaling controls.
The non-Gaussian tests use products of centered exponential
variables, whose Poincare constant at rate one is at most four:
for `g(x)=f(x)-f(0)`, integration by parts gives
`int g^2 exp(-x)=2 int g g' exp(-x)`, and Cauchy--Schwarz
bounds this by `4 int (g')^2 exp(-x)`. Tensorization and scaling
give the constants used in the tests. Some of these tests have
`E D F != 0`, checking the term that symmetry would hide.
Moments through degree eight are evaluated directly; no sampling
is used. These finite checks validate the calculation, not the
unproved whole-law hypothesis or a common physical heat gap.

### The raw-link Poincare bound is false even after removing only the zero mode

Trying to prove the whole-law hypothesis directly reveals a sharper
obstruction than an unavailable reference-sector estimate. For the
ordinary principal logarithms of **ungauge-fixed** links, it is false
with a constant uniform along the weak-coupling calendar. This applies
to the actual gauge-invariant law, not just to a constructed mixture.
It does not refute an appropriately formulated inequality on a gauge
quotient, the conditional theorem above, or a physical mass gap.

Use the unit-quaternion convention
`U=cos(theta)+sin(theta) n`, with `0<=theta<pi` and `n` a unit
three-vector. Its principal logarithm is `A=theta n`; the value
at `U=-1` can be assigned arbitrarily, since Haar gives that point
zero mass. Consider a four-dimensional periodic lattice of side
`N>=2` and a normalized law invariant under all local gauge
transformations.

**Exact marginals.** Each link has Haar distribution, regardless of
the inverse coupling. To see this, gauge-transform its starting
vertex by an arbitrary group element and leave its endpoint fixed.
Invariance of the joint law makes the link marginal invariant under
every left translation, so it is normalized Haar. Two links with
disjoint endpoint sets have independent Haar marginals: gauge
transformations at their two starting vertices give independent left
translations of their joint marginal, whose unique invariant
probability law is product Haar. No independence of general links
or plaquettes is claimed.

For a Haar link, `n` is uniform on the two-sphere, independent of
`theta`, whose density is `(2/pi) sin(theta)^2` on `[0,pi]`.
Thus each real coordinate has mean zero and exact variance

```text
v_H = E A_a^2
    = (1/3)(2/pi) int_0^pi theta^2 sin(theta)^2 dtheta
    = pi^2/9-1/6 > 0.                                  (9)
```

Choose two parallel links `e=(0,0)` and `f=(e_1,0)`, using
distinct lattice directions `0` and `1`. Their endpoint sets are
disjoint, including at side two. The linear test

```text
F(A)=A_e^a-A_f^a
```

therefore has `Var(F)=2v_H`, independently of beta. Its coefficient
vector `v` has zero spatial mean in every direction and color.
Consequently this same test survives the orthogonal projection
that removes constant link modes: `F(Pi A)=F(A)`.

Let `G` be the scalar zero-mode-removed inverse lattice Laplacian
on each link direction and color, as in the linear comparison.
With `lambda(k)=sum_(j=0)^3 |exp(i k_j)-1|^2`, its quadratic
form on this vector is exactly

```text
v^T G v
 = N^(-4) sum_(k!=0) |exp(i k_1)-1|^2/lambda(k)
 = (1-N^(-4))/4.                                       (10)
```

The last equality follows because the four coordinate numerators
sum to `lambda(k)` and the finite momentum grid is invariant under
coordinate permutations. This uses the full nonzero grid, without
an infinite-volume approximation.

Any inequality

```text
Var(F) <= (P/beta) E[grad F^T G grad F]
```

for these linear tests must then satisfy

```text
P >= 8 v_H beta/(1-N^(-4))
  > 7.4396483565 beta.                                  (11)
```

Thus even projecting away the zero mode does not produce the
required constant uniform in beta. Gauge fluctuations are still
present. This is an explicit linear witness, so restricting the
hypothesis to polynomials through degree four does not avoid it.

Before that projection there is an additional obstruction: `G`
has constant link fields in its kernel. At any fixed finite-volume
bare Wilson law, the principal-log coordinate distribution has
full support on the product of open radius-pi balls, because the
bare density is strictly positive and Haar has full support. A
nonzero linear function with coefficient in `ker(G)` then has
positive variance and zero right-hand side. No finite `P` can
make the unprojected inequality hold for all linear tests.
The same full-support statement holds after each actual blocking
step: the compact penalty weight is everywhere positive with a
uniform positive lower bound at that finite step, the nonnegative
tag likelihoods sum to one, and integration against a probability
input preserves strict positivity of the output density.

These facts apply to the inspected Selected trajectory, conditional
on Selected as elsewhere. The bare law is gauge invariant by
`Wilson/Law.lean::bare_gauge` and
`Wilson/Symmetry.lean::law_gauge`. `Calendar.BlockControl.gauge`
states joint gauge covariance of the actual kernel. Any coarse
gauge transformation extends to fine sites along the embedding;
changing variables in the fine Haar integral propagates gauge
invariance through `History.Selected.steps`. The positive noise,
`penaltyZ_pos`, `likelihood_pos`, and `chosen` in `RG/Block.lean`
give the full-support argument above. Merely assuming `Rep.Lawful`
would not establish these conclusions about the trajectory.

The valid next target is therefore a Poincare inequality for an
explicit **gauge-reduced law**, with its actual metric, remaining
flat holonomies and normalization, or a direct variance inequality
for the exact gauge-invariant energy observables. Restricting an
inequality to gauge-invariant functions does not automatically
justify the proof above for `F(T A)`: a linearized curvature of raw
principal logs is not an exact gauge-invariant observable. The
abstract implication (1) remains proved under its stated
hypothesis; its application to the nonlinear retained measure
still requires this additional construction and comparison.

The [diagnostic](../../scripts/probe_yang_mills_gauge_poincare.py)
and [record](../../data/yang_mills_gauge_poincare_diagnostic.json)
check four independent Haar quadratures, seven full finite Fourier
sums and 21 necessary-constant evaluations. The proof is (9)--(11)
and gauge invariance; the finite checks only verify its constants
and normalization. No new Lean verification or mass-gap proof is
claimed.

### A fixed Green weight becomes local after gauge averaging

There is a second issue with simply restricting a fixed Green-metric
inequality to gauge-invariant functions. Its expected Dirichlet form
then becomes local. The following calculation uses **left group
derivatives**, not Euclidean derivatives of principal logarithms;
it does not identify those two derivative conventions.

For a smooth real gauge-invariant function `F`, define `D_e F(U)`
by differentiating `U_e -> exp(t a) U_e` and pairing with the
unit-quaternion imaginary vector `a`. If `e=(x,mu)`, then

```text
D_e F(U^g) = Ad_(g_x) D_e F(U).                         (12)
```

Let `G_ef=g_N(x-y) delta_(mu,nu) I_3` be a deterministic scalar
Green matrix on link directions and colors. One may include a
positive harmonic eigenvalue `gamma`, so that
`G_gamma=G_0+gamma Pi_0`; this retains the constant modes. For
any gauge-invariant probability law and smooth gauge-invariant
`F,H`, independent Haar averaging over site gauges gives

```text
E sum_(e,f) <D_e F, G_ef D_f H>
 = g_N(0) E sum_e <D_e F,D_e H>.                        (13)
```

Indeed `int Ad(g) dg=0` on the three-dimensional SU(2) adjoint
space. The average of a cross term with different starting sites
therefore vanishes. Terms at the same site and direction are
unchanged because the adjoint action is orthogonal; different
directions have zero coefficient in this particular `G`. Equation
(13) is an identity, not an inequality or a decorrelation assumption.
It applies to the original gauge-invariant Wilson law and to the
gauge-invariant Selected pushes already discussed.

Consequently a fixed scalar Green weight on these exact invariant
observables has no nonlocal advantage over the local group-gradient
form, apart from the scalar diagonal `g_N(0)`. A field-dependent,
gauge-covariant metric is a different possibility and must be
constructed explicitly.

### Tree reduction gives an exact field-dependent Dirichlet metric

Choose a rooted spanning tree on the finite periodic lattice. Write
`T_x(U)` for the ordered product along its root-to-`x` path and
set

```text
Q_e=T_x U_e T_y^(-1),       e=(x,y).
```

All tree links of `Q` are identity. The off-tree links, together
with the internal `T_x` and `T_root=1`, give global group
coordinates with inverse `U_e=T_x^(-1) Q_e T_y`. Repeated left
and right Haar invariance gives exact factorization into product
Haar on the internal site variables and on the off-tree links.
Thus a gauge-invariant density `w(U)` induces the actual normalized
quotient density `w(Q)/Z` against off-tree product Haar, with no
small-field conditioning. Root conjugation remains. This is the
standard tree-gauge configuration space described, for example, by
[Fuerstenberg--Rudolph--Schmidt](https://arxiv.org/abs/1702.01047).
All winding links and their holonomies remain among these variables.

There is an explicit metric, not just a change of integration
variables. Work at `Q` and let `w_b=D_b f(Q)` on off-tree links,
where `f(Q)=F(Q)`. For a tree edge `t` directed from parent to
child, let `S_t` be the descendant subtree. Gauge invariance or
direct differentiation of the tree reduction gives

```text
D_t F(Q)
 = sum_(b off-tree) [1_(start(b) in S_t) I
                    -1_(end(b) in S_t) Ad_(Q_b)^T] w_b.  (14)
```

For example, changing `U_t` to `exp(tau a)` changes the tree
transport by `exp(tau a)` at every vertex in `S_t`. An off-tree
link then has left velocity
`1_start a-1_end Ad_(Q_b)a`, whose transpose gives (14).
This also handles links with both endpoints in the subtree;
their generally nonzero `I-Ad_(Q_b)^T` term must be retained.

Let `E_Q` be the rectangular gradient embedding whose off-tree
rows are the identity and whose tree rows are (14). Then the exact
local quotient metric is

```text
sum_e |D_e F(Q)|^2 = <Df, E_Q^T E_Q Df>,
E_Q^T E_Q = I+E_tree(Q)^T E_tree(Q) >= I.                (15)
```

Here `E_tree(Q)` consists of the tree rows in (14). Dropping
those rows would change the Dirichlet form.

To retain a nonlocal Green metric, define the block-orthogonal
map `R_U` by `(R_U a)_e=Ad_(T_start(e)) a_e` and put

```text
M_U=R_U^T G_gamma R_U,       gamma>0.
```

Under a site gauge, `T_x(U^g)=g_root T_x(U) g_x^(-1)`.
Because `G_gamma` is scalar in color, the associated quadratic
form is gauge invariant and positive. Its quotient form is exactly

```text
<DF(U),M_U DF(U)>
 = <Df(Q), E_Q^T G_gamma E_Q Df(Q)>.                    (16)
```

Thus the actual quotient-law Poincare question, restricted to
functions invariant under the remaining root conjugation, can be
posed with the explicit matrix `E_Q^T G_gamma E_Q`. The internal
gauge variables have been integrated exactly, and the harmonic
sector is retained. Since the nonzero lattice-Laplacian eigenvalues
are at most 16,

```text
E_Q^T G_gamma E_Q >= min(gamma,1/16) I.
```

This lower bound is only finite-dimensional ellipticity. It does
not prove a uniform Poincare inequality for `w(Q)/Z`. Nor can
this field-dependent metric be substituted into the earlier
constant-matrix, iterated-polynomial proof: its derivatives and
the actual nonlinear geometry would need their own bounds.
Its upper norm can grow with the lattice period and tree geometry.

### A restricted Poincare inequality controls exact compact energy pairs

A more direct sufficient target avoids coordinates of the gauge
potential altogether. Let `e_i=1-Re H_i` be the **exact** SU(2)
plaquette energies of a chosen set of faces. Let `r` be the largest
number of these faces incident on any link; `r=1` for edge-disjoint
faces, and `r<=6` for the complete standard four-dimensional set.
All these energies are smooth gauge-invariant functions and lie
in `[0,2]`.

The exact group-gradient identity and its joint bound are

```text
sum_e |D_e e_i|^2 = 4e_i(2-e_i),
sum_e |D_e [sum_i z_i e_i]|^2 <= 8r sum_i e_i z_i^2.     (17)
```

Every one of the four participating links contributes
`|Im H_i|^2=e_i(2-e_i)`. At a shared link, Cauchy--Schwarz
costs at most its face load `r`; summing the four occurrences
and using `2-e_i<=2` proves (17). More generally the same
pointwise calculation with `z_i=partial_i q(e)` applies to
any smooth function of the energy vector.

Suppose, under the actual probability law being studied, that

```text
beta max_i E e_i <= M,
Var(F) <= (P/beta) E sum_e |D_e F|^2                    (18)
```

for every `F=q(e)` with `q` a real polynomial of degree at most
two. In particular the class includes `e_i^2`, not only products
on distinct faces. This is a restricted hypothesis on exact
gauge-invariant observables; no inequality for raw link logarithms
or arbitrary gauge-variant functions is assumed. Put `L=8rP` and
`y=e-Ee`. Then

```text
K1 := beta^2 ||Cov(e)|| <= L M,
M3 := beta^3 max_i E e_i^3 <= 2M^3+2L M^2+4L^2 M,
K2 := beta^4 ||Cov((y_i y_j)_(i<j))||
    <= 8L M^3+12L^2 M^2+24L^3 M.                      (19)
```

All moments exist automatically here because the energies are
bounded and the lattice is finite. The estimates are uniform in
the number of faces **if** `M,P,r` are uniform. For disjoint faces
the last bound is

```text
K2 <= 64P M^3+768P^2 M^2+12288P^3 M.                   (20)
```

Here is the closure argument. Equation (17) applied to linear
sources gives `K1<=L M`. For one energy write `mu=E e` and
`m_j=E e^j`. Applying (18) to `e` and `e^2` gives

```text
Var(e)<=L mu/beta,         Var(e^2)<=4L m_3/beta.
```

Since `Cov(e,e^2)=m_3-mu m_2`, covariance Cauchy--Schwarz yields
`m_3<=mu m_2+(2L/beta)sqrt(mu m_3)`. Use
`m_2<=mu^2+L mu/beta`, multiply by `beta^3`, and absorb the
square-root term by Young's inequality. This proves the marginal
third-moment bound in (19), using only the restricted class (18).

For `F_a=sum_(i<j) a_ij y_i y_j`, extend the coefficients
symmetrically with zero diagonal and write
`b_i=sum_j a_ij y_j`. The previous weighted-third reduction and
(17)--(18) give the finite self-consistent inequality

```text
K2 <= 2L [M3+M K1+sqrt(2K1 K2)].                        (21)
```

The factor two is `sum_ij a_ij^2=2sum_(i<j) a_ij^2`.
The general weighted-third lemma is applicable with `K2` equal
to the actual finite operator norm; no upper bound on it has been
assumed. Applying Young's inequality to (21) gives

```text
K2 <= 4L(M3+M K1)+8L^2 K1.
```

Substituting the already established `M3,K1` bounds proves (19).
Thus this sufficient route uses exact nonlinear plaquette energies
throughout and requires no separate linear-predictor remainder
comparison. It does still require proving (18) and the mean bound
for the relevant retained laws. The earlier smooth-mixture examples
show why such an inequality is substantive, even for this smaller
observable class.

### What whole-density comparison actually proves at finite volume

A finite bound for the actual measures is available, but its cost
does not remain uniform. In the unit-quaternion convention product
Haar on the off-tree variables has Poincare constant `1/3`: the
first nonconstant round-three-sphere eigenvalue is 3, and the
constant tensorizes. If a positive quotient density has ratio
`sup w/inf w<=R`, direct comparison gives

```text
Var_(w/Z)(f) <= (R/3) E_(w/Z) |Df|^2.                  (22)
```

Indeed use the Haar mean as a candidate centering constant,
bound the weighted variance by `(sup w/Z)` times Haar variance,
apply Haar Poincare, and bound the Haar gradient integral by
`Z/inf w` times the weighted one. These factors leave the single
ratio `R`, not its square. Equations (15)--(16) transfer (22)
to the original invariant observables or the transported metric.

For the bare Wilson law on the side-`N` torus,
`0<=S<=12N^4`, so `R<=exp(12 beta N^4)`. For one actual
retained output at noise strength `alpha`, write `pi` for the
normalized joint input-and-tag prediction law. Its density has
the exact form

```text
w(V)=Z_alpha^(-b) int exp(alpha sum_e <V_e,Q_e>) dpi(Q),
b=4N^4.
```

The irrelevant constant in the penalty cancels in normalization.
Since each quaternion inner product lies in `[-1,1]`,
`sup w/inf w<=exp(2alpha b)=exp(8alpha N^4)`, independently
of the prediction law. Thus the original local-gradient inequality
is proved at that finite output with

```text
Var(F) <= exp(8alpha N^4)/3 * E sum_e |D_e F|^2.         (23)
```

For the transported metric (16), divide this constant by
`min(gamma,1/16)`. In the normalization of (18), (23) gives
`P=beta_out exp(8alpha N^4)/3`. This grows exponentially
with volume and cannot provide the uniform moment or contraction
bound being sought. Positivity of the actual kernel proves (23);
it does not remove that growth. A new estimate controlling the
interactions of the retained variables is still required.

The [diagnostic](../../scripts/probe_yang_mills_quotient_dirichlet.py)
and [record](../../data/yang_mills_quotient_dirichlet_diagnostic.json)
check 39 cases: 12 gauge/quotient metric cases, 12 exact compact
energy-gradient cases, and 15 restricted-energy budget comparisons.
Eight metric cases include exact pairwise-independent Pauli gauge
averages, with 1,024 gauge assignments each. Direct quaternion
calculations check gradient covariance, the tree-gradient rows,
the reconstructed Dirichlet form and its positive harmonic sector;
independent finite differences check the source gradient. The
energy-budget comparisons use independent central plaquette
variables and degree-two covariance/Dirichlet matrices. They are
not samples of the four-dimensional retained law, and their
numerically computed constants do not prove a universal Poincare
inequality. Neither a full Selected-law bound nor a common physical
heat gap has been established, and no new Lean theorem is claimed.

### The existing regular-activity budget gives a volume-uniform Hessian bound

One part of the proposed perturbative argument can be proved from the
original activity assumptions. Let `R(U)=activities.additive(U)`, and
write `t=p.threshold`, `q=p.power>=2`, `s=p.supportExponent>0`,
`B=p.B>=1`, and `delta` for the allowance in `activities.EBound`.
Use the original torus max-distance, the original internal-link support,
and the SU(2) product metric with Euclidean imaginary-quaternion colors.
For a link direction h put `||h||_2^2=sum_e ||h_e||^2`.

Work in an open chamber on which the flag set is constant. In particular,
every configuration where all plaquette chords are strictly below t has
such a neighborhood. It is sufficient that no plaquette chord equals t.
Then the regular term is twice continuously differentiable and

```text
|Hess R(U)[h,h]| <= (delta/t^2) C(q,s,B) ||h||_2^2,       (24)

C(q,s,B) <= 1+80 log(1+(2B+1)/s),       q>=2,
C(q,s,B) < 5,                          q>=3.
```

Both bounds hold simultaneously when q>=3. In particular there is no
factor proportional to the number of lattice sites. These are bounds
on the regular additive term under `RegularFamily` and `EBound`.
Application to a Selected representation uses `Conv.good` for the activity
caps and `Conv.vac` to identify the budget; it adds no Poincare or mixing
assumption.

**Rescale the permitted directions before summing activities.** Let
`b_i>=0` be the witnesses in the original `EBound`, with anchors o_i,
supports X_i, and `K_i=coverNumber(B,X_i)`. Let I_i contain the links
with both endpoints in X_i. The locality definition is exactly this
internal-link convention. It allows replacing h by its restriction to
I_i in every derivative of E_i along the curve `exp(u h)U`. Set

```text
m_i(h)=max_(e in I_i) ||h_e||/(1+dist(e.start,o_i))^q,
```

with maximum zero for an empty set. If m_i(h)>0, the direction
`t h|_(I_i)/m_i(h)` satisfies `p.dirBound o_i`. The bound on two
ordered left derivatives, and homogeneity along the one-parameter
subgroup, therefore give

```text
|Hess E_i(U)[h,h]|
 <= (b_i/t^2) m_i(h)^2
 <= (b_i/t^2) sum_(e in I_i)
       ||h_e||^2/(1+dist(e.start,o_i))^(2q).             (25)
```

If m_i(h)=0 the directional derivative is zero by locality. The curve
is a geodesic for the specified product metric, so the second repeated
left derivative is the diagonal Riemannian Hessian. No conversion to
principal-log coordinate derivatives is being made.

**Keep the connected support price in the anchor sum.** The cover
geometry proved above gives

```text
dist(o_i,x) <= (2B+1)K_i-1       whenever x is in X_i.
```

For a link e starting at x, every activity reading e therefore has
`K_i>=dist(o_i,x)/(2B+1)`. Write `a=s/(2B+1)>0`. For each anchor o,
the original weighted budget implies

```text
sum_(i:o_i=o, e in I_i) b_i
 <= exp(-a dist(o,x))
      sum_(i:o_i=o) exp(s K_i)b_i
 <= delta exp(-a dist(o,x)).                            (26)
```

Sum (25), use (26), and interchange nonnegative sums. Translation
invariance of the distance leaves the kernel

```text
C_(q,N)(a)=sum_(o in torus_N)
             exp(-a dist(o,0))/(1+dist(o,0))^(2q).       (27)
```

The same calculation applies to the subset of activities that are
healthy on the chamber; all other masked activities are identically
zero there. On any fixed finite torus, `sum_i b_i<=delta N^4`.
The original derivative caps, also at orders zero and one, give local
uniform convergence of the activity series and its first two derivatives
in group charts. This justifies differentiating the countable sum on
the chamber. The final estimate (27), unlike this intermediate convergence
argument, is uniform in N.

**Sum the four-dimensional shells.** The centered lift is injective
and preserves the max-distance. Thus a radius-r torus shell, r>=1,
has at most

```text
(2r+1)^4-(2r-1)^4 = 64r^3+16r
```

points, including when N is even and there are ties at half the period.
For q>=2, `64r^3+16r<=80r^3` yields

```text
C_(q,N)(a)
 <= 1+80 sum_(r>=1) exp(-ar)/r
  = 1-80 log(1-exp(-a))
 <= 1+80 log(1+1/a).                                   (28)
```

The last step uses `exp(a)>=1+a`. This is where the original support
price handles the borderline power q=2. Dropping that price at q=2
would leave a logarithmically divergent shell sum.

For q>=3 the price may be dropped. Summing the first four shells
exactly and using `64r^3+16r<=64(r+1)^3` on the rest gives

```text
C_(q,N)(a)
 <= 1+sum_(r=1,...,4) (64r^3+16r)/(1+r)^6
       +64 integral_5^infinity x^(-3) dx
  < 4.976062 < 5.                                      (29)
```

The strict comparison with 5 is a rational inequality; numerical
quadrature is unnecessary. Equations (25)--(29) prove (24).

**The actual calendar makes this regular Hessian small.** `Conv.good`,
`Conv.vac`, `Calendar.allowance`, and `Calendar.threshold` identify

```text
delta_m/t_m^2 = hatBeta_m^(-1/10)/monitor_m^2,
B_m = ceil((log hatBeta_m)^2),
s_m >= s_0 > 0.
```

Here the last inequality is `Fits.deepExp`. Thus the explicit bound

```text
epsilon_m = hatBeta_m^(-1/10)/monitor_m^2
             *[1+80 log(1+(2B_m+1)/s_0)] -> 0            (30)
```

holds uniformly in allowed volume and starting depth, on the stated
chambers. Indeed `hatBeta_m -> infinity`, `monitor_m>=1`, and the
bracket grows only as `O(1+log log hatBeta_m)`. This conclusion already
uses q>=2; growth of the stage power is unnecessary. At any stage with
q>=3 the simpler bound `5 hatBeta_m^(-1/10)/monitor_m^2` applies.

**What this leaves to prove.** Estimate (24) controls the perturbation
in the unweighted link norm. It does not supply a positive lower bound
for the complete action or a Poincare inequality for its normalized
measure. For example, at the flat reference quadratic action a
transverse Fourier mode of wavelength N has curvature proportional
to `4 beta sin(pi/N)^2`, which tends to zero. An absolute error bounded
by epsilon cannot give a positive uniform lower curvature through
`4 beta sin(pi/N)^2-epsilon`. This diagnoses that particular comparison;
it does not prove that the actual Yang--Mills measure is gapless.

The regular masks also require treatment across their boundaries.
`ForcedFamily` and `KBound` provide measurability and absolute activity
budgets, not the derivative estimates needed for a Hessian of the forced
gas. On the strictly all-healthy region the gas is exactly one, but
restricting the probability measure to that region has not been justified.
The smoothness of the full actual density is not being denied: the
individual representation terms can compensate one another. A bound
for the full measure must establish that control instead of inferring
it from (24).

The [finite checks](../../scripts/probe_yang_mills_regular_hessian.py)
and [record](../../data/yang_mills_regular_hessian_diagnostic.json)
verify periodic shell counts by enumeration, the rational bound in
(29), and the priced kernels at even and odd periods. They also display
the soft-mode comparison above. These are checks on the analytic
constants, not samples of the Selected law. No new Lean verification,
uniform restricted Poincare bound, or physical mass gap is claimed.

### At identity, gauge invariance upgrades the estimate to the curl norm

The soft-mode limitation of an absolute Hessian estimate can be addressed
for the regular term **at the exactly flat identity configuration**.
Keep the hypotheses and notation of (24), with N>=4. Write `d h` for
the additive lattice curl, with one orientation for each plaquette,
and `h_0` for the spatial mean of h in each link direction and color.
Put

```text
a=s/(2B+1),       z=exp(-a),
W(a)=1+80 log(1+2/a),
D(a)=1+64 z(1+4z+z^2)/(1-z)^4+16 z/(1-z)^2,
J(a)=(9/16)D(a)+100 W(a)/(exp(2) a^2).
```

Then the full regular additive term, including wrapping labels, obeys

```text
|Hess R(1)[h,h]| <= (delta/t^2) {
      J(a) ||d h||_2^2
      +W(a) exp(-a N/20) ||h_0||_2^2 }.                 (31)
```

The coefficient of the curl norm is independent of N. The harmonic
term is retained explicitly. The estimate needs no sign assumption on
the individual Hessians and does not use the additional affine-Hessian
cancellation in `RegularFamily.vanish`.

**Gauge invariance removes infinitesimal gauge directions at identity.**
For each activity, its first derivative at identity is zero. Constant
site conjugations fix identity, and their adjoint SU(2) action on each
link color has no invariant nonzero linear functional. If `d_0 phi`
is any infinitesimal site-gauge direction, differentiating gauge
invariance once in the gauge parameter and once in an arbitrary link
direction gives

```text
Hess E_i(1)[d_0 phi,h]=0.                               (32)
```

Terms from differentiation of the gauge vector field multiply the
first derivative, which has just been shown to vanish. Thus the Hessian
is unchanged by adding any site gradient to either input.

**An exact axial identity improves the local bound.** Suppose X_i is
nonwrapping about its prescribed anchor. Lift its containing box to
integer coordinates centered at that anchor. Define phi(x) by summing
h along the coordinate path from 0 to x, in axis order 0,1,2,3, and
extend phi to an arbitrary site function outside the box. Set
`h'_mu(x)=h_mu(x)+phi(x)-phi(x+e_mu)`. On any internal edge,

```text
h'_mu(x) = -sum_(nu>mu) sum_(j=0 to x_nu-1, oriented)
    (d h)_(mu,nu)(x_0,...,x_(nu-1),j,0,...,0).           (33)
```

For a negative endpoint n, the oriented sum from 0 to n is minus
the sum over j=n,...,-1. Formula (33) follows by telescoping the
coordinate-path integrals. It involves at most `3r` plaquettes when
`r=max_j |x_j|`, all in the containing box. The lifts of the two
endpoints of an internal edge are adjacent because the support is
nonwrapping.

If M_i is the maximum norm of the curl on plaquettes in that box,
q>=2 gives

```text
max_(e in I_i) ||h'_e||/(1+dist(e.start,o_i))^q
 <= max_(r>=0) 3r/(1+r)^2 * M_i <= (3/4) M_i.           (34)
```

Use (32), then (25) with h', and bound `M_i^2` by the sum of squared
curls in the box. If its radius is R_i, the original cover estimate
gives `R_i<=(2B+1)K_i-1`. Any plaquette base in the box is therefore
at distance at most `(2B+1)K_i` from the anchor. Charging that base
with the same exponential support budget as in (26) yields

```text
sum_(i nonwrapping) |Hess E_i(1)[h,h]|
 <= (9 delta/(16 t^2)) D(a) ||d h||_2^2.                (35)
```

Here `D(a)` bounds `sum_o exp(-a dist(o,0))` uniformly on the torus.
Its displayed formula is exactly the sum of the infinite-lattice
shell majorant `1+sum_(r>=1)(64r^3+16r)exp(-ar)`.

**Wrapping labels have a small but nonzero harmonic remainder.**
A label that fails `Nonwrapping` has `K_i>=N/[10(2B+1)]`. A label
reading a link based at x also has `K_i>=dist(o_i,x)/(2B+1)`.
Using half of each inequality in the same anchored mass estimate,
then repeating (25)--(28), proves

```text
sum_(i wrapping) |Hess E_i(1)[h,h]|
 <= (delta/t^2) W(a) exp(-a N/20) ||h||_2^2.            (36)
```

To apply (36), first use (32) to remove the gradient in the orthogonal
periodic Hodge decomposition `h=d_0 phi+h_T+h_0`. The transverse part
h_T has zero spatial mean. Fourier decomposition of the lattice curl
gives

```text
||h_T||_2^2 <= ||d h||_2^2/[4 sin(pi/N)^2]
             <= (N^2/16) ||d h||_2^2.
```

The norm in (36) is consequently `||h_T||_2^2+||h_0||_2^2`.
The elementary maximum
`sup_(x>0) (x^2/16) exp(-a x/20)=100/(exp(2)a^2)`
now gives (31), together with (35). No zero mode was removed from the
underlying measure; h_0 remains in the inequality.

**The coefficient also tends to zero along the actual calendar.**
The inequalities

```text
D(a) <= 1+480(1+1/a)^4,
1/a_m <= (2B_m+1)/s_0
```

show `J(a_m)=O(1+(log hatBeta_m)^8)`. Equation (30)'s prefactor
therefore gives `(delta_m/t_m^2)J(a_m) -> 0`, uniformly in volume
and starting depth. This proves control of the regular quadratic
correction in the appropriate curvature norm at identity.

This is still a statement at one background. Extending it to the
nonflat configurations sampled by the actual measure requires more:
there the first derivative need not vanish, and the differentiated
gauge identity contains an additional first-derivative term. The
estimate also does not control the forced gas or mask boundaries.
Stability of a massless reference quadratic form supplies no common
physical heat contraction by itself. Neither (18) nor the requested
exponential heat bound has been proved here.

The same diagnostic checks (33) on six local boxes, including negative
coordinates, and checks the curl/Hodge identities on four finite tori.
The signed homotopy, support charging, and Fourier inequalities above
are the analytic argument; those finite checks verify the formulas
and conventions. The statements have not been formalized in Lean.

### The nonflat gauge identity retains a first-derivative term

The flat argument above uses stationarity at identity. There is an exact
replacement away from identity, but its extra term cannot be discarded.
For a smooth gauge-invariant scalar F, use left increments and set

```text
X_phi(U)_e = phi_x-Ad_(U_e) phi_y,       e=(x,y),
B_phi(U)_e = [phi_x,Ad_(U_e) phi_y].
```

The bracket of imaginary quaternions is `[u,v]=2 u cross v`. The
site-gauge orbit is `exp(s phi_x) U_e exp(-s phi_y)`. Its initial
velocity is X_phi and its covariant acceleration is `-B_phi` for the
product bi-invariant metric. Twice differentiating its constant F value
therefore gives

```text
Hess F(U)[X_phi,X_phi] = sum_e <D_e F(U),B_phi(U)_e>.     (37)
```

This uses an ambient geodesic Hessian evaluated on the initial tangent;
the gauge orbit itself need not be a geodesic. At identity the right
side vanishes for the regular activities, as used in (32).

There is a volume-independent bound for the gradient on a chamber
with constant flags. The first-derivative cap, restricted to a single
internal link e, gives
`||D_e E_i||<=b_i/[t(1+dist(e.start,o_i))^q]`. Repeating the
support-price charging in (26) proves

```text
sup_e ||D_e R(U)|| <= (delta/t) G_q(a),
G_q(a) <= 1+80 exp(-a)/(1-exp(-a))^2
        <= 1+80(1+1/a)^2,            q>=2.              (38)
```

Here the shell estimate is
`(64r^3+16r)/(1+r)^q<=80r`. In four dimensions each site is an
endpoint of eight positive-direction links. Applying `2uv<=u^2+v^2`
to (37) consequently gives

```text
|Hess R(U)[X_phi,X_phi]|
 <= 8(delta/t) G_q(a) sum_x ||phi_x||^2.                (39)
```

Along the Selected calendar,
`delta/t=hatBeta^(-3/5)/monitor`, and the bound in (38) grows at
most as a fixed constant times `1+(log hatBeta)^4`. The coefficient
in (39) tends to zero. This controls the extra term in the site-gauge
parameter norm. It does not identify that norm with the curvature norm
or set the extra term to zero.

**A regular payload shows that a curvature-only extension is false.**
Let i,j,k be orthonormal quaternion units, and work on a torus of
side N>=32. Take a=0, b=e_1, and let the only nonidentity link be
`U_(a,1)=exp(theta k)`. Use the (0,1) plaquette based at `p=-e_0`
and its translate based at `q=p+e_2`. Let `P=U_(p,2)` connect their
bases, and define the smooth local gauge-invariant payload

```text
E(U)=c ||H_p(U)-P H_q(U) P^(-1)||^2,       c>0.          (40)
```

It vanishes at identity. Its Hessian at identity is twice c times the
inner product of the differences of the two linearized curls. For
affine link directions those curls agree, so this payload satisfies
the affine-Hessian cancellation in `RegularFamily.vanish`. Its support
is the unit cube in axes 0,1,2 based at p, and reads only internal
links. Smoothness on the compact finite product and finite derivative
order give finite caps. Scaling c sufficiently small makes it obey
any prescribed positive regular allowance at a fixed budget point.

Set `phi_a=i`, `phi_b=j`, and phi=0 elsewhere. All brackets B_phi
vanish except on (a,1), where
`B_phi=2 cos(2theta) k`. The first derivative of E on that link in
the k direction is `2c sin(theta)`. Thus (37) gives the exact value

```text
Hess E(U_theta)[X_phi,X_phi]=4c sin(theta) cos(2theta).
```

Define the linearized plaquette map by
`Dcal_U h=(d/ds H_f(exp(s h)U)|_0) H_f(U)^(-1)`, with one
positive orientation per face. Gauge covariance gives
`Dcal_U X_phi=phi_(f.base)-Ad_(H_f) phi_(f.base)`. Only three
nonflat plaquettes are based at a, and none is based at b. Consequently

```text
||Dcal_(U_theta) X_phi||_2^2 = 12 sin(theta)^2,
|| (X_phi)_0 ||_2^2 = 4 sin(theta)^2/N^4,
Hess E[X_phi,X_phi]/||Dcal X_phi||_2^2
 = c cos(2theta)/(3 sin(theta)).                        (41)
```

The last ratio tends to positive or negative infinity as theta tends
to zero from the respective side. All plaquettes are strictly healthy
for sufficiently small nonzero theta. Even allowing an additional
fixed multiple of the harmonic norm in (41) does not fix a proposed
curvature-only bound: both squared norms are of order theta^2, whereas
the Hessian is of order theta.

Translation and signed symmetry do not force cancellation of this
example. Include all translated signed images of (40) as addresses
with the same positive small coefficient. There are finitely many
images per anchor; complete the countable indexing by zero-padded
copies of the same finite orbits. This provides the required label
permutations. On the one-link commuting background, each image has
value `2c(1-cos(l theta))` for an integer `|l|<=2`. Every derivative
with respect to theta has the same weak sign for `|theta|<pi/4`,
and the seed term has `|l|=1`. Applying (37) to their sum preserves
the divergence in (41). The common coefficient can be reduced to
meet the per-anchor weighted budget.

This is an obstruction to an inference from the regular-activity
format. It does not identify (40) with an activity of the actual
Selected trajectory. Moreover X_phi is a gauge direction: the example
does not disprove an inequality on the properly reduced physical space.

### The healthy Wilson action has negative horizontal curvature

There is also a pointwise obstruction for the **actual bare Wilson
action**, in directions that are already gauge-horizontal and have
zero spatial mean. Thus making the preceding gauge correction alone
does not provide pointwise convexity for the full measure.

Let N>=4 and put the same links at every site:

```text
U_0=exp(epsilon i),   U_1=exp(epsilon j),   U_2=U_3=1,
u=sin(epsilon)^2,
sigma(x)=cos(2 pi x_2/N),
h_0(x)=sigma(x)i,    h_1(x)=-sigma(x)j,   h_2=h_3=0.
```

Here subscripts 0 and 1 label link directions; the spatial mean of
the whole direction h is zero. The gauge-divergence condition is

```text
sum_mu [h_mu(x)-Ad_(U_mu(x-e_mu)^(-1)) h_mu(x-e_mu)] = 0.
```

It holds exactly: sigma is independent of x_0,x_1 and the two nonzero
colors commute with their respective background links. Thus h is
orthogonal to every infinitesimal site-gauge direction.

Only (0,1) plaquettes are nonflat, and their chord is `2u`. For
any positive threshold t choose epsilon so that `2u<t`; the
configuration lies strictly inside the all-healthy region. Write
`S(U)=sum_f (1-Re H_f(U))`, the normalization in `Wilson/Law.lean`,
and `lambda_N=4 sin(pi/N)^2`. Direct differentiation along the product
geodesic `exp(s h)U` gives

```text
Hess S(U)[h,h]/||h||_2^2 = lambda_N-4u,
||Dcal_U h||_2^2/||h||_2^2 = lambda_N+4u^2.              (42)
```

To verify the first identity, at each (0,1) plaquette the energy is
exactly `2[u-sin(s sigma(x))^2]^2`, whose second derivative at zero
is `-8u sigma(x)^2`. The (0,2) and (1,2) plaquettes each contribute
`(sigma(x+e_2)-sigma(x))^2`; all other planes contribute zero.
The discrete cosine has difference energy lambda_N times its squared
norm, and `||h||_2^2=2 sum_x sigma(x)^2`.

For the second identity, the derivative of the (0,1) holonomy at
one site is the quaternion `-2u sigma(x)(i+j)`, of squared norm
`8u^2 sigma(x)^2`. The two spectator planes contribute the same
difference energies as above. Right multiplication by the inverse
holonomy preserves these norms.

For `N>=8/u`, `lambda_N<=pi^2 u^2/16<u^2`, and (42) implies

```text
Hess S(U)[h,h] < 0,
Hess S(U)[h,h]/||Dcal_U h||_2^2 <= -3/(5u) -> -infinity
                                  as epsilon -> 0.     (43)
```

Thus there is no volume-independent constant K giving the lower bound
`Hess S>=-K ||Dcal_U h||_2^2` on all strictly healthy configurations,
even in this horizontal, zero-mean class. The normalized bare potential
is `beta S+log Z`; its Hessian is exactly beta times (42). These are
configurations of the bare law used at `Selected.starts`, and the
pointwise calculation applies to every sufficiently large allowed
native period. It is not based on an arbitrary replacement prediction law.

The conclusion concerns pointwise convexity and a proposed Hessian
comparison. It is **not a failure of Poincare or exponential correlation
decay**. The probability and contribution of neighborhoods of these
configurations have not been bounded. An integrated variance argument
can still compensate negative potential curvature with other terms;
it must demonstrate that compensation for the actual measure. Restricting
to healthy configurations, removing the spatial mean, or projecting out
site gauges does not establish it by itself.

The [diagnostic](../../scripts/probe_yang_mills_nonflat_hessian.py)
and [record](../../data/yang_mills_nonflat_hessian_diagnostic.json)
check 12 nonflat Ward identities, 12 affine flat cancellations, eight
payload obstruction cases, and 16 Wilson-profile cases. They use direct
quaternion jets through second order. The spectator-profile calculation
stores one coordinate and retains the exact multiplicity of the other
three; it represents the full four-dimensional field. These are finite
checks of the displayed analytic identities, not probability estimates
or fresh Lean verification. The requested physical heat bound remains open.

### Integration by parts produces joined loop observables

The pointwise Hessian obstructions do not prohibit an integrated argument.
For the normalized bare Wilson law, that argument starts with exact
identities. Let `e_p=1-Re H_p`, `S=sum_p e_p`, and
`mu_beta=Z_beta^(-1)exp(-beta S)Haar`. Use the product round-SU(2)
Laplacian and write

```text
Gamma(F,G)=sum_e <D_e F,D_e G>,
L_beta F=Delta F-beta Gamma(S,F).
```

This is an auxiliary Langevin generator. It is not the physical
Hamiltonian or the imaginary-time operator in `HeatGap.lean`.
Compact-group integration by parts gives, for smooth F,G,

```text
E_mu[F L_beta G]=-E_mu[Gamma(F,G)],
Delta e_p=12(1-e_p),
Gamma(e_p,e_p)=4e_p(2-e_p).                             (44)
```

There are four distinct links in a plaquette on the periods used here.
For each link, the fundamental quaternion coordinates have Laplacian
eigenvalue -3, giving the factor 12.

**Different plaquettes introduce a joined loop.** For two distinct
plaquettes sharing a link e, choose their orientations and basepoints
so their words are `U_e P` and `Q U_e^(-1)`. Reversing a plaquette
preserves its real trace. The two gradients on e are the imaginary
parts of these holonomies, with opposite signs. The quaternion identity
`Re(AB)=Re(A)Re(B)-Im(A).Im(B)` therefore gives

```text
Gamma(e_p,e_q)=Re W_(p#q)-(1-e_p)(1-e_q),               (45)
```

where the joined word is P Q, of length six. The shared link cancels
by cyclicity of the real trace. Disjoint plaquettes have zero Gamma.
On a torus of side at least four, two distinct elementary plaquettes
share at most one link; if using another geometry, sum its shared-link
contributions rather than assuming this simplification.

Thus the exact drift of one energy is

```text
L_beta e_p=12(1-e_p)-beta sum_q Gamma(e_q,e_p).          (46)
```

For example, centering a second energy in (44) gives the integrated
identity

```text
12 Cov(e_q,e_p)
 + beta Cov(e_q,Gamma(S,e_p)) = E Gamma(e_q,e_p).        (47)
```

It is an equality, not a variance bound: the covariance with the
joined-loop drift remains. For a polynomial q(e), the chain rule is

```text
L_beta q(e)=sum_p partial_p q(e) L_beta e_p
             +sum_(p,r) partial_(p,r) q(e) Gamma(e_p,e_r).
```

Consequently the terms introduced by integration by parts must be
controlled instead of being silently replaced by energy polynomials.

**All plaquette energies can agree while this drift differs.** Here
is a full periodic four-dimensional example, including the periodic
seam. Take N>=5, choose two unit imaginary vectors n,m with
`n.m=cos(rho)`, and put `u=exp(theta n)`, `v=exp(theta m)`.
Let every link in directions 0,2,3 be identity, and set

```text
U_1(x)=G_(x_0),
(G_0,G_1,G_2,G_3,G_4,...,G_(N-1))=(1,u,v u,u,1,...,1).
```

The (0,1) plaquette holonomies in consecutive x_0 columns are
`u,v,v^(-1),u^(-1),1,...,1`; all other planes are flat. The entire
plaquette-energy vector is therefore independent of rho, as is the
bare action. The padding column is necessary for the formula below:
at N=4 the final inverse plaquette is also the periodic neighbor of
the first one and contributes an extra term.

Let p be the (0,1) plaquette based at 0 and q its neighbor based
at e_0. Their common link is `(e_0,1)`. Directly,

```text
Gamma(e_p,e_q)=-sin(theta)^2 cos(rho),
Gamma(S,e_p)=(2-cos(rho))sin(theta)^2,
L_beta e_p=12cos(theta)-beta(2-cos(rho))sin(theta)^2.     (48)
```

The neighboring flat column contributes zero. Contributions from the
two same-plane neighbors in direction 1 are each `-sin(theta)^2`,
while the self term is `4sin(theta)^2`, giving (48).
For beta>0 and nonzero small theta, rho=0 and rho=pi/2 have
identical energy data and different drift. All plaquettes can be made
strictly healthy, with maximum chord `2|sin(theta/2)|`.

In particular, `L_beta e_p` is not any polynomial in the energies.
Since these functions are continuous and the bare law has full support,
an almost-everywhere polynomial identity would imply an everywhere
identity and contradict (48). Hence every fixed finite-degree energy
polynomial space containing the linear energies fails to be invariant
under this generator. The example establishes pointwise failure of
energy-only drift and polynomial noninvariance; it does not, by itself,
settle invariance of all merely measurable energy functions modulo
null sets.

**A restricted Gamma2 bound would not repair that closure problem.**
This is a general logical issue, distinct from Yang--Mills. Consider
the reversible three-state chain with uniform stationary law and
positive operator

```text
A=eta v v^T+w w^T,       0<eta<1,
v=(1,1,-2)/sqrt(6),      w=(1,-1,0)/sqrt(2).
```

Its off-diagonal rates are `q_12=1/2-eta/6` and
`q_13=q_23=eta/3`; thus it is an irreducible Markov generator
with eigenvalues 0,eta,1. For
`f=sqrt(3)[sqrt(1-eta)v+sqrt(eta)w]`, uniform expectation gives

```text
Var(f)=1,
<f,Af>=2eta-eta^2,
||Af||^2=eta+eta^2-eta^3 >= (1/2)<f,Af>.                (49)
```

The last estimate holds on the whole one-dimensional span of f,
yet its Dirichlet-to-variance ratio tends to zero. Thus an integrated
Gamma2 estimate restricted to a noninvariant test class does not
automatically give the desired Poincare inequality for that class.
This finite chain is a control for that implication, not a Yang--Mills
counterexample.

### Compressing onto energies retains a conditional Haar matrix

It remains possible to formulate the exact energy variance problem
without claiming that (46) closes pointwise. Let `E(U)=(e_p(U))_p`
be the full energy map, and let `nu_0=E_*Haar`. Its bare-law pushforward
is exactly

```text
nu_beta(de)=Z_beta^(-1)exp(-beta sum_p e_p) nu_0(de).     (50)
```

On a fixed finite torus these measures are equivalent. Because the
tilting factor depends only on E(U), it cancels in conditional
probabilities given E(U). Thus the conditional distribution of the
link variables given their entire energy vector is the same under
the bare Wilson law and Haar measure, for almost every energy vector.

Define the conditional matrix

```text
A_(p,q)(e)=E_Haar[Gamma(e_p,e_q) | E=e].                 (51)
```

This matrix depends on the lattice and the energy vector but not on
beta. It is positive semidefinite; its diagonal is exactly
`4e_p(2-e_p)`, and entries for edge-disjoint faces are zero.
Its remaining entries contain conditional expectations of the joined
loops in (45). Conditioning on the *entire* energy vector does not
justify treating those loop orientations as independent or setting
their correlations to zero.

For every pair of energy polynomials q,r the original Dirichlet form
has the exact expression

```text
E_mu[Gamma(q(E),r(E))]
 = integral (grad q(e))^T A(e) grad r(e) dnu_beta(e).    (52)
```

Conditional expectation of the original generator gives the
corresponding compressed generator on polynomials:

```text
Lbar_beta q(e)
 =sum_p [12(1-e_p)-beta sum_r A_(p,r)(e)] partial_p q(e)
   +sum_(p,r) A_(p,r)(e) partial_(p,r) q(e).             (53)
```

This identity needs no Lebesgue density or interior coordinates for
the possibly constrained energy image. Its weak interpretation follows
directly from (44) and (52). More generally the original closed Dirichlet
form can be restricted to the closed L2 subspace of energy-measurable
functions. Its domain is dense there because it contains energy
polynomials, which are dense in L2 of the compact energy image.
The restriction is a closed Markov form. On polynomials its generator
is (53). This constructs an auxiliary energy process; it does not
assert that the projection of the original Langevin process is Markov,
or identify either process with physical imaginary time.

The earlier restricted energy Poincare target for the bare law is
therefore exactly the estimate

```text
Var_(nu_beta)(q)
 <= (P/beta) integral (grad q)^T A(e) grad q dnu_beta,
                     for degree(q)<=2.                (54)
```

No such uniform P has been proved here. Known pointwise energy-gradient
bounds give an upper bound on A, which survives conditional expectation;
they do not supply the lower control or covariance estimate needed
for (54). The conditional Haar matrix and the constrained Haar energy
law remain substantive quantities to estimate.

Equations (50)--(53) are specific to the bare density being an exponential
tilt by the sum of plaquette energies. For a retained Selected law,
one can still condition its Dirichlet form on energies, but its
conditional law cannot be replaced by the Haar conditional law without
a further proof. The path and activity terms can depend on information
beyond individual plaquette energies. No measure transfer or physical
heat-gap implication has been supplied by this compression.

For external context, [Shen--Zhu--Zhu](https://arxiv.org/abs/2204.12737)
prove Langevin functional inequalities and correlation decay in an
explicit strong-coupling regime. This does not supply the weak-coupling
estimate required here. The inspected weak-coupling multiscale proposal
by [Eriksson, version 2](https://ai.vixra.org/pdf/2602.0040v2.pdf)
states its result conditionally on an RG disintegration hypothesis
(H-DIS). Its conditional-score bounds and full conditional-measure
control have not been verified for the Selected construction; a bound
on the regular additive term alone is insufficient to identify them.

The [diagnostic](../../scripts/probe_yang_mills_energy_generator.py)
and [record](../../data/yang_mills_energy_generator_diagnostic.json)
check 16 loop-joining identities, 16 plaquette Laplacians, 18 full
periodic energy-fiber examples, 20 one-plaquette radial integration
identities, and five reversible-chain controls. The radial checks are
one-plaquette comparisons, not integrations of the four-dimensional
law. The displayed arguments establish the exact identities and closure
obstruction; the finite checks verify their constants and conventions.
No uniform variance bound, new Lean theorem, or mass gap is claimed.

### The original noise gives an averaged score bound

Fix one original SU(2) RG step and normalize its actual input law as mu.
Let z=(U,t) include the fine field and **all original physical tags**,
with probability law `pi(dz)=mu(dU) likelihood(U,t)`. The normalization
uses `StepData.chosen`, not a selected tag event. Write Q(z) for the
original prediction, b for the number of coarse links, and
`alpha=beta_input*kernel.penalty>0`. For probability Haar on SU(2), set

```text
Z(alpha)=integral exp(alpha Re R) dR = 2 I_1(alpha)/alpha,
A(alpha)=Z'(alpha)/Z(alpha)=I_2(alpha)/I_1(alpha).
```

The factors `exp(-alpha)` in `penaltyWeight` cancel those in `penaltyZ`.
Thus the original normalized noise and its actual output density are

```text
k(V|z)=Z(alpha)^(-b) exp(alpha sum_e Re(V_e Q_e(z)^(-1))),
rho(V)=integral k(V|z) pi(dz),
pi_V(dz)=k(V|z) pi(dz)/rho(V).                            (55)
```

All derivatives here use the product round-SU(2) metric and left
increments `V_e(s)=exp(s h_e)V_e`. The input branches need only be
measurable: compactness, bounded smooth noise, and rho>0 justify every
displayed output derivative for bounded sources at each fixed volume.
Put `R_e=V_e Q_e^(-1)`. The likelihood score, marginal score, and
**normalized posterior score** are, respectively,

```text
s_e(z,V)=-alpha Im R_e,
g(V)=D log rho(V)=E_(pi_V) s,
sigma(z,V)=D log(dpi_V/dpi)=s-g(V),
E_(pi_V) sigma=0.                                        (56)
```

The sign follows from `Re(h R)=-<h,Im R>` for imaginary h. For any
bounded source F depending only on the fine latent variables,

```text
D_h E_(pi_V) F = Cov_(pi_V)(F,<s,h>)
               = E_(pi_V)[(F-E_(pi_V)F)<sigma,h>].        (57)
```

A source that also depends on V contributes the additional term
`E_(pi_V) D_h F`. Subtracting a V-only term B(V) from the joint
log density changes the conditional normalizer by the same factor.
Consequently it does **not change sigma or (57)**. In particular,
absorbing a coarse-only effective action cannot establish smallness
of the normalized conditional score. A change of fine coordinates
requires accounting for its derivative and metric terms separately.

There is an exact, volume-independent **averaged** bound. Under the
joint law in (55), the change of variables `V_e=R_e Q_e(z)` makes
the R_e independent tilted Haar variables, independent of z. Radial
integration by parts gives

```text
E R_0=A(alpha),
E R_i=0,  E R_i R_j=(A(alpha)/alpha) delta_ij,  i,j=1,2,3.
```

Indeed `Delta R_0=-3R_0` and `|D R_0|^2=1-R_0^2` imply
`alpha E(1-R_0^2)=3A`; rotation symmetry distributes this equally
over the three colors. Hence `E s=0` and `E ss^T=alpha A I_(3b)`.
Writing `Sigma(V)=Cov_(pi_V)(s)`, total covariance proves

```text
E_rho Sigma(V) + E_rho[g(V)g(V)^T] = alpha A(alpha) I,
E_rho Sigma(V) <= alpha A(alpha) I.                       (58)
```

The inequalities are in positive-semidefinite order. They include the
actual input law and every tag; no replacement prediction law is used
in this proof. Conditional Jensen also gives, for every fixed h,

```text
E_rho exp(<h,g(V)>)
 <= product_e Z(alpha sqrt(1+|h_e|^2))/Z(alpha)
 <= exp(alpha ||h||_2^2/2).                              (59)
```

For the first expression, rotational invariance of Haar on the unit
three-sphere combines the real and imaginary linear sources. For the
last inequality integrate `d log Z(r)/dr=A(r)<=1` and use
`sqrt(1+x)-1<=x/2`. This is a bound for the actual output score,
not an estimate of the physical heat correlation.

The pointwise identity retains more information:

```text
Sigma(V)[h,h]
 = Hess(log rho)_V[h,h]
   + alpha sum_e E_(pi_V)(Re R_e) |h_e|^2.               (60)
```

It follows by differentiating the mixture twice along the product
geodesic: `D_h^2 log k=-alpha sum_e Re R_e |h_e|^2`. A bound on the
**full** marginal Hessian can therefore bound Sigma, with an additional
term of size alpha. The earlier regular-activity Hessian estimate bounds
only one part of log rho; it neither supplies that full bound nor makes
the alpha term small. Flags, path terms, and gas terms cannot be dropped.

Equations (58)--(59) do not close the variance iteration. Cauchy--Schwarz
in (57), followed by taking the supremum over unit h, yields

```text
|D E_(pi_V)F|^2 <= Var_(pi_V)(F) ||Sigma(V)||_op.          (61)
```

Its integral contains the **product** of conditional variance and
conditional score covariance. The unweighted matrix average in (58)
cannot be substituted for a pointwise bound in (61). No weighted
estimate for this product, full conditional Poincare inequality, or
strict physical heat contraction has been proved here.

There is also a reason to avoid demanding a volume-independent trace
bound on the raw score in these coordinates. The actual output is
gauge invariant, by the gauge invariance of the normalized input and
`BlockControl.gauge`. At a coarse site x, take a site-gauge tangent
X_(x,a)(V): it is a on outgoing links, `-Ad(V_e)a` on incoming links,
and zero elsewhere. For period N>=3 it has squared norm `8|a|^2` and
`<g(V),X_(x,a)(V)>=0` pointwise. Consequently,

```text
E_rho Sigma(V)[X_(x,a)(V),X_(x,a)(V)]
 = E_joint <s,X_(x,a)(V)>^2 = 8 alpha A(alpha)|a|^2.     (62)
```

To justify the last equality despite the V-dependent direction,
condition on Q and use the independent R_e. An outgoing term is
`-alpha<Im R_e,a>`. An incoming term is
`alpha<Ad(Q_e^(-1))Im R_e,a>` because conjugation by R_e fixes
Im R_e. These eight centered terms have variance alpha A each.

Choose an independent set I of vertices in the nearest-neighbor torus.
The normalized vectors `X_(x,a)/sqrt(8)` for x in I and an orthonormal
color basis form an orthonormal frame at every V. Positivity of Sigma
and (62) imply

```text
E_rho tr Sigma(V) >= 3 |I| alpha A(alpha).                (63)
```

For even N, a checkerboard gives `|I|=N^4/2`; for general N>=3,
the degree-eight graph has `|I|>=N^4/9`. Thus an unscaled whole-score
trace bound independent of volume fails for the original raw coordinates.
These directions are gauge directions. This statement **does not
disprove a gauge-reduced conditional bound**: physical source responses
annihilate these directions, as the following construction makes explicit.

### Gauge averaging leaves a conditional second-response problem

First sum the original tags to recover `K(U,V)=StepData.density(U,V)`.
Let the fine site-gauge group carry probability Haar and define

```text
Kbar(U,V)=integral K(gauge_g U,V) dg,
pibar_V(dU)=mu(dU) Kbar(U,V)/rho(V).                      (64)
```

The restriction from fine gauges to the embedded coarse sites is
surjective. Joint gauge covariance of K therefore makes Kbar separately
gauge invariant in U and V. Kbar stays positive, smooth in V, and
normalized in V. Gauge invariance of mu shows that it has the same
output rho. More strongly, for every bounded gauge-invariant fine F,

```text
integral F(U)K(U,V) mu(dU)
 = integral F(U)Kbar(U,V) mu(dU).                         (65)
```

This follows by the change of variables U'=gauge_g U for each g.
Thus (64) changes no physical conditional expectation. It is a
calculation of the same expectation, not a new RG step or a replacement
history. Its reduced normalized score is

```text
sigmabar(U,V)=D log Kbar(U,V)-g(V).
```

For completeness, consider the joint law of (U,g,t,V) with prior
`mu(dU) dg likelihood(gauge_g U,t)` and original noise. The change
U'=gauge_g U gives the same joint law of (U',t,V) as (55). Conditional
expectation of s-g over g,t at fixed U,V is sigmabar. Conditional
Jensen then proves

```text
E_(pibar_V) sigmabar sigmabar^T <= Sigma(V).               (66)
```

At V=1, constant coarse conjugations fix the output field. Every
`Kbar(U,.)` is invariant under them, and the adjoint representation
on each imaginary-quaternion link has no nonzero invariant vector.
Its gradient at 1 must vanish, for every U. The same applies to rho.
In particular `sigmabar(U,1)=0`: the raw gauge trace floor (63) does
not survive as a floor for this reduced score at identity.

The next derivative contains the actual unresolved response. Set
`H_U=Hess_V log Kbar(U,V)|_(V=1)` and
`m_F(V)=E_(pibar_V)F`. Differentiating (64), using the vanishing first
derivatives just proved, gives the exact identities

```text
Hess log rho(1) = E_(pibar_1) H_U,
D_h^2 m_F(1) = Cov_(pibar_1)(F,H_U[h,h]).                 (67)
```

Polarization gives the mixed version. A marginal Hessian estimate
controls an average of H_U, not its conditional fluctuations or its
covariance with a physical fine source. Quantitative control of those
fluctuations under the actual conditional law is still missing.

A comparison checks that this distinction remains after gauge reduction.
Take prediction Q to have product Haar law and use the same original
noise at alpha>0. Then rho=1 exactly. For edge-disjoint plaquettes p,q,
the gauge-invariant fine source `F(Q)=e_p(Q)-e_q(Q)` satisfies

```text
m_F(V)=A(alpha)^4 [e_p(V)-e_q(V)].                        (68)
```

Indeed the posterior links are independent and `E(Q_e|V)=A V_e`;
the four distinct factors in each loop give A^4. Taking a unit h on
one edge of p disjoint from q yields `D_h^2 m_F(1)=A^4`, while
`Hess log rho=0`. Moreover A^4 tends to one as alpha tends to infinity.
By (65), this is also the response for the gauge-averaged kernel.

One can independently check the constant in (68) by one-link integration
by parts. At V=1 let `T=alpha^2 Q_i^2-alpha Q_0`. Then
`E T=0` and `E(Q_0 T)=-A`, using
`alpha E(Q_0 Q_i^2)=E Q_0^2-E Q_i^2` and `E Q_i^2=A/alpha`.
The other three links have mean A, so `E(F T)=A^4`.

This comparison is **not a Selected step**: its Haar prior and independent
positive noise parameter do not enforce the original beta relation.
It refutes an inference from a small marginal Hessian alone to a small
physical conditional response. It does not refute a bound for the actual
Selected measure or a bound on a remainder after the correct leading
transport is retained. Neither such bound has been obtained here.

The [diagnostic](../../scripts/probe_yang_mills_conditional_score.py)
and [record](../../data/yang_mills_conditional_score_diagnostic.json)
check six radial moment and physical-response cases, four finite-mixture
Fisher identities by deterministic Haar quadrature, 12 normalized
posterior derivative identities, and six gauge-frame moment cases.
Finite mixtures and Haar input are explicitly comparisons; no evolving
Selected measure is sampled. The written proofs establish (55)--(68);
these numerical checks verify constants and conventions. There is no
new Lean verification or proof of the requested exponential heat bound.

### The original soft noise has a flat coercivity bound with a depth cost

For SU(2), the missing conditional variance estimate has a concrete
quadratic reference. It is essential to distinguish conditioning on the **noisy
coarse observation**, as in the original step, from imposing an exact
value of the prediction. The following bounds use the original roll
filter and the full original frame derivative. They apply to the flat
quadratic form, not yet to the nonlinear conditional measure.

Take odd L>=3, J>=2, fine period LM, and coarse period M. Use counting
l2 norms and unitary Fourier transforms. For a principal coarse momentum
`k in [-pi,pi]^4`, retain all L^4 fine aliases
`q_a=(k+2pi a)/L`, represented in `[-pi,pi]^4`, with q_0=k/L.
Define

```text
d_f(q)_i=exp(i q_i)-1,   d_c(k)_i=exp(i k_i)-1,
lambda(q)=sum_i |d_f(q)_i|^2,
u_i(q)=u_L(q_i),   W(q)=product_i u_i(q)^J,
S_i(q)=sum_(r=0)^(L-1) exp(i r q_i).
```

Let P_c(k) be the orthogonal projection onto `d_c(k)^perp`, with
P_c(0)=I. Fine physical tangent vectors satisfy
`d_f(q_a)^* h_a=0` at nonzero q_a; at q_a=0 all four harmonic link
components are retained. Three color components are independent copies
of this calculation. At these modes the curl energy is exactly

```text
E(h)=sum_a lambda(q_a)|h_a|^2.
```

The previously derived full predictor symbol is
`B(q)=diag(W(q)S_i(q))-d_c(k)m(q)`, where m is its original frame
row. The unitary alias matrix X has blocks `L^(-2) B(q_a)`.
Consequently the physical output map is exactly

```text
Qh=P_c Xh
  =L^(-2) P_c sum_a W(q_a) diag(S_i(q_a)) h_a.           (69)
```

This removes the frame term by an orthogonal projection after applying
the original derivative. It does not replace that derivative. In
particular `|Xh|>=|Qh|`. Pure fine gradients map to coarse gradients
by the original Ward identity, so (69) annihilates them.

**Alias bounds.** Set `v_i=|u_L(k_i/L)|` and `W_0=product_i v_i^J`.
For principal k, `2/pi<=v_i<=1`, W_0>0, and each principal alias
maximizes the absolute filter value. Finite Fourier orthogonality gives
`sum_a |u_L((k_i+2pi a)/L)|^2=1`. Hence, for r>=1,

```text
g_r(k_i)=sum_a |u_L((k_i+2pi a)/L)|^(2r)
        <=v_i^(2r-2).
```

Before the output projection in (69), the Gram matrix is diagonal:

```text
(XX*_raw)_ii=L^(-2) g_(J+1)(k_i) product_(j!=i) g_J(k_j).
```

Here X_raw denotes only the diagonal term of X, not the full frame
matrix. This notation is local to the displayed Gram identity. It
proves both bounds

```text
||Q||<=1/L,
||Q||<=(pi/2)^3 W_0/L.                                  (70)
```

The map from the principal physical alias has lower singular value

```text
|Q_0 h_0| >= (2/pi)(W_0/L)|h_0|.                         (71)
```

To see this without dropping a gauge direction, let D=diag(S_i(q_0)).
It obeys `D d_f(q_0)=d_c(k)` and `s_min(D)>=2L/pi`. Therefore

```text
|P_c D h_0|=dist(Dh_0,span(D d_f))
          >=s_min(D) dist(h_0,span(d_f))
          =s_min(D)|h_0|.
```

At k=0 the same statement follows from D=LI and P_c=I. Every
nonprincipal alias has some coordinate of magnitude at least pi/L.
Using `lambda(q)>=4|q|^2/pi^2` gives

```text
lambda(q_a)>=4/L^2,  a!=0.                              (72)
```

**Exact prediction constraints.** If Qh=0, (70)--(71) imply
`|h_0|<=(pi/2)^4 |h_high|`, where h_high contains every other alias.
Equation (72) thus proves

```text
E(h) >= [4/(1+(pi/2)^8)] L^(-2) ||h||^2,
                    h physical and Qh=0.               (73)
```

This holds uniformly in J and the period. It also holds on the smaller
space Xh=0. Harmonic links were retained and are excluded from this
kernel by the prediction constraint itself. However, (73) cannot be
used as though the original noise imposed Qh=0: its penalty is finite.

**The original soft quadratic penalty.** Write
`kappa=kernel.penalty>0`, so alpha=beta_input*kappa. Consider

```text
H_kappa(h)=E(h)+kappa |Qh|^2.
```

If `|k|>J^(-1/2)`, every alias has magnitude greater than
`1/(L sqrt(J))`, and therefore
`H_kappa(h)>=4/(pi^2 J L^2)||h||^2`. In the complementary region,
the variance of the centered uniform roll gives

```text
u_L(k_i/L)>=1-[(L^2-1)/(24L^2)] k_i^2,
W_0>=1-J sum_i(1-u_L(k_i/L))>=23/24.
```

The product inequality uses factors in [0,1], including their J
repetitions. Put `a=23/(12pi)`. Equations (70)--(71) then give

```text
(a/L)|h_0| <= |Qh|+|h_high|/L,
||h||^2 <= (1+2/a^2)|h_high|^2+(2L^2/a^2)|Qh|^2
        <= L^2[(1+2/a^2)E(h)/4+(2/a^2)|Qh|^2].
```

Combining the two regions, and using
`(1+2/a^2)/4<=pi^2 J/4` for J>=2, proves

```text
H_kappa(h) >= (gamma_(J,kappa)/L^2) ||h||^2,
gamma_(J,kappa)=min{4/(pi^2 J),529 kappa/(288pi^2)}.       (74)
```

This is uniform in period and includes the zero mode. Summing over
coarse momenta and the three colors preserves the same constant.

For the original bare Wilson input, on the established strict
minimizing/best-predictor branch, the Hessian of the negative joint
log density at `(U,V)=(1,1)` is

```text
beta_input [||d_f h||^2+kappa ||Xh||^2].
```

The penalty residual is zero there, so the second derivative of the
prediction is multiplied by zero; the unused tags keep their original
normalized masses. On physical tangent vectors this Hessian is bounded
below by `beta_input H_kappa`, and (74) applies. The displayed expression
does not identify the Hessian of a general retained input with the bare
Wilson Hessian.

As a **defined Gaussian comparison** on the finite-dimensional physical
tangent space, the density proportional to
`exp[-beta H_kappa(h)/2]` therefore satisfies

```text
Var_Gaussian(F)
 <= (L^2/beta) max{pi^2 J/4,288pi^2/(529kappa)}
       E_Gaussian |grad F|^2.                            (75)
```

This is the usual Gaussian variance inequality after diagonalizing its
positive precision matrix. It is not yet a disintegration or Poincare
inequality for the original compact-group conditional law.

### A physical soft mode prevents a depth-independent flat bound

The dependence on J in a bound for the soft quadratic form cannot
simply be removed while keeping kappa fixed. A family using the full
original predictor proves this already at the flat field.

For integer n>=3 choose

```text
J=n^3,    M=200n^4,    coarse mode number r=M/n,
k=(2pi/n,0,0,0),       q_0=k/L.
```

These are valid periodic modes. They also satisfy the original patch
buffer `LM>100((J+3)L+1)`. Put all input amplitude in the principal
alias, in link direction one with one fixed color. It is transverse
because only q_0's direction-zero component is nonzero. The original
frame row component m_1(q_0) vanishes: its centered coordinate and
roll averages are odd in coordinate one, while the input phase is
independent of that coordinate. Also S_1=L. The **full** original
predictor therefore gives

```text
Xh=(1/L) u_L(2pi/(nL))^J h,
H_full(h)/||h||^2
 =4 sin^2(pi/(nL))+(kappa/L^2)u_L(2pi/(nL))^(2n^3),    (76)
H_full(h)=E(h)+kappa|Xh|^2.
```

The earlier principal-alias estimate
`|u_L(k/L)|^2<=1-[8/(27pi^2)]k^2` yields

```text
L^2 H_full(h)/||h||^2
 <=4pi^2/n^2+kappa exp(-32n/27) -> 0.                    (77)
```

A complex Fourier vector suffices for the Rayleigh bound; splitting
it into real and imaginary fields gives at least one real field
with no larger quotient. Thus no positive constant c independent
of J can make `H_full>=c L^(-2) I` hold for every admissible shape
at fixed kappa. This also prevents that stronger flat bound for
H_kappa. It does not prove that the 1/J dependence in (74) is optimal.

The mechanism is specific: deep roll averaging nearly erases this
physical fine mode from the noisy observation, but it still has small
Wilson curl energy. Exact conditioning can detect arbitrarily small
nonzero filter coefficients; a finite noise penalty cannot impose the
same constraint. No coarse observation has been replaced by an exact
prediction constraint in (74)--(77).

### Exact tree coordinates give a small-chart conditional variance bound

For the **bare input step**, the quadratic estimate can be extended to
an actual nonlinear conditional law restricted to a small chart. This
uses the earlier exact block-forest Haar factorization; it does not
assume that a fixed linear transverse slice gives a uniform nonlinear
gauge chart on the whole torus.

Use the rooted tree in every L^4 cell described above. Its internal
site-gauge variables integrate over full probability Haar, and its
off-tree links q have product Haar prior. Fine gauges equal to identity
at the coarse roots leave V fixed and leave the original kernel
unchanged by `BlockControl.gauge`. Thus this quotient preserves the
original conditional law, not just the bare action.

We first bound the flat Hessian in these independent off-tree
coordinates. Let H integrate a link vector along the internal tree,
with zero value at each root, and put T=I-d_f H. Tree paths have
length at most 4(L-1), and each cell has L^4 vertices. Cauchy--Schwarz
on each path, followed by summing over vertices, gives

```text
||H||<=2 L^(5/2),   ||d_f||<=4,
||T||<=C_T=1+8L^(5/2),   B T=B.                         (78)
```

Here B denotes the full spatial predictor derivative, whose Fourier
alias matrices were denoted X. The Ward identity proves BT=B because
H vanishes at the coarse roots. This use of B agrees with the earlier
cell-coordinate convention.

A conservative bound for its norm is

```text
||B||<=C_B=66R,     R=(J+3)L.                            (79)
```

For clarity, this does not use the small physical bound (70) for
the full frame matrix. The first frame derivative is the difference
of two normalized averages of route integrals of length at most 8R,
so its coefficient row l1 norm is at most 16R. A connector contributes
two frames and one length-L segment, giving at most `32R+L<=33R`
per output link row. Averaging over the original rolls preserves that
bound. Translation by coarse cells makes each fine column sum at
most the sum of the four output-direction row sums, hence 132R.
The matrix Schur bound gives `sqrt(33R*132R)=66R`. Repeated reads on
a periodic lattice only combine coefficients and cannot increase
these absolute-sum estimates.

Let h vanish on tree links, as an off-tree coordinate variation does.
Decompose it by the exact fine Fourier Hodge projection as
`h=h_T+d_f phi`, retaining all harmonic components in h_T. Write psi
for the values of phi at the coarse roots and extend psi constantly
inside each fine cell. Tree telescoping gives

```text
h=T h_T+d_f psi_extended,
B h=B h_T+d_c psi,
||d_f psi_extended||^2=L^3 ||d_c psi||^2.                (80)
```

The last identity counts the L^3 links crossing each coarse cell face.
There is no inverse long-wavelength Laplacian in the resulting bound:

```text
||h|| <= (C_T+L^(3/2)C_B)||h_T||+L^(3/2)||B h||.
```

Because curl kills gradients and P_c B kills fine gradients, (74)
controls h_T by `||d_f h||^2+kappa||B h||^2`. Consequently, with

```text
C_F=2(C_T+L^(3/2)C_B)^2 L^2/gamma_(J,kappa)+2L^3/kappa,
c_F=C_F^(-1)>0,
```

we have the volume-independent estimate

```text
||d_f h||^2+kappa||B h||^2 >= c_F ||h||^2,
                               h_tree=0.               (81)
```

This constant is deliberately loose but retains only polynomial
shape costs at fixed positive kappa. In particular, no gauge direction
was dropped without accounting for its effect on the independent
coordinates and their product Haar law.

**The actual local conditional measure.** Write each free link as
q_e=exp(a_e) and the fixed coarse observation as V_e=exp(b_e). On the
previously proved strict minimizing/best-predictor chart, all unused
tags retain their normalized masses and the original kernel is the
original noise around the unique prediction P(q). For a bare input
of coupling beta, the quotient conditional density is therefore
proportional to

```text
exp[-beta V(a,b)] product_(free e) j(a_e) da_e,
V(a,b)=S(exp a)+kappa sum_e price(V_e P(exp a)_e^(-1)),
j(a)=(sin |a|/|a|)^2,  j(0)=1.                         (82)
```

The tree links in exp a are fixed to identity. All omitted factors
in (82) are independent of a. At a=b=0, the Hessian of V is exactly
the form in (81).

Fix the shape and kernel parameters and assume the original patch
buffer. There exist r_0>0 and a finite D>0, independent of the torus
period and beta, such that the strict branch holds for
`||a||_infinity,||b||_infinity<=r_0` and

```text
||Hess_a V(a,b)-Hess_a V(0,0)||_op
 <=D(||a||_infinity+||b||_infinity).                     (83)
```

This is a uniform finite-range estimate, not merely continuity in a
dimension growing with volume. Each plaquette term has fixed finite
support. Each prediction term depends only on a patch of the fixed
radius R, where the earlier strict-branch implicit-function argument
gives bounded third derivatives on a smaller compact chart. For each
Hessian row, only a shape-bounded number of output terms can contribute.
Summing their absolute third derivatives, including the b derivatives,
and applying the matrix Schur bound proves (83). Restricting to off-tree
columns only reduces these absolute sums. No period factor enters D.
An explicit numerical value of D or of the resulting radius has not
been computed here.

Choose

```text
0<r<=min{r_0, pi/4, c_F/(4D)}.
```

For any fixed observation with `||b||_infinity<=r`, let nu_(V,r) be
the **actual bare-step conditional law further conditioned** on
`|a_e|<=r` for every off-tree link. This event has positive probability.
Its log-coordinate support is a convex product of Euclidean balls.
Equations (81)--(83) give `Hess_a V>=c_F I/2` throughout that support.
The Haar contribution does not spoil convexity: for 0<s<pi,

```text
f(s)=-2 log(sin(s)/s),
f'(s)=2(1/s-cot s)>=0,
f''(s)=2(csc(s)^2-1/s^2)>=0.
```

Thus `-log j(a)` is convex, including its smooth value at zero. The
full negative log density in (82) has Hessian at least beta c_F/2.
The convex-domain variance inequality now proves, for smooth F,

```text
Var_(nu_(V,r))(F) <= (2C_F/beta) E_(nu_(V,r)) |grad_a F|^2
                 <= (2C_F/beta) E_(nu_(V,r)) sum_(free e)|D_e F|^2.
                                                               (84)
```

One way to verify the variance inequality is to solve the centered
Neumann equation Lu=F for the weighted Laplacian. The integrated
Bochner identity, with nonnegative convex-boundary contribution,
gives `E(Lu)^2 >= (beta c_F/2) E|grad u|^2`. Integration by parts
and Cauchy--Schwarz then give (84); convex smooth approximation handles
the product domain's corners. The last inequality uses the fact that
the differential of the SU2 exponential has norm at most one on this
chart. For gauge-invariant fine observables the internal gauge variables
integrate out exactly, and the displayed free-link energy is bounded
by the full fine-link energy.

The normalized conditional score is controlled **inside this same
chart** as well. Let
`N(a,V)=sum_e price(V_e P(exp a)_e^(-1))`. Locality and the same
compact strict-branch derivative bounds give a finite, period-independent
constant C_mix with `||D_a D_V N||_op<=C_mix`. The a-dependent part of
the coarse likelihood score is `s=-beta kappa D_V N`. For fixed coarse
direction h, (84) therefore gives

```text
Var_(nu_(V,r))(<s,h>)
 <=2 C_F beta kappa^2 C_mix^2 |h|^2.                     (85)
```

The chart event is fixed independently of V, so differentiation of its
normalizer gives exactly the centered-score covariance identity (57).
For a V-independent fine source F, applying (84)--(85) to that identity
proves

```text
|D_V E_(nu_(V,r))F|^2
 <=4 C_F^2 kappa^2 C_mix^2 E_(nu_(V,r)) |grad_a F|^2.    (86)
```

This estimates the normalized response with a pointwise-in-V operator
bound on the score covariance, rather than substituting its unweighted
average. It is still a local estimate. Its constant has not been shown
to be a contraction or to have the scale dependence required by a
variance iteration.

Equation (84) is a nonlinear, volume-independent **small-chart**
conditional Poincare bound for the bare step. It does not estimate
the probability of the chart, the variance between it and its
complement, or conditional transitions between other charts. Those
terms are required to extend it to the full conditional law. A
retained input also contains the actual path and activity density;
it cannot be replaced by the bare input in (82).

The regular marginal Hessian estimate alone does not supply these
missing estimates. Nor does `Schedule.Gentle`, which compares log L
with accumulated log dilation, automatically bound L by a subpower
of beta. The constants must be checked on the actual calendar.
The local variance bound is not a bound for the physical Hamiltonian
and does not prove the requested exponential heat decay.

The [diagnostic](../../scripts/probe_yang_mills_fast_coercivity.py)
and [record](../../data/yang_mills_fast_coercivity_diagnostic.json)
check 20 full-alias bounds and frame projections, 12 exact-constraint
spectra, 36 soft-penalty spectra, seven periodic soft-mode examples,
and 12 spectra in the exact forest coordinates.
Sixteen alias cases also compare the closed convolution characteristic
with the earlier direct-roll implementation. At larger J the new
calculation uses the exact characteristic `u_L^J`, avoiding accumulation
of floating-point mass error in repeated convolution. None of the prior
diagnostics or formal files was modified. These finite checks verify
constants and conventions; the analytic arguments are (69)--(86).
The full conditional Poincare inequality and exponential heat bound
remain unproved, and there is no new Lean verification.

### The original tag sum has a local input density ratio

The small-chart result can be complemented by a bound that holds for
arbitrary fine configurations and arbitrary coarse observations. It
retains all original tags, including changes of branch and zero tag
masses. The resulting finite-block variance estimate is weaker in
coupling than (84), but does not restrict the fine block to a chart.

Fix one original SU(2) step of shape L,J, write R=(J+3)L, and assume
its `Branches` contract. Let U and U' differ on one positive fine link.
For the original density `K_beta(U,V)=StepData.density beta U V`, set

```text
alpha=beta*kappa,   kappa=kernel.penalty>0,
K_* = 4(2J+15)^4.
```

For beta>0, the following comparison holds at every V:

```text
exp(-2alpha K_*) <= K_beta(U',V)/K_beta(U,V)
                 <= exp(2alpha K_*).                   (87)
```

This uses locality of the **tag sum**, not a comparison of individual
likelihoods whose supports can change.

To prove it, let A be the coarse frame sites whose patch reads the
changed fine link. Frame routes and branch tests lie inside their
radius-R patch. On the minimizing branch, uniqueness in `Branches`
makes the selected frame a function of those local data; on the other
branch the axial frame is explicit. Thus frames and frame masses
outside A are unchanged. Let D include every coarse edge incident to
A and every coarse edge whose connector segment reads the changed
link. Outside D, prediction, bond mass, and noise depend only on
unchanged fine data and site tags outside A.

Every edge of D has its origin within periodic sup-distance
`R+2L+2` of the changed positive-link base. The L-spaced grid contains
at most `2 ceil((R+2L+2)/L)+1<=2J+15` such origins per coordinate.
Including four edge directions gives `|D|<=K_*`. The extra margin
also covers incoming edges at affected frame sites and endpoint
conventions. It does not require counting distinct roll sequences.

Now fix all site tags outside A and all bond tags outside D. The
remaining inside tag weights sum to one: first sum each inside bond
tag using `predictorMass_sum`, then each inside site tag using
`frameMass_sum`. This remains true if a branch changes or some masses
vanish. For either input, every inside noise factor lies between

```text
l_alpha=exp(-alpha)/Z(alpha),
u_alpha=exp(alpha)/Z(alpha),
Z(alpha)=integral exp(alpha Re Q) dHaar(Q).
```

Consequently the inside weighted sum lies in
`[l_alpha^|D|,u_alpha^|D|]`. The outside weights and noise factors
are identical for U and U'. Summing their common nonnegative factors
proves (87), because `u_alpha/l_alpha=exp(2alpha)`. Positivity of
the noise and normalization of the tags make both kernels strictly
positive. No logarithmic derivative of a branch is used.

### Unrestricted finite blocks have a conditional variance bound

Use the exact forest coordinates from (78)--(82), and let nu_V be
the **full** bare-input posterior of its off-tree links given V.
Its unnormalized density against product probability Haar is

```text
w_V(q)=exp(-beta S(q)) K_beta(q,V).
```

Changing one free link changes only one fine link in this
representative. A fine link touches six plaquettes, each with price
in [0,2]. Thus `|S(q')-S(q)|<=12`. Combining this with (87) gives

```text
|log w_V(q')-log w_V(q)|<=B,
B=12beta+2alpha K_* = beta(12+2kappa K_*).               (88)
```

This is independent of the total volume, of V, and of the other
free links. The full posterior normalizer cancels in the ratio.
Internal site gauges were integrated using their exact Haar
factorization; they were not conditioned to identity.

For any set I of k free links, condition on all links outside I.
Replacing the k links one at a time proves that the ratio of any
two values of its conditional density is at most exp(kB). In
particular its normalized density is bounded below by exp(-kB)
relative to product Haar. The product round-SU2 Haar measure has
Poincare constant 1/3. The elementary density comparison therefore
proves the unrestricted conditional bound

```text
Var_(nu_V(.|q_(I^c)))(F)
 <= exp(kB)/3 E_(nu_V(.|q_(I^c))) sum_(e in I)|D_e F|^2.
                                                               (89)
```

For example, if m and M are the essential infimum and supremum
of the unnormalized conditional density, use the Haar mean as a
trial centering constant in the variance, apply Haar Poincare, and
then compare the gradient integral back to nu_V. The cost is
`M/m<=exp(kB)`, not an extra square of that ratio. The same
argument applies to measurable branch weights, using the weighted
Dirichlet form; smoothness of the conditional density is unnecessary.

For fixed k this is a whole-block estimate uniform in ambient
volume and arbitrary exterior data. It has an exponential beta
cost and does not establish a full-volume variance bound. In
particular, applying it to all free links makes k extensive.

A precise missing combination estimate, already at the single-link
level, is a period-uniform constant C_AT such that

```text
Var_(nu_V)(F)
 <= C_AT sum_e E_(nu_V)[Var(F | q_(e^c),V)].             (90)
```

If (90) held, (89) with k=1 would give full Poincare constant
`C_AT exp(B)/3`. The [uniform-seed argument](#the-full-original-bare-posterior-has-a-small-coupling-poincare-bound)
below now supplies C_AT in an explicit small-coupling regime, including
the forest representative. Its continuation through the coupling band
remains open. Conditional one-link estimates alone do not control
collective correlations.
The beta and shape dependence would then also need to survive the
RG and physical-time argument. For a retained input, (88) additionally
requires a local oscillation estimate for its **full input density**;
the bare Wilson estimate 12beta cannot be substituted for it.

### A fixed global chart becomes rare in the original bare posterior

The same normalized comparison shows why the local chart cannot
simply be treated as a high-probability event at all volumes.
Let 0<r<pi, and define the Haar mass of a geodesic SU2 ball by

```text
v_r=(r-sin(r)cos(r))/pi,    0<v_r<1.
```

For any prescribed center, (88) implies the following upper bound
on the conditional probability of its radius-r ball:

```text
nu_V(q_e in Ball_r | q_(e^c)) <= p_r,
p_r=exp(B)v_r/[1-v_r+exp(B)v_r] < 1,
eta_r=1-p_r=(1-v_r)/[1-v_r+exp(B)v_r] > 0.              (91)
```

Indeed, integrate the inequality `w(x)<=exp(B)w(y)` over x in
the ball and y outside it. This gives the odds bound
`P(ball)/P(outside)<=exp(B)v_r/(1-v_r)`, with the conditional
normalization retained. The center can depend on the fixed V but
is held fixed as q varies.

There are `n_free=(3L^4+1)M^4` off-tree links. For any fixed
product chart A_r requiring every such link to lie in a prescribed
radius-r ball, conditioning one coordinate at a time gives

```text
nu_V(A_r) <= p_r^n_free <= exp(-eta_r n_free).            (92)
```

The posterior coordinates need not be independent. The conditional
bound in (91) given all other coordinates also holds given any
previously exposed coordinates, by the tower property. The same
argument for N_bad, the number of links outside their balls, gives

```text
E_(nu_V) exp(-t N_bad)
 <=[1-eta_r(1-exp(-t))]^n_free,  t>=0,
nu_V(N_bad<=eta_r n_free/2)<=exp(-eta_r n_free/8).        (93)
```

For the last inequality choose t=log 2 and use
`(1-log 2)/2>1/8`. Equations (92)--(93) hold uniformly in V
and retain every original tag. At fixed shape and finite beta,
eta_r is positive and independent of period; hence the chart
probability tends to zero as M grows. The same conclusion holds
when beta varies in a fixed bounded interval. The constants are
conservative and need not give a useful numerical onset.

In particular this applies to the positive radius chosen for
(84). The local theorem remains valid, but its complement cannot
be declared negligible uniformly in volume. More generally, if
K fixed product charts of this radius cover posterior mass at
least c>0, the union bound forces

```text
K >= c p_r^(-n_free).
```

Thus a global atlas made of these charts must have exponentially
many members. A useful estimate would need to exploit local
structure and overlap, rather than paying for each global chart
separately. This does not prevent a local block decomposition.

### A single-chart return estimate must pay for its small probability

There is a quantitative limitation on another possible extension
of (84). Let D_nu(f) be the full free-link Dirichlet form, so
`D_nu(1)=0`, and write E_nu for expectation. Suppose a return-to-chart
inequality holds for **all** f:

```text
E_nu f^2 <= A D_nu(f)+B_return E_nu[1_(A_r) f^2].
```

Testing f=1 and using (92) necessarily gives

```text
B_return >= 1/nu_V(A_r) >= p_r^(-n_free).               (94)
```

This conclusion does not depend on how the proposed return estimate
is proved. For example, a reversible Lyapunov argument with
`-LW/W>=lambda-b 1_(A_r)` and its usual quadratic-form inequality
would give A=1/lambda and B_return=b/lambda; it must pay the same
cost. Such local-to-global arguments are developed in
[Cattiaux--Guillin's review](https://arxiv.org/abs/1001.1822).
Here (94) follows directly from constants and requires no classical
fine-field generator across the original branch boundaries.

If the local chart has conditional Poincare constant C_local,
center f at its chart mean and insert the local inequality into
the return estimate. The resulting full variance bound has
constant `A+B_return C_local`. Using the available
`C_local=2C_F/beta` from (84), this particular combination has a
volume-dependent certified constant. Neither the small-chart
Hessian argument nor the crude return estimate closes the desired
uniform bound.

Chart rarity itself is **not a counterexample to Poincare or to a
mass gap**. Product SU2 Haar has Poincare constant 1/3 at every
number of links, while the probability of the same product chart
is `v_r^n_free`, which tends to zero. What remains to prove for
the actual posterior is control of collective conditional variance
such as (90), or a local decomposition and communication estimate
that avoids a single rare global return set. This work supplies
neither that estimate nor the physical heat contraction.

The [diagnostic](../../scripts/probe_yang_mills_chart_coverage.py)
and [record](../../data/yang_mills_chart_coverage_diagnostic.json)
check 16 tag-graph ratios with changing zero masses, 12 sharp
noise-channel comparisons, nine original route-footprint bounds,
18 dependent-coordinate coverage examples, and 18 Haar-chart cases.
The finite tag graphs and spin systems are explicitly comparison
models. They test the factorization and probability arguments,
not the actual evolving measure. The actual-kernel and posterior
conclusions are the analytic proofs (87)--(94). No new Lean
verification, full conditional Poincare inequality, or mass gap
is claimed.

### A band-crossing margin must control the full effective action

The pinned `YM/RG/History.lean` distinguishes the reference scale
convention from the direction of an individual blocking map:

```text
hatBeta(m) = bar + slopeConstant * schedule.scale(m),
op(m,p) : configurations at level m+1 -> configurations at level m,
Selected.starts : the input at level N is bare,
Selected.reaches : beta(N,p,0) = bar.
```

`Fits.delayed` requires `hatBeta(m)>1`, including at m=0. The
selected history therefore stops at the prescribed reference coupling;
it does not assert a continuation to a strong-coupling criterion below
that scale. The drift estimate in `Transfer` belongs to that history.
An O(beta) count of blocking steps presupposes control of the drift
and block lengths over the interval being traversed. It cannot be
extrapolated through an uncontrolled coupling band. Also gamma below
is an influence bound, not the Wilson inverse coupling itself.

Here is a precise sufficient target at a proposed coarser exit scale.
For a finite product of compact link spaces let the full positive
density be proportional to `exp(-A_eff)`, and split
`A_eff=A_ref+R`. Every generated path, flag, and activity contribution
is included in R unless explicitly included in A_ref. For distinct
links i,j define the mixed rectangle oscillation by

```text
delta_ij B = sup |B(u,v,z)-B(u',v,z)-B(u,v',z)+B(u',v',z)|,
delta_ii B = 0.                                         (95)
```

Here u,u' vary link i, v,v' vary link j, and z is an arbitrary
common exterior. The supremum is over the whole product space.
It does not assume a gauge-fixing chamber or differentiability.
Let c_ij be the largest total-variation change in the conditional
law of link i when only exterior link j changes. With total
variation normalized to lie in [0,1],

```text
c_ij <= tanh(delta_ij A_eff / 4)
     <= tanh(delta_ij A_ref / 4) + delta_ij R / 4.        (96)
```

For completeness, if a probability law is tilted by a positive
likelihood u in [a,b] and z=E u, convexity of `(u-z)_+` gives
`TV <= (b-z)(z-a)/(z(b-a))`. Maximizing over z gives
`(sqrt(b)-sqrt(a))/(sqrt(b)+sqrt(a))`. The oscillation of log u
is at most the rectangle (95); this proves the first line of
(96). The second uses the triangle inequality for rectangles
and the 1-Lipschitz bound for tanh. The two-point likelihood
with z=sqrt(ab) attains the first estimate. The repository's
existing `FiniteFactorInfluence.localInfluence_of_mixed` proves
the weaker linear bound `delta_ij A_eff/4`; the tanh refinement
here is a written proof, not a new Lean endpoint.

Generated interactions need not have a fixed finite range. To obtain
exponential decay in separation, choose a metric d on the coarse
links and a fixed s>0, and define

```text
gamma_s = sup_i sum_(j!=i) exp(s d(i,j)) tanh(delta_ij A_ref/4),
epsilon_s = (1/4) sup_i sum_(j!=i) exp(s d(i,j)) delta_ij R.

gamma_s + epsilon_s < 1                                (97)
```

uniformly in volume, boundary conditions, and the cutoff parameters
under consideration. This is an explicit sufficient Dobrushin
criterion. Indeed, dominate c by the nonnegative matrix on the
second line of (96), call it C, and put q=gamma_s+epsilon_s.
The weighted row norm is submultiplicative by the triangle
inequality for d. Thus

```text
[(I-C)^(-1)]_ij = [sum_(n>=0) C^n]_ij
               <= exp(-s d(i,j))/(1-q).                 (98)
```

The usual conditional comparison theorem then yields, for bounded
local observables F,G with coordinate oscillations osc_i,

```text
|Cov(F,G)| <= (1/4) sum_ij osc_i(F) [(I-C)^(-1)]_ij osc_j(G).
```

One obtains the covariance estimate by comparing the measure with
its tilt `exp(tG)`: the conditional bias at i is at most
`tanh(|t| osc_i(G)/4)`, then differentiate at t=0. See the
[comparison theorem of Rebeschini--van Handel](https://arxiv.org/abs/1308.4117)
for the conditional comparison framework, including block variants.
An unweighted row bound alone does not establish a uniform
exponential spatial rate for arbitrary long-range interactions.

The proposed expression `epsilon_RG < (1-gamma)(1-gamma^m)`
has a different, conditional meaning. For 0<=gamma<1 and integer
m>=1, it implies q_actual<1 **if one has first proved**, in a
specified common norm,

```text
q_actual <= gamma^m + epsilon_RG/(1-gamma).              (99)
```

The algebra does not prove (99). For comparison, a per-step error
recurrence `e_(k+1)<=gamma e_k+epsilon`, e_0=0, gives
`e_m<=epsilon(1-gamma^m)/(1-gamma)`. If
`q_actual<=gamma^m+e_m`, its sufficient threshold is instead
`epsilon<1-gamma`. Error normalizations cannot be interchanged.
Nor does Markov nonexpansiveness in the sup norm automatically
give nonexpansiveness in a coordinate-oscillation norm.

Even (97), if established, is a statement about the exit-scale
Gibbs law. Transferring its decay to the constructed continuum
fields and physical time, with a positive rate in physical units
and adequate control of observable normalization, remains necessary.
An auxiliary Gibbs update is not the physical heat semigroup.
This is a sufficient route-specific bottleneck, not a proved
equivalence to every obligation in the
[Clay problem statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

### The full residual has an exact posterior-covariance target

Use the actual original SU2 step and all-tag law (55), with
`alpha=beta_input*kernel.penalty`, and set `A_eff=-log rho`.
For distinct coarse links i,j and unit left tangent directions
h,k, the product likelihood has no cross-link second log
derivative. Differentiating its integral therefore gives exactly

```text
D_(i,h) D_(j,k) log rho(V)
  = Cov_(pi_V)(<s_i,h>,<s_j,k>),
s_i = -alpha Im(V_i Q_i^(-1)).                          (100)
```

This holds for the actual input law, including branch-dependent
tag masses. At each finite volume, bounded output derivatives of
the strictly positive smooth noise justify differentiation under
the integral. No derivative of the fine-field frame selection is
taken. Thus fine-field chamber boundaries do not, by themselves,
make the coarse output density singular. They can still prevent
the uniform estimates on the posterior covariance that are needed.

If A_ref is C2 on the full product, define

```text
B_ij(V)[h,k] = Cov_(pi_V)(<s_i,h>,<s_j,k>)
              + D_(i,h) D_(j,k) A_ref(V),  i!=j.
```

Since `R=-log rho-A_ref`, its cross Hessian is `-B_ij`.
Join the two values of each changed link by shortest SU2
geodesics, each of length at most pi in the round metric.
Integrating the cross derivative over their rectangle proves

```text
delta_ij R <= pi^2 sup_V ||B_ij(V)||_op.

epsilon_s <= (pi^2/4) sup_i sum_(j!=i)
               exp(s d(i,j)) sup_V ||B_ij(V)||_op.       (101)
```

The supremum includes all coarse fields and all exteriors.
It is not the averaged Fisher bound (58). The required estimate
is smallness and spatial summability of the **residual** covariance
after the reference interaction has been accounted for. A bound
on a regular-activity term alone leaves the other terms in (101).
For a nonsmooth split, the finite-difference criterion (95)
remains available without (101).

No bound placing (101) below `1-gamma_s` is established here for
the selected RG trajectory across the intermediate-coupling band.
This makes the missing estimate explicit without assuming
perturbative Gaussian dominance at that band.

### Independent original noise cannot force clustering for every input

There is an exact gauge-invariant comparison which rules out
closing (97) using only the positive original noise and a small
noise parameter. It is **not** the actual selected input law.
On a four-dimensional lattice take the prediction law

```text
eta = (1/2) product-link-Haar + (1/2) pure-gauge-Haar,
Q_(x,y)=g_x g_y^(-1) in the second component,
g_x independent Haar.
```

Both components, and their mixture, are gauge and translation
invariant. Apply precisely the original independent central
noise from (55): `V_e=R_e Q_e`, with one-link density
`Z(alpha)^(-1) exp(alpha Re R_e)`, for any fixed alpha>0.
Write `a=I_2(alpha)/I_1(alpha)>0`, so `E R_e=a*1`.
For plaquette p let `w_p=Re holonomy_p(V)`. Multilinearity of
the quaternion product and independence of the link noises imply

```text
E[w_p | Q] = a^4 Re holonomy_p(Q).
```

For two edge-disjoint plaquettes p,q, the noise factors in the
two observables are disjoint. The Haar prediction component
produces product Haar output, so both means and the product
expectation vanish. In the pure-gauge component every predicted
plaquette is one, giving means a^4 and product expectation a^8.
Consequently the mixture satisfies exactly

```text
E w_p = E w_q = a^4/2,
Cov(w_p,w_q) = a^8/4 > 0,                              (102)
```

independently of their separation. At each finite volume the
output density is strictly positive and smooth, and the example
also defines a consistent infinite-lattice measure. Arbitrarily
small positive alpha makes (102) small but does not make it
decay with distance. Hence no fixed positive s and uniform
q<1 as in (97) can hold for every input to this noise channel.
For p,q the bound from (98) would be at most
`16 exp(-s d(p,q))/(1-q)`, contradicting (102) at large separation.

This is a persistent correlation of gauge-invariant observables,
not a raw gauge-direction artifact. It does not show that the
selected Yang--Mills law has this mixture or has no gap. It shows
why control of its full generated interaction or conditional
law is indispensable: noise smoothness and scalar coupling
bookkeeping alone cannot discharge the band-crossing margin.

The [diagnostic](../../scripts/probe_yang_mills_band_margin.py)
and [record](../../data/yang_mills_band_margin_diagnostic.json)
independently compare finite-mixture cross derivatives with score
covariances, check the sharp total-variation constant, and integrate
plaquette moments with a cubature exact for those moments. Those
comparisons do not sample the selected trajectory, certify (97),
or constitute new Lean verification. The requested physical
exponential heat bound and mass gap remain unproved.

### The original tag law factors over fallback components

Fix one original step, a fine configuration U, and a coarse observation
V. Keep every original site tag t_x and bond tag r_e. Let
`B(U)={x : not usesMin(U at x)}` be the fallback sites. Summing bond
tags first gives exactly

```text
psi_e(t_x,t_y;U,V_e)
 = sum_r predictorMass(Y_e(t_x,t_y),r)
         k_alpha(V_e | predict(Y_e(t_x,t_y),r)),

K(U,V) = sum_t product_x frameMass_x(t_x)
                  product_e psi_e(t_x,t_y;U,V_e).       (103)
```

Here e joins x to y and k_alpha is the normalized one-link original
noise in (55). On a minimizing site the frame is the same selected
frame for every tag; its unused tag masses sum to one. Therefore
psi_e depends only on the tags of endpoints in B(U). No assumption
that the bond predictor uses its best branch is needed.

Take connected components C of B(U) in the undirected coarse
nearest-neighbor graph. Let E(C) contain the edges with at least
one endpoint in C, and let E_0 contain edges with neither endpoint
in B(U). The E(C) are disjoint: an edge between two fallback sites
would place them in the same component. Equation (103) factors as

```text
K(U,V) = product_(e in E_0) psi_e
          * product_C Z_C(U,V),
Z_C = sum_(t_C) product_(x in C) frameMass_x(t_x)
                  product_(e in E(C)) psi_e.            (104)
```

Thus the site-tag posterior given U,V factors over components.
Bond tags are independent conditional on the site tags; each belongs
to its endpoint component, or to a separate single-edge factor in
E_0. Zero frame or bond masses cause no problem: the nonempty
supports are the original supports, and noise factors are positive.
This is factorization at fixed U, not independence of the fine field.

Use the full posterior pi_V from (55), its fine-field marginal nu_V,
and the original noise score s_e from (100). Put
`m_e(U,V)=E[s_e | U,V]`, and for distinct coarse edges define
`e ~_U f` to mean that their endpoint sets meet the same fallback
component. For all unit tangent directions h,k, (104) and
`|<s_e,h>|<=alpha` imply

```text
Cov(s_e,s_f | U,V) = 0                    if not e ~_U f,
||Cov(s_e,s_f | U,V)||_op <= alpha^2 1_(e ~_U f).

Cov_(pi_V)(s_e,s_f)
 = E_(nu_V) Cov(s_e,s_f | U,V)
   + Cov_(nu_V)(m_e,m_f).                              (105)
```

For example, when neither endpoint of e is fallback, its bond tag
may still fluctuate, but it is independent of all other edge scores
at fixed U,V. The first term of (105) then vanishes for f!=e.
The second term need not vanish even when all frames are minimizing.

### Two sufficient estimates for the tag covariance contribution

There is a uniform bound at small noise parameter that does not
require rare fallback sites. Fix U,V and restrict each site tag
to its positive-mass support. Each psi_e lies in
`[exp(-alpha)/Z(alpha),exp(alpha)/Z(alpha)]`. Its logarithm has
range at most 2alpha and mixed two-site rectangle at most 4alpha.
The sharp tilt bound (96) therefore bounds the influence along
one neighboring pair of active site tags by `tanh(alpha)`.

On a coarse four-dimensional torus of side at least three each
site has eight neighbors. With graph distance d on sites, the
weighted influence matrix satisfies

```text
q_tag(s) = 8 exp(s) tanh(alpha) < 1.                   (106)
```

Let d_E be the graph distance between coarse edges, where edges
sharing a vertex are adjacent. After conditioning on site tags,
the mean of the score at e depends only on its active endpoint
tags and has coordinate oscillation at most 2alpha. Applying the
conditional comparison estimate from (98) to these means gives

```text
sup_e sum_(f!=e) exp(s d_E(e,f))
    ||Cov(s_e,s_f | U,V)||_op
 <= 16 alpha^2 exp(s)/(1-q_tag(s)).                    (107)
```

To check the constant, the covariance bound is alpha^2 times
the sum of the tag resolvent entries over endpoint pairs. Each
edge has at most two active endpoints, each target site is incident
to eight edges, and `d_E(e,f)<=d(x,y)+1` for endpoints x,y.
The weighted row sum of the resolvent is at most `1/(1-q_tag)`.
The estimate survives averaging over nu_V and holds for any input
law. Only the **first** term of (105) is bounded this way.
Condition (106) concerns `alpha=kappa*beta_input`, not just the
effective Wilson coefficient; it is not asserted along the RG history.

A second bound is possible at arbitrary alpha if the actual
posterior has a suitable fallback-path estimate. Suppose that,
uniformly in V, every self-avoiding coarse site path with n edges
satisfies

```text
nu_V(all its n+1 sites are fallback) <= p^(n+1).        (108)
```

For `7 p exp(s)<1`, (105) and a path union bound give

```text
sup_e sum_(f!=e) exp(s d_E(e,f))
    ||E_(nu_V) Cov(s_e,s_f | U,V)||_op
 <= 16 alpha^2 p exp(s) * (1+p exp(s))/(1-7p exp(s)).   (109)
```

Indeed there are at most `8*7^(n-1)` self-avoiding paths of
positive length n from a prescribed site. Sum those paths from
the two endpoints of e, and charge at most eight target edges at
the last vertex. The path of length zero contributes separately.
The resulting geometric series is
`16 alpha^2 exp(s)[p+8p^2 exp(s)/(1-7p exp(s))]`.
No independence of fallback indicators is assumed.

The earlier Wilson chessboard estimate supplies a bound of the
form (108) for the **unconditioned bare Wilson input**, at its
very large fixed-shape coupling threshold. Since averaging the
posterior over the actual output recovers that input, it also
controls the corresponding observation-averaged connectivity.
It does not give (108) uniformly in V or for a retained input.

For the residual in (101), write

```text
B_ef(V) = T_ef(V) + F_ef(V),
T_ef = E_(nu_V) Cov(s_e,s_f | U,V),
F_ef = Cov_(nu_V)(m_e,m_f) + D_e D_f A_ref(V).           (110)
```

Either (107) or (109) supplies a budget for T when its stated
hypothesis holds. The spatially weighted, all-observation bound
for F is a separate missing estimate. Removing this term would
incorrectly replace the covariance of a mixture by its average
conditional covariance.

### Larger blocking factors make minimizing patches rare at bounded coupling

There is a limitation on trying to obtain (108) by enlarging
blocks with the original branch test. This next result concerns
the **actual bare Wilson posterior**, every coarse observation,
and all original tags. Fix a kernel satisfying Branches and a
frame cutoff `0<gamma=frame_cut<1`. The compatible cutoffs described
earlier satisfy this restriction. Fix J>=4 and kappa>0, while
allowing odd L>=3 and sufficiently large compatible tori to vary.
Set R=(J+3)L and take the fine radius-R patch Omega about one
coarse site x; its free variables here are all fine links with
both endpoints in that patch, without gauge fixing.

First, `usesMin` implies that every elementary plaquette wholly
inside Omega has chord strictly smaller than 2gamma. To prove it,
fix one of the axial reference frames h in its definition. For
opposite corners u,v of a plaquette, the two coordinate orders
give transports A=h(u) P_1 h(v)^(-1) and
B=h(u) P_2 h(v)^(-1), each of chord less than gamma.
The product AB^(-1) is conjugate to the plaquette holonomy.
Chord subadditivity and conjugation invariance give the claim.

Choose R^4 plaquettes of one fixed orientation, with bases
`(-R+2r_1,...,-R+2r_4)`, `0<=r_i<R`. They are edge-disjoint
and lie in Omega. Under the Wilson law, conditioned on all other
fine links, one link has log-density oscillation at most 12beta:
it meets six plaquettes, each with price in [0,2]. Varying one
edge of a selected plaquette maps Haar to Haar on its holonomy.
Consequently its conditional probability of chord at least
2gamma is bounded below by

```text
eta = exp(-12beta) h_gamma > 0,
h_gamma = 1-(theta-sin(theta)cos(theta))/pi,
theta = 2 arcsin(gamma).                               (111)
```

Here h_gamma is the exact normalized SU2 Haar tail. Each other
selected plaquette event is measurable without that one link.
Successive conditional expectations, rather than independence,
therefore prove, for every fixed exterior xi,

```text
P_Wilson(usesMin at x | U_(Omega^c)=xi)
 <= (1-eta)^(R^4).                                    (112)
```

To transfer this to the posterior, use a whole-patch version of
the original tag-sum comparison (87). If U,U' agree outside
Omega, affected frame patches have centers within distance 2R
up to endpoint conventions; include all their incident coarse
edges and every connector that directly reads a changed link.
Their origins lie within periodic sup-distance `2R+2L+2` of x.
The number of affected coarse edges is bounded conservatively by

```text
K_Omega = 4(4J+23)^4,
exp(-2alpha K_Omega) <= K(U',V)/K(U,V)
                     <= exp(2alpha K_Omega).           (113)
```

As in (87), fix the unaffected site and bond tags, sum the
affected bond masses first and then the affected site masses.
The inside tag mass is one even when branches or supports change.
Only the affected noise factors cost a ratio exp(2alpha) each.
Uniqueness on the minimizing branch guarantees locality of the
selected frame; the fallback frames are explicit local routes.
Crucially K_Omega is independent of L at fixed J: changing a
whole fine patch affects only this many coarse noise factors.

The posterior given xi,V is the conditional Wilson law tilted
by K(U,V). Equations (112)--(113) prove the uniform bound

```text
nu_V(usesMin at x | U_(Omega^c)=xi)
 <= min{1, exp(2alpha K_Omega) (1-eta)^(R^4)}.           (114)
```

For fixed J,kappa,gamma and beta in a bounded positive interval,
eta has a positive uniform lower bound and alpha has a uniform
upper bound. Thus as the odd blocking factor L tends to infinity,
the right side of (114) tends to zero, uniformly in V, xi, and
the ambient compatible volume. This also holds without conditioning
on xi. Hence any p satisfying (108), including its single-site
case n=0, must tend to one in this family. The sufficient dilute
path condition `7 p exp(s)<1` cannot hold uniformly there.

This does not establish percolation, slow tag mixing, or absence
of a physical mass gap. Even many fallback sites may have weak
tag interactions, as (106) illustrates. It rules out obtaining
the needed dilute-fallback estimate merely by increasing L at
bounded coupling with this unchanged branch definition. It also
does not claim that the selected UV calendar realizes this family:
that calendar couples its geometry to a growing beta. Its
intermediate-coupling continuation remains to be constructed.

The [tag and patch diagnostic](../../scripts/probe_yang_mills_tag_clusters.py)
and [record](../../data/yang_mills_tag_clusters_diagnostic.json)
check finite tag-factor graphs and scalar score covariances, the two-route plaquette identity,
affected-edge counting, and Haar-tail constants. The finite graphs
are comparisons; the actual-law assertions (103)--(114) are the
written arguments above. No new Lean verification, retained-law
bound for F, or physical heat gap is claimed.

### Uniform seeds give an exact bounded-interaction representation

The fine-field term in (110) can be controlled in a sufficiently
small-coupling regime by treating fine links and the auxiliary
random choices together. This avoids taking logarithms of frame
masses that can vanish when branches change.

Choose fixed enumerations of the finite site-tag and bond-tag sets.
For a probability vector w, let T(w,u), `0<=u<1`, select the
interval of its cumulative sums containing u. Its distribution
under uniform u is exactly w; zero weights correspond to empty
intervals. The map is measurable when w is measurable. Introduce
independent uniform variables z_x at coarse sites and z_e at
coarse bonds, and set

```text
t_x = T(frameMass_x(U), z_x),
r_e = T(predictorMass(Y_e(U,t_x,t_y)), z_e),
Q_e(U,z) = predict(Y_e(U,t_x,t_y), r_e).                 (115)
```

The upstream measurability and mass-sum lemmas justify (115),
including unused tags and changing supports. The original prediction
law is exactly the push-forward of these independent uniforms.
Conditional on a coarse observation V, the joint law of U,z for
a bare Wilson input has density, against product fine-link Haar
and product uniform measure, proportional to

```text
exp[-beta sum_p price(H_p(U))
     +alpha sum_e Re(V_e Q_e(U,z)^(-1))],
alpha=kappa*beta.                                      (116)
```

Integrating z gives exactly `exp(-beta S(U)) K_beta(U,V)`
up to a constant independent of U. Its fine marginal is the
original full posterior nu_V. Pushing z to the tags recovers
pi_V and all its score moments. No approximation or truncation
of the tag law is involved. Formula (116) has a fixed product
reference measure and bounded measurable factors. It need not
be differentiable in U or z.

Here are conservative support counts for the original shape.
Let `R=(J+3)L`, and define

```text
K = 4(2J+15)^4,
M = 4(2R+2L+3)^4 + 3,
r = J+5.                                               (117)
```

Each noise factor uses its two endpoint site uniforms, its own
bond uniform, and fine links whose bases lie within sup-distance
`R+L+1` of its coarse origin. Its declared support therefore has
at most M coordinates. The frame-mass selectors read their local
radius-R patches; the connector reads those patches and the
length-L segment. Uniqueness on the minimizing branch supplies
locality of the selected frame, as in (87).

Each fine link belongs to at most K of these declared noise
supports. This follows by counting L-spaced origins in the
`R+L+1` envelope, with four output directions; (117) leaves
extra endpoint margin. A site uniform belongs to eight noise
factors, a bond uniform to one, and K>=8. These counts are
independent of the ambient compatible torus volume.

Using the same seed values for two fine configurations also
reproves the kernel ratio (87): a one-link change alters at
most K noise exponents, by at most 2alpha each. Integrating
the resulting pointwise ratio over the unchanged uniform seeds
retains the bound, including across changing tag supports.

For coordinates a!=b of the enlarged product define the fixed,
nonnegative symmetric matrix

```text
C_ab = beta * #{Wilson plaquettes whose supports contain a,b}
       +alpha * #{declared noise supports containing a,b},
C_aa = 0.                                              (118)
```

This dominates the conditional total-variation influence at
every V. A Wilson factor has oscillation at most 2beta, so its
mixed rectangle is at most 4beta; a noise factor similarly costs
at most 4alpha. The quarter-rectangle bound (96) then gives
(118). This is valid for the bounded measurable inverse-CDF
factors, with no derivative across a branch boundary.

In coarse lattice units, anchor a fine link at its fine base
divided by L, a site uniform at its coarse site, and a bond
uniform at its coarse origin. Let d be periodic sup-distance
between anchors. Distinct coordinate types can share an anchor;
only the triangle inequality is needed for the weighted norm.
Coordinates in a Wilson factor have anchor separation at most
1/L, and coordinates in a noise factor at most 2r. Consequently

```text
sup_a sum_b exp(s d(a,b)) C_ab <= q_s,
q_s = 18 beta exp(s/L) + alpha K(M-1) exp(2sr).          (119)
```

The Wilson coefficient is six incident plaquettes times three
other links. The noise coefficient uses the two support counts
in (117). The estimate also holds after fixing any predetermined
set of fine links: deleting coordinates only decreases these
budgets. No assertion that q_s<1 holds along the selected history
has been made.

### The full original bare posterior has a small-coupling Poincare bound

Suppose `q_0=18beta+alpha K(M-1)<1`. Then the full fine-field
posterior, uniformly in V and the ambient volume, satisfies

```text
Var_(nu_V)(F)
 <= 1/(1-q_0) sum_a E_(nu_V) Var(F | all other fine links,V),

Var_(nu_V)(F)
 <= exp(12beta+2alpha K)/[3(1-q_0)]
      * E_(nu_V) sum_a |D_a F|^2.                     (120)
```

The first inequality holds for square-integrable F; the second
for smooth fine-link functions, and by closure on its Dirichlet
form domain. Both are for the unrestricted posterior. They also
apply to its exact forest representative from (90), by fixing
the forest links in (116); there D_a differentiates a remaining
free-link coordinate. There is no conditioning to a small
chart or to a chosen branch.

Here is a proof of the variance step that accommodates measurable
seed factors. For a finite product Gibbs law with influence row
sum at most q<1, let N be its number of coordinates and P the
average of the N single-coordinate conditional-expectation
operators. These are orthogonal projections on L2; P is positive,
self-adjoint, and stationary. If osc_a is coordinate oscillation,
conditional coupling and telescoping give for bounded f

```text
sum_a osc_a(P f) <= [1-(1-q)/N] sum_a osc_a(f).
```

Iteration and stationarity bound the centered correlations by
an f-dependent constant times `[1-(1-q)/N]^n`. The spectral
theorem for positive P then excludes spectrum above that rate
on the centered subspace: any positive spectral weight above
it would contradict the moment bound. Bounded functions are
dense in L2. Hence

```text
(1-q) Var(f) <= sum_a E Var(f | all other coordinates).
```

This is the measurable finite-product version of the oscillation
and moment argument used in the existing auxiliary-update modules;
their continuity hypotheses are not silently applied to (115).
For f=F(U), the conditional variance of every seed coordinate is
zero. Averaging the remaining variances over the seeds gives at
most the fine-marginal conditional variances, by total variance.
Apply this with q=q_0 to prove the first line of (120).

For the second line, changing one fine link changes the Wilson
action by at most 12beta and the original summed-kernel log
density by at most 2alpha K, using (87). Each one-link conditional
law therefore has Poincare constant at most
`exp(12beta+2alpha K)/3`, by comparison with round SU2 Haar.
Insert this conditional inequality in the first line of (120).
This supplies a full conditional bound in this explicit regime;
it does not continue that bound into intermediate coupling.

### The same representation controls full coarse-score covariance at strong coupling

Fix s>0 with q_s<1. Write `D=(I-C)^(-1)`. The weighted row bound
from (119) gives `sup_a sum_b exp(s d(a,b)) D_ab<=1/(1-q_s)`.
The fixed matrix C is independent of U,z,V. The
[finite-product comparison theorem](https://arxiv.org/html/1308.4117#S2.SS3)
therefore applies uniformly to (116), including its measurable
factors. For a noise score s_e, every coordinate oscillation is
at most 2alpha and vanishes outside its declared support S_e.
For unit tangent directions h,k this proves

```text
|Cov_(pi_V)(<s_e,h>,<s_f,k>)|
 <= alpha^2 sum_(a in S_e,b in S_f) D_ab.               (121)
```

This bounds the **whole** covariance in (105), including the
fine-field term. Let d_c(e,f) be the periodic sup-distance
between the coarse origins. For a in S_e and b in S_f,
`d_c(e,f)<=2r+d(a,b)`. Each enlarged coordinate b belongs to at
most K noise supports, and each S_e has size at most M. Thus

```text
sup_e sum_(f!=e) exp(s d_c(e,f))
    sup_V ||Cov_(pi_V)(s_e,s_f)||_op
 <= alpha^2 exp(2sr) M K/(1-q_s).                     (122)
```

The supremum in V can be taken before summation because (121)
uses the same dominating matrix D for every observation. An
observation-averaged estimate would not justify this step.

Now take A_ref=0 in (101). Equations (100)--(101) and (122)
give an actual weighted Dobrushin bound for the coarse output
law rho, provided

```text
Lambda_s = (pi^2/4) alpha^2 exp(2sr) M K/(1-q_s) < 1.   (123)
```

In that regime its bounded local observables satisfy

```text
|Cov_rho(F,G)|
 <= exp(-s dist(supp F,supp G))/[4(1-Lambda_s)]
      * (sum_e osc_e(F)) (sum_f osc_f(G)).              (124)
```

Distance in (124) is the minimum coarse-origin distance. The
bound is uniform in compatible volume. It follows from the
coarse conditional comparison and weighted resolvent, not from
identifying an auxiliary update with physical imaginary time.

The parameter region is nonempty for every fixed shape and
kernel. For example put

```text
A_s = 18 exp(s/L) + kappa K(M-1) exp(2sr),
beta_* = min{1/(2A_s), 1/[2pi kappa exp(sr) sqrt(M K)]}.
```

For `0<beta<=beta_*`, q_s<=1/2 and Lambda_s<=1/8.
The constants are deliberately conservative and the resulting
interval can be extremely small. In particular (119) has
q_0>=18beta, so this certificate cannot cover beta>=1/18,
let alone the construction's reference coupling greater than
one. Failure of this upper-bound criterion says nothing by
itself about the actual gap outside its certified interval.

For a retained input the Wilson contribution could be replaced
by a proved weighted mixed-oscillation matrix of its **full**
input action. No such small matrix has been supplied through
the coupling band. Equations (120) and (124) establish an
actual strong-coupling endpoint for the original noisy step;
they do not prove the requested continuum physical heat bound.

The [seed-representation diagnostic](../../scripts/probe_yang_mills_seed_posterior.py)
and [record](../../data/yang_mills_seed_posterior_diagnostic.json)
compare explicit tag sums with exact finite uniform-seed sums,
including changing zero masses. They also check conditional
influences, full heat-bath spectra, marginal variance constants,
and the score-covariance comparison in finite models. The models
are comparisons, not discretized certificates for the original
continuous measure. The actual-step conclusions are the written
proofs above; no new Lean verification or physical mass gap is
claimed.

### A derivative margin can absorb a curl error

Nonzero mixed coefficients do not rule out every covariance iteration.
The flat linear estimate contains a negative derivative term, and the
quadratic **frame** correction is exactly a coarse curl. That suggests
a different sufficient condition which does not require third-moment
cancellation for this part.

Let `D` be the coarse curl and let centered random fields `F` on faces
and `B` on bonds satisfy the **joint operator** bounds

```text
Cov(F) <= (K/beta) I-(a/beta) D D*,
Cov(B) <= (M/beta^2) I,                   a,K,M>0.
```

No independence between `F` and `B` is assumed. For a face test `h`,
put `x=||h||`, `y=||D* h||`. Covariance Cauchy--Schwarz gives

```text
Var(<h,F+D B>)
 <= K x^2/beta-(a/beta-M/beta^2)y^2
                       +2 sqrt(KM) x y/beta^(3/2).
```

Completing the square in `y` proves, for `beta>=2M/a`,

```text
Cov(F+D B) <= [K/beta+2KM/(a beta^2)] I.
```

Thus a derivative on the error can convert a generic mixed correlation
into a covariance cost of order `beta^-2`. The hypotheses here are
operator bounds for all joint sources, not single-bond second moments.
The available frame identity supplies the curl structure, but the
required volume-uniform joint bound for its bond field under the actual
law has not been proved. The complete raw remainder is not asserted
to be a curl, and nonlinear higher orders are not covered. The constant
`2KM/a` must also fit the actual coupling-decrement budget; mere finiteness
does not check that requirement. This is a covariance argument, not an
exponential-moment estimate. It supplies an
alternative target alongside a signed Wilson mixed-moment estimate;
neither route yet gives the mass gap.

The joint bond bound is now available for the specified massless Gaussian
comparison, with a constant uniform in block length and volume. The
[bond covariance argument below](#a-joint-gaussian-bond-bound-and-a-conditional-transfer)
also gives a sufficient weighted Poincare hypothesis for transferring it
to a centered non-Gaussian input law. That hypothesis has not been
established for the actual gauge-fixed Wilson or evolved law.

A possible way to improve the geometric cost is to seek a stronger
reference gauge. The primary abstracts of
[Uhlenbeck's small-curvature gauge theorem](https://link.springer.com/article/10.1007/BF01947069),
[Bałaban's lattice gauge-fixing paper](https://link.springer.com/article/10.1007/BF01466594),
and [his averaging paper](https://link.springer.com/article/10.1007/BF01211042)
confirm relevant gauge and regularity results, but are not a verification
of the needed lattice estimate for this predictor. No theorem from these
papers has been imported into the argument. The next substantive target
is a sharper remainder or joint source estimate whose admissible
exponential coefficient survives growing patches and repeated blocking.

### Quadratic frame correction as a coarse curl

At fixed finite geometry, the predictor can be expanded more precisely
without estimating the second derivative of the selected frames. The
following Taylor application is analytic; its coefficient algebra is
isolated in [PredictionQuadraticJet](PredictionQuadraticJet.lean).
Take fine links `U_e(t)=exp(t A_e)`, with `A_e` imaginary quaternions,
and fixed positive frame and predictor cutoffs. Near the flat field the
original minimizing and best branches apply. The local smoothness
argument above supplies the selected frame expansion on this open region.
All second coefficients below multiply `t^2`; they are half of the
corresponding second derivatives.

Let `a_X(x,z,k)` be the oriented sum of `A` along the original patch
route from `x` to `z` in order `k`, and put

```text
phi_X(x) = average_(z,k) a_X(x,z,k),
xi_X(x) = phi_X(0)-phi_X(x).
```

The average here is uniform over patch points and all original path
orders, not the roll law. Route reversal makes the averaged route sum
antisymmetric. The quadratic frame score is
`(1/2) average |xi_X(x)+a_X(x,z,k)-xi_X(z)|^2`.
Its stationarity equation reads `xi_X(x)-average(xi_X)=-phi_X(x)`;
the pin at zero gives the displayed exact first frame coefficient.

For one oriented coarse face, let `s_e(y)` be its fine segment sum
and set `zeta_e(y)=xi_source(y)+s_e(y)-xi_target(y)` on each positive
bond. Write its four oriented coefficients as
`x=(zeta_1,zeta_2,-zeta_3,-zeta_4)`. With the original roll weights `w`,

```text
f_y = sum_i x_i(y) = linear circulation of the fine L-by-L rectangle,
mu_i = E_w x_i,                     fbar = E_w f,
CovCross_w(x_i,x_j) = E_w[(x_i-mu_i) cross (x_j-mu_j)].
```

For an ordered boundary with signed link generators `a_1,...,a_n`,
its imaginary second coefficient is
`B=sum_(r<s) a_r cross a_s`. Denote this by `B_rect(y)` for the
rectangle and by `B_fine(p)` for a fine plaquette. Exact cancellation
of internal frames gives the shared-sample loop
`h_root(y,t) H_rect(y,t) h_root(y,t)^(-1)`. Its quadratic imaginary
coefficient is `B_rect(y)+2 xi_root(y) cross f_y`. The unknown second
frame coefficients disappear, because the unperturbed loop is one.

Normalizing a connector mean adds `(1/2) Var_w(zeta_e)` to its real
quadratic coefficient. The difference between averaging a product and
multiplying its averages is the sum of six pair covariances. Consequently
the actual predicted plaquette has the expansion

```text
H_pred(t) = 1 + t (0,fbar) + t^2 H2 + O(t^3),
Re H2 = -(1/2)|fbar|^2,
Im H2 = E_w[B_rect+2 xi_root cross f]
          - sum_(i<j) CovCross_w(x_i,x_j).
```

In particular the quadratic coefficient of
`H_pred-1-(0,T Im H_fine)` is

```text
R2 = ( -(1/2)|fbar|^2,
        E_w[B_rect-sum_(tiles p) B_fine(p)+2 xi_root cross f]
          - sum_(i<j) CovCross_w(x_i,x_j) ).
```

This formula retains the original sample weights. The remainder is not
gauge invariant. If `A'_e=A_e+v_source-v_target`, then

```text
R2_im(A')-R2_im(A)
 = 2 v_coarse-root cross (T dA)
     - T(2 v_fine-base cross dA).
```

Indeed the link curves `exp(t A')` and the gauge transforms of `exp(t A)`
can have different second link coefficients, but those extra coefficients
cancel from `R2` by the linear identity `d_coarse S=T d_fine`.
For pure gradients `R2=0`; for commuting generators its imaginary part
vanishes. These are checks on the quadratic coefficient, not statements
that arbitrary pure-gradient exponential link curves are exactly flat.

There is a more useful spatial form of the frame correction. At every
coarse vertex put

```text
psi_X=E_w xi_X,              eta_X(y)=xi_X(y)-psi_X,
b_e=E_w[(eta_source+eta_target) cross s_e
                         - eta_source cross eta_target]
   =E_w[(eta_source+eta_target) cross
                     (s_e-E_w s_e+(eta_source-eta_target)/2)].
```

Apply the coarse-site gauge `exp(-t psi_X)` to the actual predictor.
Its plaquette is conjugated, so its loop energy is unchanged. Its
first bond coefficient is now exactly `E_w s_e`, the same as that
of the comparison map which normalizes the unframed segment means.
Writing the recentered frame's imaginary second coefficient as
`kappa_X(y)`, the additional second bond coefficient is
`E_w kappa_source-E_w kappa_target+b_e`. Around a face the first two
terms telescope. Thus, with `R2_raw` denoting the unframed comparison,

```text
R2_recentered - R2_raw = (0,d_coarse b).
```

The comparison is an exact identity of Taylor coefficients for the
actual predictor; it does not replace its frames or its tag law.
On periodic coarse lattices the correction has zero spatial mean
in each face orientation. Retaining the curl is relevant to the
earlier covariance reserve involving `d d*`; it does not by itself
establish a covariance or exponential-moment estimate.

There is an elementary counting-norm bound on this explicit source.
Use positive edges, one copy of each of the six face orientations, and
the joint counting/roll norm. Define

```text
Xi^4    = sum_X E_w |eta_X|^4,
Gamma^4 = sum_e E_w |eta_source-eta_target|^4,
S0^4    = sum_e E_w |s_e-E_w s_e|^4.
```

Jensen, Holder, and the eight edge incidences at each four-dimensional
vertex give

```text
||b||_2 <= 2 sqrt(2) Xi (S0+Gamma/2),
||d b||_2 <= 4 ||b||_2.
```

For the second inequality, the Fourier symbol of the periodic curl has
squared norm at most `sum_i |exp(i k_i)-1|^2<=16`. For the first, bound
the fourth norm of `eta_source+eta_target` by `2 sqrt(2) Xi` and use
the triangle inequality on the other factor. Original roll residue
balance also gives `(sum_e E_w |s_e|^4)^(1/4)<=||A||_4`, and hence
`S0<=2||A||_4`: the segment Jensen factor `L^3`, its `L` links, and
the counting-volume factor `L^-4` cancel, including wrapped multiplicities.

One must not close this bound by assuming `Xi<=C||A||_4` uniformly
in roll depth. Even the constant commuting field `A_0=a`, `|a|=1`,
with other components zero has `eta_X(y)=y_0 a`. If
`v=(L^2-1)/12` and `m4=(L^2-1)(3L^2-7)/240`, then

```text
Xi/||A||_4 = [J m4+3J(J-1)v^2]^(1/4)/L,
```

which grows as `sqrt(J)`. Nevertheless `Gamma=S0=b=0` for this field.
This refutes that sufficient uniform frame-norm estimate, not the
actual curl-covariance mechanism. The next target is the signed bond
covariance `b` itself under the actual evolving law, retaining its
averaging and its correlation with the leading curvature. A uniform
higher-order Taylor remainder and control of branch crossings are also
still needed.

The first frame coefficient has a separable Fourier formula in all four
coordinates. This makes that next target accessible without constructing
a dense four-dimensional patch. For a plane-wave input
`A_i(z)=a_i exp(i q.z)`, set
`B_R(theta)=average_(r=-R,...,R) exp(i theta r)`. Then

```text
phi_X(y) = exp(i q.LX) sum_i a_i F_i(q,y),

F_i(q,y) = [B_R(q_i)-exp(i q_i y_i)]/[exp(i q_i)-1]
  * sum_(K subset {0,1,2,3}\{i})
      [1/(4 binomial(3,|K|))]
      product_(j in K) B_R(q_j)
      product_(j notin K, j!=i) exp(i q_j y_j).
```

Here `K` is the set of coordinates traversed before `i`; precisely
`|K|!(3-|K|)!` of the 24 orders have that set. At `q_i=0` the quotient
has the continuous value `-y_i`, which must be retained. The centered
response is `eta_X=E_w phi_X-phi_X`. Translation to the target of a
coarse bond multiplies a mode by `exp(i L q_i)`, so the paired frame
difference contains the factor `1-exp(i L q_i)`.

Each `F_i` is a sum of at most 16 separable monomials. The original roll
characteristic is `product_j u_L(q_j)^J`, where `u_L` is the centered
uniform `L`-point characteristic. Its coordinate moments give every
mean and pair covariance of these monomials. Exact zero components use
linear factors in `y_i` and their first or second moments. Thus the
quadratic source kernel can be assembled using one-dimensional roll
sums, while retaining the full four-dimensional route and sample laws.
No uniform Fourier-kernel estimate or probabilistic closure is inferred
from this representation.

The [symbol diagnostic](../../scripts/probe_yang_mills_quadratic_symbol.py)
and [record](../../data/yang_mills_quadratic_symbol_diagnostic.json)
check eight direct sums over all 24 orders, including zero and small
frequencies, the independent two-coordinate prefix formula at `R=21`,
and four full four-dimensional roll covariances at `J=4,8`. Covariance
errors are below `1.3e-14`. In these examples the separable computation
uses only 7 or 12 distinct one-dimensional moment sums, compared with
6,561 or 83,521 original roll samples. Near-zero nonzero frequencies
can cause cancellation in the expanded floating-point monomials;
these diagnostics are not a numerical uniform infrared bound.

The [quadratic diagnostic](../../scripts/probe_yang_mills_prediction_quadratic.py)
and [record](../../data/yang_mills_prediction_quadratic_diagnostic.json)
compare independent coefficient multiplication with the formula for
`(L,J)=(3,4),(5,4),(3,8)`. They check arbitrary second-frame cancellation,
gauge covariance, pure gradients, and commuting fields. Six numerical
stationary-frame solves at signed amplitudes check the actual reduced
patch score: the imaginary quadratic error falls from `5.5e-9` to
`3.5e-10` as the amplitude is quartered. These frames still lack a
certificate of equality to the selected global minimizer. Separately,
arbitrary centered jets on periodic four-dimensional lattices of sides
2, 3, and 4 check the curl identity, zero mode, and norm bounds, with
maximum curl-identity error below `5e-15`. Those arbitrary arrays are
not selected patch frames or samples of the evolved law.

The Lean module checks the finite coefficient algebra, covariance
identities, and cancellation of site differences into a curl. It does
not formalize the selected-frame differentiation, normalized-mean Taylor
application, the displayed analytic norm estimates, or a uniform moment.
No exponential heat decay or mass gap follows from these identities alone.

### A resonant family rules out the uniform deterministic quadratic shortcut

The signed covariance source also has a growing deterministic example.
It rules out a bound of the form

```text
||H_pred-1-(0,T Im H_fine)||_(ell2 faces)
 <= C ||U-1||_(ell4 fine links)^2
```

with `C` independent of `J` and the compatible periods, even locally
on the original minimizing and best branches. This assertion concerns
all inputs. The example supplies no lower bound on their probability
under an evolved Yang--Mills law.

Fix any odd `L>=3`, let `n>=2` be even, and take

```text
J=n^2,       R=(J+3)L,       M=2R+1,
k=(J+4)/2,   p=(2pi/M)(k,k),   q=(2pi/M)(-k+n,-k),
delta=2pi n/M,               p+q=(delta,0).
```

Use coarse period `M` and fine period `LM`; simultaneous integer
multiples of these periods give the same example. For two orthogonal
unit imaginary colors `e_1,e_2`, define

```text
A_0(z)=e_1 cos(p.(z_1,z_2))+e_2 cos(q.(z_1,z_2)),
A_1=A_2=A_3=0,               U_a(t)=exp(t A_a).
```

This potential has zero discrete divergence since `A_0` is independent
of `z_0`. Every fine `(1,2)` plaquette is exactly identity for all `t`.
All four nonzero transverse frequencies are nontrivial integer
frequencies of the `M`-point patch, so their box averages vanish
exactly. In the original route average, only orders that traverse
direction zero before both directions 1 and 2 survive. They constitute
one third of the 24 orders. Thus the actual flat-frame derivative is

```text
xi_X(y)=(y_0/3) A_0(LX+y),       E_w xi_X=0.
```

The selected minimizer is smooth near the flat field at each finite
geometry: the pinned flat minimizer is uniquely one, its Hessian is
positive on pinned variations, and compactness forces nearby global
minimizers into the neighborhood where the implicit-function theorem
gives the unique critical frame. Any fixed positive branch cutoffs
apply for sufficiently small `t`. This is a finite-geometry Taylor
argument, not a numerical identification of the selected minimizer.

The segments in directions 1 and 2 are identity. Put
`sigma^2=J(L^2-1)/12`, the exact one-coordinate roll variance.
The covariance correction for those bonds reduces to

```text
b_r(X)=-(sigma^2/9) E_w[
  A_0(LX+y) cross A_0(LX+L e_r+y)],       r=1,2.
```

Resolve the product into frequencies `p+q` and `p-q`, and let
`W=u_L(delta)^J` be the original roll characteristic at the beat
frequency. Because `q_2=-p_2`, the low-frequency term in `b_2` is

```text
b_2^low(X)=-(sigma^2/9) sin(L p_2) W sin(L delta X_1) e_3,
e_3=e_1 cross e_2.
```

The low-frequency term of `b_1` is independent of `X_2` and drops
out of the `(1,2)` curl. Hence the projection of the actual quadratic
plaquette coefficient onto the beat frequency is

```text
R2_12^low(X)=-C_J cos(L delta X_1+L delta/2) e_3,
C_J=(2 sigma^2/9) sin(L p_2) W sin(L delta/2)>0.
```

The other output frequency has second coordinate `2kL` modulo `M`,
which is nonzero since `gcd(L,M)=1` and `0<2k<M`. It cannot cancel
this projection. The beat cosine has squared mean `1/2` on the coarse
torus, so `||R2_12||_2>=C_J M^2/sqrt(2)`. On the fine torus,
`|A_0|<=sqrt(2)` gives `||A||_4^2<=2 L^2 M^2`. Therefore

```text
||R2||_2/||A||_4^2 >= C_J/(2 sqrt(2) L^2)
                    >= n/(972 sqrt(2)).
```

Here is an elementary justification of the last inequality, uniform
also in `L`. The angle `L p_2` lies between `pi/2` and
`pi/2+pi/14`, so its sine is at least `1/2`. Since
`delta<=pi/(Ln)`, the bound `cos x>=1-x^2/2` and Bernoulli's
inequality give

```text
W >= [1-pi^2/(24 n^2)]^(n^2) >= 1-pi^2/24 > 1/2.
```

Also `L delta/2<=pi/2`, `M<=4Ln^2`, and the chord bound for sine
give `sin(L delta/2)>=2Ln/M>=1/(2n)`. Finally
`sigma^2>=2 n^2 L^2/27`. Substitution gives `C_J>=L^2 n/486`.
Taking the Taylor limit `t->0` in the proposed deterministic bound
would bound this diverging ratio by the same `C`, a contradiction.
The coefficient calculation uses the original frames and weights;
its `(1,2)` component has no leading fine curvature to subtract.

The [resonance diagnostic](../../scripts/probe_yang_mills_quadratic_resonance.py)
and [record](../../data/yang_mills_quadratic_resonance_diagnostic.json)
check eight depths from `J=4` to `65,536`, exact periodic projection
and original roll sums at the two smallest depths, and the full
four-dimensional first-frame symbol. For an independent check of
the actual finite predictor, the original score reduces exactly
to six orders on three active coordinates. A direct small-box sum
checks this row formula. At `L=3,J=4`, 16 stationary-frame solves
at signed amplitudes `2e-5` and `1e-5` give imaginary second-coefficient
errors `1.7e-9` and `4.1e-10`, respectively. Those numerical frames
are not certified global selections. The family, its Taylor
application, and the all-depth lower bound are analytic arguments;
they have not been installed as Lean endpoints.

This removes a proposed deterministic shortcut. It leaves open a
bound with `J` fixed before choosing the remaining parameters, and
joint bounds weighted by the actual evolving law. The resonant input
occupies a special set of Fourier directions; its amplitude alone
does not determine its contribution to a probabilistic estimate.
The next calculation should retain the squared Fourier kernel and
its phase-space weights, rather than its supremum over mode pairs.
Any Gaussian comparison used for that calculation must still be
distinguished from the actual nonlinear law. Spatial separation and
the physical-time/continuum bridge remain further obligations.

The full bilinear kernel for the frame contribution is now explicit.
For two fine momenta `p,q` and input link directions `m,n`, use the
preceding scalar frame symbols `F_m(p,y)`. All covariances in the
following display are bilinear roll covariances, with no complex
conjugation. Set `P_i=exp(i L p_i)`, `Q_i=exp(i L q_i)`, and
`S_L(theta)=sum_(a=0,...,L-1) exp(i a theta)`. Then the coefficient
of the color cross product of the two modes in `b_i` is

```text
K_i^(mn)(p,q)
 = (P_i-Q_i) Cov_w(F_m(p),F_n(q))
   -(1+P_i) 1_(n=i) S_L(q_i) Cov_w(F_m(p),exp(i q.y))
   +(1+Q_i) 1_(m=i) S_L(p_i) Cov_w(F_n(q),exp(i p.y)).

D_ab^(mn)(p,q)
 = [exp(i L(p_a+q_a))-1] K_b^(mn)(p,q)
   -[exp(i L(p_b+q_b))-1] K_a^(mn)(p,q).
```

To derive it, substitute `eta_m(p)=E_w F_m(p)-F_m(p)` into the
two terms of `b_i` and collect both color orders. In particular
`K_i^(mn)(p,q)=-K_i^(nm)(q,p)` and `D(p,-p)=0`. The large exactly
opposite-mode bond coefficient therefore contributes zero curvature;
the near-opposite modes in the counterexample survive with the
displayed derivative factor. Real inputs obey the usual conjugate-mode
condition, and the kernel at `(-p,-q)` is the complex conjugate.

For a precise comparison-law target, let the three color potentials be
independent centered real Gaussians on a finite fine torus with `N`
vertices, zero constant mode, and unitary-Fourier covariance
`I_4/(beta lambda(p))`, where `lambda(p)=sum_i |exp(i p_i)-1|^2`.
The Gaussian second-moment calculation gives, at one coarse vertex,

```text
E sum_(a<b) |(d b)_ab|^2
 = 3/(beta^2 N^2) sum_(p,q nonzero)
       ||D(p,q)||_Frobenius^2/[lambda(p) lambda(q)].
```

Here the Frobenius norm sums over the six output faces and both
input directions. The identity follows by pairing the two independent
input colors; reality changes the paired modes to `-p,-q`. Its cross
covariance with any centered linear curvature is zero by the vanishing
Gaussian third moments. This is a second-moment identity for the stated
comparison law. It supplies neither independence of the correction and
the linear part, nor a squared exponential moment, nor an estimate for
the evolving nonabelian law. The raw predictor correction and its cross
terms also remain to be included in a full closure.

The [kernel diagnostic](../../scripts/probe_yang_mills_quadratic_kernel.py)
and [record](../../data/yang_mills_quadratic_kernel_diagnostic.json)
compare the assembled kernel with direct original-roll contractions
for all 16 input-direction pairs and all six output faces in two mode
cases, including zero components. They check antisymmetry, reality,
exact cancellation at opposite momenta, and recover the independently
computed resonant family's real coefficient at `J=4,16`. All comparison
errors are below `3e-12`. No uniform bound on the weighted squared-kernel
sum has yet been proved or inferred from these checks.

### Averaging the resonant kernel: a Gaussian lower bound and numerical estimates

The continuous-momentum comparison integral is

```text
I_(L,J) = integral_(T^4 x T^4)
  ||D(p,q)||_Frobenius^2/[lambda(p) lambda(q)] dp dq/(2pi)^8.
```

Its contribution to the color-summed local second moment in the stated
Gaussian comparison is `3 I_(L,J)/beta^2`. This is an infinite-volume
comparison calculation. Uniform control of the finite compatible tori,
the actual evolving law, higher remainders, and branch events has not
been deduced from it.

The deterministic resonances do survive averaging, but their shrinking
momentum volume changes the scale. An analytic one-sided result is

```text
liminf_(J -> infinity) sqrt(J) I_(L,J) >= c_L > 0,
c_L = L^4 A_L/[4608 pi^(3/2) v_L^(5/2)],
v_L=(L^2-1)/12,
A_L = integral_(T^3)
  [sum_(r=1)^3 sin^2(L p_r)]/[sum_(r=1)^3 |exp(i p_r)-1|^2]^2
  dp/(2pi)^3.
```

This is a lower bound, not a matching asymptotic or an upper bound.
It rules out a Gaussian quadratic-variance estimate with coefficient
`O(J^-1)` or `O(J^-2)` for this source. It remains compatible with a
useful `O(J^-1/2)` upper estimate, which is still unproved.

Here is the derivation. For each input direction `i`, retain only its
diagonal input component `m=n=i` and the three output faces whose
directions differ from `i`. Put `R=(J+3)L`, choose a generic transverse
momentum `r` in three dimensions, and rescale

```text
p_i=alpha/R,   q_i=gamma/R,
p_transverse=r,
q_transverse=-r+z/sqrt(J v_L)       (modulo 2pi).
```

In the first-frame symbol, terms containing a transverse box average
vanish after division by `R`. The surviving route-order weight is
`1/4`. With

```text
h(alpha)=[sin(alpha)/alpha-1]/(i alpha),     h(0)=0,
s_r=sin(L r_r),
```

the exact roll characteristic gives, for almost every fixed `alpha,gamma,r,z`,

```text
R^-2 Cov_w(F_i(p),F_i(q))
 -> (1/16) h(alpha) h(gamma) exp(-|z|^2/2),

sqrt(J v_L) R^-2 D_ab^(ii)(p,q)
 -> -(L/8) h(alpha) h(gamma)
       [z_a s_b-z_b s_a] exp(-|z|^2/2),    a,b != i.
```

Here `a,b` are face indices. The limit follows directly from the finite monomial formula:
`B_R(alpha/R)->sin(alpha)/alpha`, while the roll characteristic at
`alpha/R` tends to one and at `z/sqrt(J v_L)` tends to
`exp(-|z|^2/2)`. The separate transverse means vanish for generic `r`.
For these output faces the segment terms of `K` are exactly absent.

The change of variables has Jacobian
`R^-2 (J v_L)^(-3/2)`. Apply Fatou's lemma to these nonnegative
squared components, extending the rescaled integrands by zero outside
their expanding domains. No upper domination or exchange asserting
asymptotic equality is needed. The component indices for the four
choices of `i` are distinct, so their lower bounds add. The constants
are evaluated from

```text
integral_R |h(alpha)|^2 d alpha/(2pi)=1/6,

integral_(R^3) sum_(a<b)(z_a s_b-z_b s_a)^2 exp(-|z|^2)
  dz/(2pi)^3 = |s|^2/(8 pi^(3/2)).
```

For the first identity, `h` is the Fourier transform of
`sign(x)(1-|x|)/2` on `[-1,1]`, whose squared integral is `1/6`.
The second is the isotropic Gaussian second moment. Together with
`R/J->L`, these give the displayed `c_L`.

The transverse integral is finite: near zero its numerator is
`O(L^2 |p|^2)` and its denominator is comparable to `|p|^4` in
three dimensions. Integrating only the ball `|p|<=1/L` gives
`A_L>=2L/pi^4`, using the elementary chord bound for sine and
`lambda_3(p)<=|p|^2`. Consequently

```text
c_L >= sqrt(3)/(8 pi^(11/2)) > 0
```

uniformly for odd `L>=3`. There is also an exact large-block limit:

```text
A_L/L -> 3/(8pi),
c_L -> 3 sqrt(3)/(128 pi^(5/2)) = approximately 0.00232058.
```

To see it, substitute `r=Lp` into `A_L/L` and use
`lambda_3(p)>=4|p|^2/pi^2` on the centered torus. The resulting
integrands are dominated by a constant times
`min(3,|r|^2)/|r|^4`, which is integrable in three dimensions.
The limiting integral of each `sin^2(r_i)/|r|^4` is `1/(8pi)`:
integrating the two perpendicular coordinates gives `pi/r_i^2`,
and the remaining squared-sinc integral is `pi`.

For the independent-direction Gaussian comparison, this lower bound
also survives in the full imaginary quadratic remainder. In a face
whose directions differ from `i`, the raw predictor and the fine
curvature have no term involving two inputs both in direction `i`.
The output recentering term also has no such coefficient, since its
linear face curvature uses the face directions. Those diagonal
input-color monomials are orthogonal to the other direction pairs
under the stated Gaussian covariance. This observation does not
extend that Gaussian orthogonality to the actual nonabelian law.

The [pointwise scaling diagnostic](../../scripts/probe_yang_mills_quadratic_asymptotic.py)
and [record](../../data/yang_mills_quadratic_asymptotic_diagnostic.json)
check 36 rescaled kernel values at `L=3,7,15` and depths through
`J=16,384`. The largest relative error at that final depth is `0.011`.
The lower-bound integration argument above is analytic, not a Lean
endpoint or a conclusion from those finite checks.

The [integral diagnostic](../../scripts/probe_yang_mills_quadratic_integral.py)
and [refinement](../../scripts/refine_yang_mills_quadratic_integral.py)
use a 20-component importance mixture. It includes uniform momenta,
small momenta, and coordinate-plane/near-opposite resonances at both
`1/R` and `1/(L sqrt(J))` scales. Every sample is divided by the full
mixture density relative to normalized Haar measure. Four independently
scrambled Sobol runs check numerical variation. Small nonzero
frequency cases are recomputed at 60-digit precision when the
expanded monomials would lose accuracy.

The [refinement record](../../data/yang_mills_quadratic_integral_refinement.json)
uses 40,960 weighted sample pairs per geometry. Representative
estimates of `I_(L,J)` are:

| L | J | Mean estimate | SD across four scrambles |
|---|---|---|---|
| 3 | 4 | 0.02307 | 0.00030 |
| 3 | 64 | 0.000945 | 0.000045 |
| 3 | 256 | 0.000351 | 0.000049 |
| 3 | 1024 | 0.000140 | 0.000035 |
| 7 | 64 | 0.000725 | 0.000034 |
| 15 | 64 | 0.000686 | 0.000033 |
| 31 | 64 | 0.000676 | 0.000033 |

The variation is not a certified confidence interval or quadrature
enclosure. In particular the `J=1024` estimate remains noisy. These
results support testing an averaged upper bound despite the failed
deterministic supremum bound; they do not prove that upper bound.
The analytic lower bound prevents assuming the much faster linear
averaging rate for the quadratic source.

The transverse coefficient can be computed more reliably without a
three-dimensional momentum quadrature. Put
`i_n(t)=exp(-2t) I_n(2t)`, where `I_n` is the modified Bessel function.
The Laplace identity for `lambda^-2`, the
[integer-order integral representation](https://dlmf.nist.gov/10.32.E3),
and the [Bessel recurrence](https://dlmf.nist.gov/10.29.E1) give the
positive one-dimensional formula

```text
A_L = (3/2) integral_0^infinity
        t i_0(t)^2 [i_0(t)-i_(2L)(t)] dt
    = (3/2) integral_0^infinity
        i_0(t)^2 sum_(r=1)^L (2r-1) i_(2r-1)(t) dt.
```

In the first line the factor `t` multiplies the displayed difference;
the second line eliminates it by the recurrence. All integrands are
nonnegative. For numerical evaluation, the substitution
`t=L^2 [u/(1-u)]^2` maps the integral for `A_L/L` onto `[0,1]`.
The endpoint at `u=1` has value `3/(8 pi^(3/2))`.

The [positive-integral diagnostic](../../scripts/probe_yang_mills_transverse_coefficient.py)
and [record](../../data/yang_mills_transverse_coefficient_diagnostic.json)
compare adaptive quadrature with a 768-point Gauss rule. A six-term
[large-argument expansion](https://dlmf.nist.gov/10.40.E1) is used only
in the tail and checked independently against 70-digit Bessel values.
This is numerical validation, without an interval remainder certificate.
It gives `c_3=0.00325180`, `c_7=0.00249357`, `c_31=0.00233795`,
and `c_127=0.00232373`. The earlier three-dimensional importance
estimates of these coefficients were about 1.7--1.9 percent lower.
Their scramble variation did not fully capture that discrepancy;
the original estimates remain recorded rather than silently replaced.
The larger eight-dimensional integral estimates likewise remain
numerical evidence, not certified bounds.

### A joint Gaussian bond bound and a conditional transfer

The local curvature estimate can be strengthened to the **joint bond
covariance** needed by the derivative-margin argument. For the quadratic
frame bond field `b` with the original routes and roll law, under the
independent-color massless Gaussian comparison specified above,

```text
Cov_G(b) <= C (J+3)^4 beta^(-2) I,        L odd >=3, J>=4.
```

Here `I` is the identity on all coarse bonds and three colors with
counting l2 norm, and `C` is an absolute finite constant independent
of both periods, `L`, and `J`. The constant input modes are omitted.
This is an analytic argument, not a Lean endpoint. It bounds the actual
quadratic Taylor coefficient in this comparison law; it is not an
estimate for the full nonlinear frame correction under Yang--Mills.

**Cancellation at small input momenta.** Write `f=cL` for the fine
period, `R=(J+3)L`, and `sigma^2=J(L^2-1)/12` for one-coordinate
roll variance. Each `F_m(p,y)` is an average of route segments in
direction `m`, so, for every roll point,

```text
|F_m(p,y)| <= average_(z_m=-R,...,R) |z_m-y_m| <= R.
```

The last average is `[R(R+1)+y_m^2]/(2R+1)`, and roll points lie
in the patch. Thus the Frobenius norm of the 4 by 4 frame-pair
covariance is at most `4R^2`. Independence of the four roll coordinates
and `|exp(i theta n)-1|<=|n||exp(i theta)-1|` give

```text
Var_w(exp(i q.Y))
 = 1-product_r |E_w exp(i q_r Y_r)|^2
 <= sigma^2 lambda(q).
```

Consequently the Euclidean norm of the four frame-plane covariances
is at most `2R sigma sqrt(lambda(q))`. In the exact bond kernel,
the vector of phase differences has norm at most
`L[sqrt(lambda(p))+sqrt(lambda(q))]`. Each of the other two terms
has a phase/segment vector of norm at most `4L`. Summing these
three estimates proves the explicit full-tensor bound

```text
||K(p,q)||_F <= A [sqrt(lambda(p))+sqrt(lambda(q))],
A = 4LR(R+2sigma) <= (14/3) LR^2.
```

The final inequality uses `sigma<=R/12`, which follows from
`(J-3)^2 L^2+12J>=0`. In particular `K(0,0)=0`. This is the
cancellation needed at a simultaneous pair of small input momenta;
a bound on `K` by a constant alone loses it.

**Fourier normalization and aliases.** Use the averaged transform
`Ahat(p)=f^(-4) sum_x A(x)exp(-ip.x)`. Its covariance is
`1/[beta f^4 lambda(p)]` per input direction and color. For one
output color, `b_i` has two independent input colors and kernel `K`
already containing both color orders. Wick contraction therefore has
no extra factor two. Different output colors have zero covariance.
The coarse covariance symbol, with `k` on the coarse momentum grid,
is the 4 by 4 matrix

```text
Gamma_ij(k)
 = 1/(beta^2 L^4 f^4)
   sum_(r in Z_L^4) sum_(p in fine grid; p,q != 0)
     sum_(m,n) K_i^(mn)(p,q) conjugate(K_j^(mn)(p,q))
                                      /[lambda(p)lambda(q)],
q = (k+2pi r)/L-p                         modulo 2pi.
```

Indeed the eigenvalue symbol is `c^4 E[bhat(k)bhat(k)*]` and
`c^4/f^8=1/(L^4 f^4)`. There are three identical, uncorrelated
color blocks, so no factor three is needed in the operator bound.

As a preliminary check, the cancellation estimate alone gives
`Gamma(k)<=5A^2 beta^(-2) I`, uniformly in volume at fixed geometry.
To see this, its squared numerator is bounded by
`2A^2(lambda(p)+lambda(q))`. Sum each remaining Green denominator
and all `L^4` aliases. The normalized fine Green diagonal satisfies

```text
G_f = f^(-4) sum_(p!=0) 1/lambda(p) <= 5/4.
```

For completeness, centered integer frequency `n` satisfies
`lambda(2pi n/f)>=16|n|^2/f^2`. The max-norm shell of radius `s`
contains at most `64s^3+16s` points. With `h=floor(f/2)`,
`G_f <= f^(-2)[2h(h+1)+sum_(s=1,...,h)1/s]
 <= 1/2+3/(2f)<=5/4`. This preliminary ceiling grows with `L`;
the following additional decay removes that growth.

**Uniform block-length bound.** The scalar bounds in the next
section apply directly to each of the three terms of `K`, before
any coarse curl is taken. They give

```text
|K_i^(mn)(p,q)|
 <= C (J+3)^2 L^2 rho(p_m)rho(q_n) product_r rho(p_r+q_r),
rho(theta)=1/[1+L d_(2pi)(theta)].
```

This is obtained from the frame-pair and frame-plane covariance
bounds and `|S_L(theta)|<=2pi L rho(theta)`; it is not an inference
from a bound on the curl. Set `P=Lp`, `Q=Lq`, `S=P+Q` on the
rescaled torus of side `2pi L`, with centered representatives. Define

```text
A0(S)=product_r (1+d_(2pi L)(S_r))^(-2),
G_m(P)=(1+|P_m|)^(-2)/|P|^2,             G_m(0)=0.
```

The scaled grid has mesh `delta=2pi/c<=2pi` and cell measure
`delta^4`. In the covariance symbol all powers of `L` cancel:
`f^(-4)=delta^4/[(2pi)^4 L^4]`, the outside alias factor is
`L^(-4)`, the squared kernel supplies `L^4`, and the two inverse
Laplacians supply `L^4`. For a fixed alias `S=k+2pi r`, the
remaining convolution is bounded by a constant times
`(J+3)^4 A0(S) sum_P delta^4 G_m(P)G_n(S-P)`, except that
simultaneously small inputs must retain the cancellation estimate.

Split each `G_m` into `|P|<=1` and `|P|>1`. Uniformly in the
torus and grid, its low part has bounded L1 norm, and its high part
has bounded L-infinity and L2 norms. Here are the needed estimates:

* Near zero, four-dimensional shell counting bounds
  `delta^4 sum_(0<|P|<=1) |P|^(-2)` by an absolute constant.
* On a dyadic shell of radius `T>=1`, the weighted count
  `delta^4 sum (1+|P_m|)^(-4)` is at most `C T^3`:
  `delta sum_n(1+|delta n|)^(-4)<=delta+2/3`, and the other
  three coordinates contribute at most `C(T+delta)^3<=C'T^3`.
  Dividing by `|P|^4` gives `C/T`, summable over dyadic shells.

Cauchy--Schwarz controls the high/high convolution. L1 times
L-infinity controls low/high and high/low. For low/low use the
earlier cancellation, in scaled variables,

```text
||K(p,q)||_F <= (14/3)(J+3)^2 L^2 (|P|+|Q|).
```

After division by the two Laplacians, the relevant integrand is
bounded by `C(J+3)^4[|P|^(-2)+|Q|^(-2)]`, whose cell sum over
`|P|,|Q|<=1` is uniformly finite. On this region `|S|<=2` in
torus distance, so `A0(S)>=3^(-8)`; inserting `A0(S)` only changes
the absolute constant. Zero input modes are omitted throughout.
This proves that each alias contributes at most
`C(J+3)^4 A0(S) beta^(-2)`.

Finally, the alias sum is bounded uniformly:

```text
sum_(r in Z_L^4) A0(k+2pi r) <= C.
```

Choose each coordinate of `k` in `[-pi,pi]`. The centered wrapped
aliases form a subset of `k+2pi Z`; the convergent one-dimensional
sum of `(1+|k+2pi n|)^(-2)` bounds each factor. Summing the 16
input-direction pairs and four output bonds changes only the
absolute constant. The trace bound on each positive covariance
symbol proves the asserted joint operator estimate.

The [independent finite check](../../scripts/probe_yang_mills_bond_covariance.py)
and [record](../../data/yang_mills_bond_covariance_diagnostic.json)
construct the real quadratic bond matrices for `L=f=3,c=1,J=4`,
using all 6,561 original roll points and 324 real link coordinates
per input color. Real-space Wick traces and the Fourier covariance
agree within `4.4e-18`; all 16 tested mode pairs, including zero
components, agree with the separately assembled kernel within
`3.0e-15`. The per-color covariance is numerically
`0.003171039461139786 I_4` at `beta=1`. The record also checks 20
cancellation cases and six finite Green diagonals. These finite
checks validate normalization, not the universal analytic theorem.

**A conditional route beyond Gaussian inputs.** Let `G` denote the
zero-mode-removed massless Green matrix on all fine directions and
colors. Suppose a centered input law on these real coordinates
satisfies the weighted Poincare inequality

```text
Var_mu(f) <= P/beta E_mu[ grad(f)^T G grad(f) ]
```

for linear and quadratic polynomials, with a geometry-uniform
constant `P`. Linear tests imply `Cov_mu(A)<=P G/beta`. For any
real symmetric matrix `M`, the gradient of `Q=A^T M A` is `2MA`,
so centering and the linear covariance bound give

```text
Var_mu(Q) <= 4P/beta tr(M G M Cov_mu(A))
           <= 4P^2/beta^2 tr(M G M G)
            = 2P^2 Var_Gaussian(Q).
```

Every real joint bond source is such a quadratic form. Therefore
the same hypotheses imply
`Cov_mu(b)<=2P^2 C(J+3)^4 beta^(-2) I`, without Wick factorization
or a separate bound on every fourth cumulant. The trace comparison
is valid because `MGM` is positive semidefinite. Centering matters;
otherwise the mean contributes an additional linear-gradient term.
This condition is not a positive physical mass gap in disguise:
the massless Gaussian itself satisfies it with `P=1`.

This makes the conditional coupling cost explicit. With
`M=2P^2 C(J+3)^4` in the derivative-margin lemma, a positive
coarse coupling `beta'<=beta-delta` absorbs this frame contribution
whenever `beta>=2M/a` and `delta>=2M/a`, since
`1/beta'-1/beta>=delta/beta^2`. Other remainders need their own
share of that budget. In the flat additive-noise model, the linear
balance leaves `a=K/27-1/kappa`, which is positive only with the
strict choice `K>27/kappa`. Taking the earlier threshold
`K=27/kappa` would consume this entire reserve. Neither a uniform
value of `P` nor this strict reserve has been established along
the actual nonlinear trajectory.

No such Poincare inequality has been proved here for a gauge-fixed
chart of the Wilson or evolved measure. Zero-mode removal is a
comparison-law assumption: periodic commuting constant connections
can have nontrivial winding holonomies, so these modes cannot simply
be discarded as gauge redundancy. A transfer must handle the flat
backgrounds or account for their contribution. The gauge choice,
chart boundary, nonlinear remainder, and preservation of the
estimate under blocking all remain obligations. Without this
condition or another actual-law comparison, connected fourth
moments remain uncontrolled. Even after a transfer, the constants
must fit the derivative-margin coupling budget, the complete
remainder and exponential-source estimates must close, and spatial
separation and continuum spectral arguments are still needed.
The joint Gaussian bound does not prove a Yang--Mills mass gap.

### Flat backgrounds require a separate low-mode sector

A direct extension of the preceding Gaussian bound to **all** flat
backgrounds, retaining every positive covariant-Laplacian mode, is
false. The failure occurs even for the coarse curl of the quadratic
frame correction. It is not just a constant bond field which that
curl would remove. The following calculation concerns the Gaussian
Taylor comparison, not a divergence of an actual Wilson observable.

Use imaginary quaternion color units `t1,t2,t3` and spatial indices
`0,1,2,3`. On a periodic fine torus, take the commuting flat links

```text
H_0=exp(epsilon t3/2),   H_1=H_2=H_3=1.
```

Their winding holonomy in direction zero is
`exp(f epsilon t3/2)`. The gauge `g(x)=H_0^(x_0)` trivializes these
links on the cover, but is generally not periodic. In that gauge,
the two charged color components have momentum grids shifted by
`+epsilon e_0` and `-epsilon e_0`, while the neutral `t3` component
has the ordinary grid. Their covariant Laplacian eigenvalues are
`lambda(p)=4 sum_i sin(p_i/2)^2` at the shifted momenta. This
follows directly from `Ad(H_0)`, which rotates the charged plane
through angle `epsilon`.

The small charged eigenvalue is present in the exact Wilson action.
Change the constant link in direction one to `exp(t t1)`. The only
nonidentity plaquette is its commutator with `H_0`, and quaternion
multiplication gives

```text
1-Re[H_0 exp(t t1) H_0^(-1) exp(-t t1)]
 = 2 sin(epsilon/2)^2 sin(t)^2
 = lambda(epsilon e_0) t^2/2 + O(t^4).
```

For the original frame kernel, fix `L=3,J=4,R=21`,
`theta=pi/6`, and select the modes and link directions

```text
p=epsilon e_0,   m=1,   charged input;
q=theta e_1,     n=2,   neutral input.
```

Both link polarizations are transverse to their respective covariant
momenta, so the example survives linear background Coulomb gauge.
After the local flat-background trivialization, the original route
and roll formula is exactly the same `K(p,q)`. Writing
`B_R(epsilon)=average_(z=-R,...,R) exp(i epsilon z)` and
`W(s)=[(1+2cos(s))/3]^4`, its relevant component is

```text
K_2^(12)(epsilon e_0,theta e_1)
 = -i L W'(theta) [B_R(epsilon)+W(epsilon)]
 = i (80+48sqrt(3))/27 * r(epsilon),
r(epsilon)=[B_R(epsilon)+W(epsilon)]/2,
D_12^(12) = (i-1) K_2^(12).
```

To check the identity directly, the two first-frame symbols are
`F_1(p,Y)=-Y_1[B_R(epsilon)+exp(i epsilon Y_0)]/2` and
`F_2(q,Y)=-Y_2[B_R(theta)+exp(i theta Y_1)]/2`. Their covariance
vanishes by the centered `Y_2` factor. The other surviving covariance
is `i W'(theta)[B_R(epsilon)+W(epsilon)]/2`. Substitution in `K`
gives the display. In particular `D_12^(12)` has a nonzero limit
as `epsilon` tends to zero.

This yields an actual covariance lower bound in the specified
flat-background Gaussian. Let `v_+=(t1-i t2)/sqrt(2)`, so
`Ad(H_0)v_+=exp(i epsilon)v_+` and `v_+ cross t3=-i v_+`.
For the averaged fine Fourier normalization, the independent complex
amplitudes `z` of the charged mode and `w` of the neutral mode have
variances `1/[beta f^4 lambda(p)]` and
`1/[beta f^4 lambda(q)]`. Reality supplies their conjugate modes.
The charged output mode `k=L(p+q)` contains
`-i D_12^(12) z w`. Other Gaussian mode pairs are orthogonal to
this product. Thus its coarse covariance symbol has a diagonal
element at least

```text
|D_12^(12)|^2 / [beta^2 L^4 f^4 lambda(p)lambda(q)].
```

Since `lambda(q)=2-sqrt(3)`, the exact positive residue is

```text
lim_(epsilon->0) epsilon^2
  |D_12^(12)|^2/[lambda(p)lambda(q)]
 = (99328+57344sqrt(3))/729
 = 272.4975603693137... .
```

There is also an elementary explicit lower bound. The one-dimensional
box and roll second moments imply
`r(epsilon)>=1-(235/6)epsilon^2`, so `r(epsilon)>=1/2` for
`|epsilon|<=1/10`. Since `lambda(p)<=epsilon^2`, the covariance
ceiling required of the full Gaussian comparison grows at least as
the displayed residue divided by `4 beta^2 L^4 f^4 epsilon^2`.
Choose any fixed fine period divisible by 12; `f=3060,c=1020`
also satisfies the local patch buffer `100(R+1)<=f`. Then let
`epsilon` approach zero through positive values below `pi/f`.
Every selected charged mode has positive eigenvalue, yet no constant
uniform over flat backgrounds can bound this quadratic covariance.
The example does not claim every selected-history condition for
that finite period.

The raw part does not cancel this example. Its recentered imaginary
quadratic coefficient on the same face is, before adding the frame,
`18i W(epsilon)W(theta)`. At epsilon zero the full raw-plus-frame
coefficient is

```text
Q_12^(12)(0,theta e_1)
 = [-(80+48sqrt(3))+i(88+48sqrt(3))]/27,
lim_(epsilon->0) epsilon^2 |Q_12^(12)|^2/[lambda(p)lambda(q)]
 = (104320+60224sqrt(3))/729 > 0.
```

Thus the same obstruction applies to a uniform covariance bound
for the full recentered imaginary **quadratic coefficient** in this
family of Gaussian comparisons. It does not establish divergence
of the complete nonlinear predictor; that would require controlling
all higher coefficients and their cross terms.
The pole is a failure of a Gaussian approximation with a nearly
degenerate Hessian. At fixed beta, its fluctuations eventually leave
the Taylor regime as epsilon decreases. It does not prove that the
compact Wilson measure has a divergent covariance or that a mass
gap is impossible. The need to retain interacting low modes is
consistent with the finite-volume analysis in
[van Baal, Section 3](https://arxiv.org/pdf/hep-ph/0008206): near the
trivial connection the zero-mode potential is quartic, and reducing
those modes to a harmonic approximation fails. Those Hamiltonian
results do not supply an estimate for this four-dimensional
Euclidean blocking law.

There is a stronger obstruction to averaging this free approximation
over a smooth distribution of flat holonomies. Put both inputs in
the charged nearest modes, with `p=epsilon e_0`, `q=-p`, and
link directions `1,2`. The output momentum is zero, so the frame
curl vanishes exactly. The raw coefficient on face `(1,2)` is

```text
Q_12^(12)(p,-p) = 18 W(epsilon)^2.
```

For real charged color planes `X=(X1,X2)` and `Y=(Y1,Y2)`, the
resulting neutral curvature is
`18 W(epsilon)^2 (X1 Y2-X2 Y1)`. Each real coordinate has Gaussian
variance `v=1/[beta f^4 lambda(p)]`, and the two planes are
independent. Its variance is therefore
`2 [18 W(epsilon)^2]^2 v^2`. Multiplying by `c^4` gives the
zero-mode coarse covariance symbol, with

```text
lim_(epsilon->0) beta^2 L^4 f^4 epsilon^4 Gamma_12,neutral(0)
 >= 648.
```

The inequality allows additional independent Gaussian mode pairs;
for the displayed two-plane subfield it is equality in the limit.
This is a nonzero constant curvature coefficient, arising from the
commutator of two link directions. It is not the curl of a periodic
bond coefficient, so the derivative reserve cannot absorb it by
that representation alone.

For a general small holonomy shift `a in R^4`, the raw coefficient
at `(a,-a)` tends continuously to 18. The Laplacian is comparable
to `|a|^2`. Hence this Gaussian comparison has a fourth-order pole
on a neighborhood of the trivial holonomy. In particular a mixture
whose holonomy density is bounded below near zero has an infinite
quadratic second moment: in four dimensions the radial lower bound
is a positive constant times `integral_0^r ds/s`. This statement
concerns that Gaussian mixture. No regularity or lower bound for
the actual effective holonomy density is asserted here.

The missing non-Gaussian interaction is visible in another exact
Wilson identity:

```text
1-Re[exp(t t1) exp(s t2) exp(-t t1) exp(-s t2)]
 = 2 sin(t)^2 sin(s)^2 = 2 t^2 s^2 + higher orders.
```

This quartic term couples the retained variables precisely where
the flat-background Gaussian Hessian degenerates. Keeping that
interaction, the compact group geometry, and the induced measure
is required before drawing conclusions about actual low-mode
moments. A Gaussian pole does not determine those moments.
For the two charged planes above, the Gaussian expectation of
the leading quartic Wilson action is
`4/[beta f^4 lambda(epsilon e_0)^2]`. Thus this interaction alone
ceases to be a small correction when `beta f^4 epsilon^4` is of
order one or less. The corresponding winding-angle scale is
`f|epsilon|` of order `beta^(-1/4)`. This is a diagnostic of the
expansion's nonuniformity, not a moment estimate for the actual law.

**What survives uniformly.** Retain the nearest-to-zero mode of
each neutral or charged momentum grid as a separate variable.
Delete only those modes from the Gaussian used for the remaining
fluctuations. The preceding joint bound then extends uniformly over
commuting flat backgrounds:

```text
Cov_G,oscillatory(b) <= C (J+3)^4 beta^(-2) I.
```

Here `b` is evaluated with both inputs in that remaining sector.
This assertion does not bound a cross term involving a retained
mode. The real SU(2) retained space has at most 12 coordinates
before gauge constraints: four neutral coordinates and four complex
charged coordinates paired with their conjugates.

For a proof, in each charge sector express the scaled grid as
`P=delta(n+alpha)`, with `|alpha_i|<=1/2`, deleting `n=0`.
On centered torus representatives the remaining integer labels
are still nonzero and obey

```text
|n+alpha| >= |n|/2,    |P|>=delta/2.
```

The local singular sum of `1/|P|^2` is bounded by the same
four-dimensional shell count as before. The shifted coordinate sum
satisfies `delta sum_n(1+|delta(n+alpha)|)^(-4)<=2delta+2/3`.
It gives the same bounded high-part L2 norm. The frame-symbol
decay and simultaneous-small-input cancellation estimates hold at
arbitrary real momenta, so the low/high convolution argument is
unchanged. Momentum addition maps the two input grids into the
appropriate output charge sector. Its aliases still have spacing
`2pi`; the alias sum is uniformly bounded for every shifted output
momentum. The finitely many SU(2) color brackets change only an
absolute constant. This proves the stated restricted comparison
bound without excluding a neighborhood of any flat holonomy.

The [diagnostic](../../scripts/probe_yang_mills_flat_holonomy.py)
and [record](../../data/yang_mills_flat_holonomy_diagnostic.json)
check 11 kernel values against the closed formula, with error below
`2.0e-15`, two independent ordered-link raw jets, and 12 quaternion
Wilson plaquettes, with error below `4.4e-19`. Thirty shifted-grid
checks include half-cell offsets and offsets within `1e-6` of the
singular grid point. There are also five opposite-mode ordered-link
checks and an independent
real Gaussian determinant trace fixing the factor two.
The obstruction and the restricted uniform bound are analytic arguments, not Lean
proofs; those finite checks are not an actual-law comparison.

For this componentwise comparison route, the next target must retain
these low variables rather than integrate them all with their free
covariance. Conditional Poincare control of
the remaining fluctuations, their mixed terms with the retained
variables, and the resulting effective low-mode law are all still
unproved for the original hierarchy. Merely imposing a lower bound
on holonomy eigenvalues or deleting physical modes would change
the target theory. Separation decay and the continuum spectral
bridge remain further obligations.

### Compact retained modes: an exact constant-link Wilson comparison

The retained-mode interaction can be treated without replacing SU(2)
by an unbounded polynomial model. Write a unit quaternion as
`U_i=(s_i,v_i)`, with `v_i in R^3`, for four constant links
`i=0,1,2,3`. Quaternion multiplication gives the exact identity

```text
1-Re[U_i U_j U_i^(-1) U_j^(-1)] = 2 |v_i cross v_j|^2.
```

Let `E(U)=2 sum_(i<j) |v_i cross v_j|^2`. On a fine torus of
period `f`, the Wilson action of this spatially constant configuration
is `f^4 E(U)`. Define the compact comparison law

```text
d nu_t(U) = Z(t)^(-1) exp(-t E(U)) product_(i=0,...,3) dHaar(U_i),
t=beta f^4 > 0.
```

This law has the exact constant-configuration action and four Haar
link variables. It is **not** asserted to be the marginal, conditional
law, or effective action obtained from the full lattice measure. No
conditioning on a measure-zero set of constant fields is used.

For this law there are uniform analytic bounds

```text
t E_(nu_t) E <= 6,
E_(nu_t) exp(s t E) <= (1-s)^(-6),       0<=s<1.
```

They retain the compact geometry, the flat commuting configurations,
and the non-Gaussian commutator interaction. No lower bound on a
holonomy eigenvalue or artificial cutoff near the flat configurations
is needed. These are written arguments, not Lean endpoints.

**A circle estimate.** On a circle with density proportional to
`exp(-a sin(theta)^2)`, `a>=0`,

```text
E[a sin(theta)^2] <= 1.
```

Here is a self-contained proof. Set `x=a/2` and let `R(x)` be the
mean of `cos(phi)` under density proportional to `exp(x cos(phi))`.
Differentiation and one integration by parts give
`R'=1-R/x-R^2` for `x>0`. The function
`r(x)=x/[1+sqrt(1+x^2)]` satisfies `r^2+2r/x=1` and

```text
[1-r/x-r^2]-r'
 = [sqrt(1+x^2)-1]/[sqrt(1+x^2)(1+sqrt(1+x^2))] > 0.
```

The integral's expansion at zero is
`R(x)=x/2-x^3/16+O(x^5)`, while
`r(x)=x/2-x^3/8+O(x^5)`. Hence `R>r` initially; at any first
downward crossing their derivative difference would be positive,
which is impossible. Therefore `R>=r` for all positive x, and

```text
E[a sin(theta)^2] = x[1-R(x)]
 <= x+1-sqrt(1+x^2) < 1.
```

The case `a=0` is immediate. This argument also supplies the
modified-Bessel ratio bound used in the numerical check, since
`R=I_1/I_0`; no numerical Bessel inequality is assumed in the proof.

**Condition on one link.** Given the other three links, the part
of `E` involving `U_i` is the positive quadratic form

```text
E_i = v_i^T C_i v_i,
C_i = 2 sum_(j!=i) [|v_j|^2 I-v_j v_j^T] >= 0.
```

Diagonalize `C_i` by a rotation of the imaginary coordinates.
The conditional law is a quadratic tilt of uniform measure on
`S^3`, with one zero eigenvalue for the real coordinate `s_i` and
three nonnegative imaginary-coordinate eigenvalues `c_1,c_2,c_3`.
For each imaginary coordinate `y_k`, condition on the other two
imaginary coordinates. The remaining pair `(s_i,y_k)` is a circle
of fixed radius, with conditional angular density proportional to
`exp(-t c_k y_k^2)`. The circle estimate proves
`t E[c_k y_k^2 | other two coordinates]<=1`. Summing gives

```text
t E[E_i | other links] <= 3.
```

Every plaquette is included in two of the four `E_i`, so
`sum_i E_i=2E`. Summing the conditional inequalities proves
`t E E<=6`. All spaces are compact and the integrands are bounded,
so conditioning and differentiation of `Z(t)` require no tail
assumption. Finally `-d log Z(t)/dt=E_(nu_t) E<=6/t`; integration
from `(1-s)t` to `t` proves the exponential bound above.

**Uniform coarse-curvature consequences.** Let `f=cL` and consider
the genuine square Wilson-loop imaginary parts in a constant field,

```text
F_ij(X)=Im[U_i^L U_j^L U_i^(-L) U_j^(-L)],
```

the same vector at each of the `c^4` coarse sites. Bi-invariance
and the triangle inequality for quaternion chord distance give

```text
chord([U_i^L,U_j^L],1) <= L^2 chord([U_i,U_j],1).
```

Indeed, expanding a commutator with one power expresses it as
`L` conjugates of the basic commutator; do this for both powers.
Since the imaginary part is bounded by chord length,

```text
sum_(i<j) |F_ij|^2 <= 2 L^4 E,
E exp(s beta sum_(X,i<j) |F_ij(X)|^2) <= (1-2s)^(-6),
                                                   0<=s<1/2.
Cov(F) <= (4/beta) P_const.
```

Here `P_const` is the orthogonal projection onto fields constant
in the coarse site, with all six face and three color components
retained. To verify the covariance constant, global conjugation
gives zero means and a color covariance proportional to `I_3`.
The trace over all face/color components at one site is at most
`12/(beta c^4)`, so the norm of its face matrix is at most
`4/(beta c^4)`. Multiplication by `c^4` for the constant spatial
mode proves the displayed bound. Thus both constants are uniform
in beta, block length, and volume within this comparison law.

The compact vector
`C_ij(X)=2L^2 (v_i cross v_j)` also has squared norm sum
`2L^4 E` exactly. It agrees to leading order near identity with
the previously computed constant-input quadratic curvature.
Independent inversions `U_i -> U_i^(-1)` make distinct face
covariances vanish for `C`, and permutation and color symmetries
make all 18 component variances equal. Consequently
`Cov(C)<=(2/(3 beta)) P_const`, with the same energy exponential
bound. This is a compact representative of that retained
curvature, not an identity for the original nonlinear predictor.
The square loops `F` likewise have not been identified with that
predictor's output on noncommuting constant fields.

**The effective-weight obligation.** Integrating out the other
lattice modes would in general introduce a further weight `w(U)`;
it cannot be dropped just because the constant-configuration action
has the preceding form. One explicit sufficient comparison is as
follows. Suppose `w>0` and, with any three links fixed, the
oscillation of `log w` as the fourth link varies is at most eta,
uniformly in the link and the fixed values. Conditional density
ratios with respect to the unweighted one-link law are then at
most `exp(eta)`. The same argument gives

```text
t E_(nu_(t,w)) E <= 6 exp(eta),
E_(nu_(t,w)) exp(s t E) <= (1-s)^(-6 exp(eta)).
```

For the second statement, hold `w` fixed while varying the
auxiliary energy coupling between `(1-s)t` and `t`. This remains
valid when `w` depends on physical parameters; it is not permission
to vary that weight during the partition-function comparison.
If `w` is also invariant under global conjugation, the preceding
square-loop covariance estimate gains the factor `exp(eta)`.
No uniform eta, such effective-coordinate construction, or this
factorization of the actual low-mode marginal has been proved here.
The condition is sufficient, not asserted necessary.

**A corresponding estimate for the full Wilson law.** The sphere
argument does give a nontrivial conditional statement without
identifying the low-mode marginal. On the full periodic lattice,
fix a reference site `x0` and use the exact coordinates

```text
g_i=U_(x0,i),
A_(x,i)=U_(x,i) g_i^(-1),                 A_(x0,i)=1.
```

Product Haar measure factors into Haar measure on the four `g_i`
and the other `A_(x,i)`. With `A` and the other three `g_j` fixed,
varying `g_i` multiplies every stored link in direction i by a
common right factor. Let `S_i` be the sum of Wilson plaquette
actions for faces involving direction i. Each such plaquette
contains `g_i` and `g_i^(-1)` once, so in real quaternion
coordinates `q in S^3` it has the form

```text
S_i(q)=q^T M_i q,                         M_i symmetric, M_i>=0.
```

Constants have been written as multiples of `|q|^2=1`.
Positivity follows because each plaquette action is nonnegative
on the sphere, hence its homogeneous quadratic extension is
nonnegative. Let `m_i=min_q S_i(q)=lambda_min(M_i)`. The
conditional Wilson law is the quadratic sphere tilt with matrix
`beta(M_i-m_i I)>=0`, which has a zero eigenvalue. An orthogonal
change of all four quaternion coordinates preserves Haar measure,
so the same circle argument applies even when the minimum
eigendirection is not the real quaternion axis. It proves

```text
beta E_Wilson[S_i-m_i | A, other g_j] <= 3,
E_Wilson[exp(s beta(S_i-m_i)) | A, other g_j] <= (1-s)^(-3),
                                                       0<=s<1.
```

The exponential statement follows by varying the conditional
quadratic coupling while keeping `A`, the other `g_j`, and `m_i`
fixed. These are estimates for the original finite-lattice Wilson
law, not just for the four-constant-link comparison.

Writing `S` for the full fine Wilson action, define the nonnegative
directional excess

```text
R(U) = (1/2) sum_i [S_i(U)-m_i(U)]
     = S(U)-(1/2) sum_i m_i(U).
```

The minimum can equally be defined by minimizing `S_i` over all
common right multiplications in direction i; it does not depend
on which reference site parametrizes that orbit. Taking conditional
expectations and then applying four-factor Holder gives

```text
E_Wilson R <= 6/beta,
E_Wilson exp(s beta R) <= (1-2s)^(-3),     0<=s<1/2,
```

uniformly in the fine period. Independence of the four excesses
is not assumed: in Holder, each conditional exponential estimate
is used at parameter `2s`.

For exactly constant backgrounds `A=1`, each `m_i=0`, since setting
`g_i=1` removes every plaquette involving direction i. For a
general background those minima need not vanish. The identity
`S=R+(1/2)sum_i m_i` leaves an explicit, uncontrolled residual;
the result therefore does not bound the entire fine energy by
`6/beta` or give a volume-independent bound on its minimum part.
Nor has this directional excess been identified with the original
predictor's retained curvature. The coordinate construction alone
is not a gauge fixing or a low-momentum decomposition. The next
bridge requires controlling the residual and the predictor
observable jointly in appropriate coordinates. The evolved law
also need not retain this quadratic conditional Wilson form.

The [compact-mode diagnostic](../../scripts/probe_yang_mills_compact_zero_mode.py)
and [record](../../data/yang_mills_compact_zero_mode_diagnostic.json)
compare 34 direct circle integrals with the Bessel expression,
with maximum discrepancy `9.0e-13`; nine anisotropic sphere
integrals check the conditional energy ceiling, and six rank-two
cases match an independent uniform-radial formula. The quaternion
checks cover 768 plaquettes, powers `1,3,5,9`, and the double
counting of the conditional energies. Another 24 independently
constructed finite-lattice fiber matrices, on periods two and three
with constant, near-identity, and Haar backgrounds, reproduce
direct plaquette energies within `1.8e-13`. They test 72 conditional
couplings and retain the generally nonzero conditional minima.
These finite checks validate the algebra and normalization; the
universal probability estimates above are analytic arguments,
not finite numerical certificates or Lean proofs.

This treats the previously divergent retained contribution as
leading curvature of order `beta^(-1)` in covariance within a
compact interacting comparison. It does not force it into a
`beta^(-2)` error. The next actual-law estimates concern the
effective weight, retained/oscillatory mixed terms, and stability
under the original blocking map. A mass gap still requires
spatial separation control and the continuum spectral argument;
none follows from this finite constant-mode model alone.

### The directional residual can contain the original predictor's curvature

The preceding Wilson estimate cannot by itself be converted into a
deterministic bound on retained curvature. There is an explicit
arbitrarily small field with **zero directional excess**, but a
nonzero spatially averaged curvature and a nonzero quadratic
coefficient for the original predictor. This tests the proposed
bridge in the stated common coordinates; it does not refute a
Wilson-weighted or appropriately gauge-adapted estimate.

Let `f>=6` be even and let `sigma(n)` equal `+1` on the first
half of `Z_f` and `-1` on the second half. Use quaternion color
units `t1,t2,t3` and the periodic links

```text
U_0(x)=U_3(x)=1,
U_1(x)=exp(tau sigma(x_0) t1),
U_2(x)=exp(tau sigma(x_0) t2),             0<tau<pi/4.
```

The sign sequence is balanced and
`sum_n sigma(n+1)sigma(n)=f-4`. Put `u=sin(tau)^2`,
`ell=4u+2f u^2`, and `h=4u+2f u(1-u)`. For the common right
multiplier `q=(q0,q1,q2,q3)` in each direction, direct quaternion
multiplication gives the following matrices for `S_i(q)/f^3`:

```text
i=0: diag(8u, 2fu, 2fu, (4f-8)u),
i=1: diag(ell, h, ell, h),
i=2: diag(ell, ell, h, h),
i=3: diag(0, 2fu, 2fu, 4fu).
```

Here `q=1` is the displayed configuration. Since `f>=6` and
`u<1/2`, its first coordinate is a minimum eigendirection of every
matrix. Thus `S_i(U)=m_i(U)` for all four directions and `R(U)=0`
exactly. These are global minima along each coordinate family,
not merely vanishing first derivatives. Nevertheless,

```text
S(U)=8f^3 sin(tau)^2+2f^4 sin(tau)^4 > 0,
average_x Im[U_1 U_2 U_1^(-1) U_2^(-1)]
       = (1/2) sin(2tau)^2 t3 != 0.
```

All this energy lies in the residual `(1/2)sum_i m_i`. The link
logarithms themselves have zero spatial average. Their commutator
does not, so a zero-output-momentum curvature cannot be identified
only with constant input potentials.

**The original predictor also detects it.** Take `L=3,J=4,R=21`,
and let `w` be the original one-dimensional roll marginal. Its
integer weights are `[1,4,10,16,19,16,10,4,1]/81` at `-4,...,4`.
At coarse coordinate `X_0`, set

```text
h(X_0)=E_w sigma(L X_0+Y_0).
```

The first frame response has an especially simple exact form. If
`bar_sigma_R(x_0)` is the uniform average over the original patch
coordinate `-R,...,R`, its two nonzero route symbols, for the
coefficient of tau, are

```text
phi(y) = -[bar_sigma_R(x_0)+sigma(x_0+y_0)]
                      (y_1 t1+y_2 t2)/2.
```

The route order puts direction zero before or after direction one
(or two) with equal probability, which proves this formula without
changing the original route average. The center value and roll
mean of `phi` are zero. Thus the first coarse recentering generator
vanishes. In the quadratic frame bond expression, source and
target frame vectors in direction zero are parallel; in directions
one and two every surviving cross term is odd in `Y_2` or `Y_1`;
direction three contributes zero. Hence the entire quadratic
frame bond is zero for this input.

Only the raw coefficient remains on face `(1,2)`. Each fine segment
in direction one or two stays at the same `x_0`, and its normalized
roll average has first coefficient `L h(X_0) t1` or
`L h(X_0) t2`. Their plaquette commutator therefore gives the
**original** imaginary quadratic coefficient

```text
Q2_12(X)=2 L^2 h(X_0)^2 t3.
```

For even coarse period `c=f/3>=6`, the exact finite roll sum is

```text
average_(X_0) h(X_0)^2 = 1-5360/(2187c) > 0.
```

Only six coarse positions differ from `h^2=1`; their squared
numerators are `19^2`, `79^2`, and `71^2`, each occurring twice,
with denominator `81^2`. This gives the formula for every indicated c.

For instance `f=3060,c=1020` satisfies the patch buffer
`100(R+1)<=f`, and the averaged coefficient is
`222538/12393 = 17.9567497781...` in color direction `t3`.
The linear coefficient on this face vanishes. Thus the previously
derived near-flat Taylor expansion gives a nonzero averaged
predictor curvature at order `tau^2` while `R(U(tau))` remains
identically zero. This Taylor application is analytic, not a new
Lean endpoint or a verification of every selected-history condition.
The coefficient identity already rules out a deterministic bound
for that retained coefficient by `R` alone. The full predictor
conclusion uses the stated Taylor application.

**Prescribed sign profiles preserve the conditional estimate.**
The failed comparison does not prevent more informative tests.
Fix, independently of the field, a sign profile
`epsilon_i(x) in {-1,+1}` for each direction, with
`epsilon_i(x0)=+1` at a chosen reference site. Use instead

```text
g_i=U_(x0,i),
A_(x,i)=U_(x,i) g_i^(-epsilon_i(x)),
U_(x,i)=A_(x,i) g_i^(epsilon_i(x)).
```

This is an exact Haar-preserving change of variables, with
`A_(x0,i)=1`. It need not define a group action in the parameter
`g_i`; the factorization only uses Haar invariance for each fixed
`g_i`. Every direction-i plaquette still contains two factors
linear in the real quaternion coordinates, each either `g_i` or
its conjugate. The conditional action remains a positive quadratic
form on `S^3`, including when neighboring signs differ. Consequently
the same bounds hold for the excess `R_epsilon` above these
conditional minima:

```text
E_Wilson R_epsilon <= 6/beta,
E_Wilson exp(s beta R_epsilon) <= (1-2s)^(-3),  0<=s<1/2.
```

The reference site and profiles are fixed in this assertion.
Unlike the uniform profile, the resulting coordinate family is
not asserted to be reference-site independent or gauge invariant.

For the explicit witness, choose `epsilon_1=epsilon_2=sigma(x_0)`
and `epsilon_0=epsilon_3=+1`. Then `A=1`. On the first two
nontrivial directions the conditional matrices, divided by `f^3`,
become respectively

```text
diag(0,4+2fu,4,4+2fu),
diag(0,4,4+2fu,4+2fu).
```

Their minima are zero, whereas the other two directional excesses
remain zero at the witness. The resulting excess is

```text
R_epsilon(U)=4f^3 u+2f^4 u^2,
S(U)<=2 R_epsilon(U).
```

Thus this prescribed profile detects the curvature missed by the
uniform one. The last comparison is proved for this witness
family, not for arbitrary fields.

It also controls the witness's actual quadratic coefficient:
`sum_X |tau^2 Q2_12(X)|^2<=4f^4 tau^4`, while
`R_epsilon>=2f^4 sin(tau)^4`. Therefore that squared norm is at
most `(pi^4/32) R_epsilon` for `0<tau<=pi/4`. This comparison is
again confined to the explicit family; it is not a predictor
bound under the unrestricted Wilson law.

Selecting a profile after inspecting the field has a quantifiable
cost. For any predetermined catalog of `M>=1` profiles (or fixed
profile/reference-site choices), the exponential bound and a sum
over the catalog imply

```text
E exp(s beta max_(r<=M) R_r) <= M (1-2s)^(-3),
E max_(r<=M) R_r <= [4 log M+12 log 2]/beta,
P(max_(r<=M) R_r >= v/beta) <= 8M exp(-v/4).
```

The second and third displays use `s=1/4`; no independence is
needed. Any field-dependent selection from that catalog is bounded
by its maximum. An unrestricted catalog has exponentially many
sign choices in the lattice volume, so this argument can lose
volume uniformity. No small catalog capturing the required
predictor curvature with compatible constants has been proved.
These globally supported variations also do not establish spatial
separation decay or stability under the non-Wilson evolved law.

The [residual diagnostic](../../scripts/probe_yang_mills_directional_residual.py)
and [record](../../data/yang_mills_directional_residual_diagnostic.json)
check 13 exact-form matrix cases, an independent four-dimensional
energy sum, the original roll jets at periods `18,30,3060`, direct
frame-bond contractions, and a separate Fourier-kernel check.
The mean coefficients above use rational roll sums. The record
also tests the matching profiles and arbitrary sign profiles on
a four-dimensional lattice. Six rational-quaternion certificates
independently recover all matrix entries, their exact minimum
eigendirections, zero excess, and the positive mean curvature;
the zero-excess assertion does not rely on floating-point rounding.
The universal probability statements
and deterministic obstruction are written arguments, not Lean
proofs. No Wilson-weighted predictor estimate or mass gap is
claimed by these calculations.

### Small fixed profile catalogs have exact blind fields

The profile remedy has a dimension obstruction, even when every profile
may depend on all four lattice coordinates. At `L=3,J=4`, on a fine torus
of side `f=3c` with even `c>=4`, fix `M` profile tuples with the same
reference site at the origin. If

```text
2M < d=(c^2-4)/2,
```

there are arbitrarily small nonzero fields for which **every catalog
excess is exactly zero**, while the original predictor's quadratic
face `(1,2)` coefficient has a strictly positive spatial mean in color
`t3`. This is an analytic obstruction to a deterministic comparison
with this catalog. It is not a lower bound for a Wilson expectation,
an obstruction to every adaptive construction, or a mass-gap result.

**The field space.** Let `b` be a real function on the transverse coarse
torus `(Z_c)^2`, with `b(-X)=-b(X)`. Inversion has four fixed points,
so this real vector space has dimension `d`. Lift it to a field constant
on centered blocks of side three:

```text
k(n)=floor((n+1)/3) mod c,
theta(x)=b(k(x_0),k(x_3)),
U_0=U_3=1,  U_1=exp(theta t1),  U_2=exp(theta t2).
```

The lift remains odd and has `theta(0)=0`. Thus the reference links
are all identity, and a direction-i profile varies these links as
`U_i(x) q^(epsilon_i(x))`. There is no moving reference quaternion
in the calculation below.

**Only two conditional gradient components per tuple survive.**
Write `M_i(theta)` for its conditional quadratic action matrix and
`Delta_j v(x)=v(x+e_j)-v(x)`. Its first-row imaginary part vanishes
identically for `i=0,3`. For `i=1,2`, only color-i can survive; its
entry is exactly

```text
F_(epsilon,i)(theta)
 = (1/2) sum_x sum_(j=0,3) Delta_j epsilon_i(x) sin(Delta_j theta(x))
   + 2 sum_x epsilon_i(x) sin(theta(x))^3 cos(theta(x)).
```

This identity allows arbitrary four-dimensional profiles. Terms in
the other colors cancel after summing in directions one and two,
because `theta` is independent of those coordinates. The two functions
displayed above are continuous and odd in `b`.

Combine all `2M` functions into `F: R^d -> R^(2M)`. On each sphere
`||b||_2=rho>0`, the inequality `2M<d` and the odd-map form of the
Borsuk--Ulam theorem give a zero of `F`. One can pad the target with
zeros to dimension `d-1`; an odd map from `S^(d-1)` to `R^(d-1)`
must vanish. The topological input is the standard theorem, for
example [Michael Taylor, Corollary 1.3](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/11/borsuk.pdf).
This use does not require the linearized constraints to have full rank.

**These stationary points are conditional global minima.** Let `B_i`
count edges `(x,x+e_j)`, `j!=i`, on which `epsilon_i` changes sign.
At the identity field,

```text
M_i(0)=2 B_i diag(0,1,1,1).
```

If `B_i>0`, its imaginary block has a strictly positive gap above
the real coordinate. Continuity preserves that gap for all `b` in
a sufficiently small ball. At a zero of `F`, the first-row cross
terms vanish, so the real coordinate is still a global minimum
eigendirection. The ball can be chosen for the whole finite catalog.

The degenerate case `B_i=0` needs a separate argument: its profile
depends only on `x_i`. For `i=1,2`, the gradient-face actions are
independent of `q`. In the remaining commutator action, oddness of
`theta` removes the mixed entries. The two diagonal coefficients
are `2 sum sin(theta)^4` and `2 sum sin(theta)^2 cos(theta)^2`;
the real coordinate has the first, smaller value when
`||theta||_infinity<pi/4`.
For `i=0,3`, the excess matrix is
`diag(0,2C_i,2C_i,4C_i)`, where
`C_i=sum_x sin(theta(x+e_i)) sin(theta(x))`. For any real field `r`
constant on blocks of side three,

```text
sum_x r(x+e_i)r(x)
 = sum_x r(x)^2 - (1/2)sum_x (Delta_i r(x))^2
 >= (1/3)sum_x r(x)^2,                         i=0,3.
```

Indeed only one in three edges crosses a block boundary, and the
coarse difference squared norm is at most four times the coarse
squared norm. Apply this to `r=sin(theta)` to get `C_i>=0`.
Consequently these degenerate coordinates also have zero excess.
This completes the passage from the odd-map zero to
`R_epsilon(U)=0` for every catalog member.

**The original predictor remains nonzero.** Its first frame response
for this field has the form

```text
phi(y)=-T_x(y_0,y_3)(y_1 t1+y_2 t2),
T_x = theta(x+y)/3
      + [average_(z_0) theta(x+(z_0,y_3))
         +average_(z_3) theta(x+(y_0,z_3))]/6
      + average_(z_0,z_3) theta(x+(z_0,z_3))/3.
```

Here patch averages use the original uniform coordinates `-R,...,R`.
The coefficients are the probabilities for the active direction to
occur before, between, or after the two transverse directions in
the original route permutation. The center and original roll mean
of `phi` vanish. Along transverse bonds the source and target
frame vectors are parallel; along directions one and two the
remaining cross terms are odd in the other coordinate. Thus the
whole quadratic frame bond is zero and the first recentering
generator is zero, as in the preceding one-coordinate example.

The original raw roll yields

```text
Q2_12(X)=18 h(X_0,X_3)^2 t3,
h=(kappa tensor kappa)*b,
kappa(-1)=5/27, kappa(0)=17/27, kappa(1)=5/27.
```

This stencil follows from the exact original weights on `-4,...,4`
and the centered three-site blocks. Its one-dimensional multiplier
`(17+10 cos K)/27` is at least `7/27`. Consequently

```text
average Q2_12 >= 18 (7/27)^4 average b^2 > 0
```

in color `t3`. The linear face coefficient vanishes. At each fixed
geometry, the earlier analytic Taylor bridge has a remainder uniform
over the finite-dimensional unit sphere. Taking `rho` small therefore
also gives nonzero mean curvature for the full predictor, even though
the chosen zero of `F` can change with `rho`. This application has not
been formalized in Lean. The exact coefficient calculation already
obstructs the corresponding quadratic comparison.

Thus no finite constant can bound this predictor quantity by a
maximum or sum of the catalog excesses under the stated dimension
condition. To escape this obstruction with a common reference site
requires at least `(c^2-4)/4` profile tuples. That is a necessary
condition only. Allowing a different fixed reference site for each
tuple does not remove the fixed-size obstruction: impose the extra
linear equations `theta(reference_r)=0`. They cost at most `M`
dimensions, so the same proof applies whenever `3M<d`. Neither
statement covers a reference frame chosen freely from the field.

**Checks and scope.** The
[diagnostic](../../scripts/probe_yang_mills_profile_nullspace.py) and
[record](../../data/yang_mills_profile_nullspace_diagnostic.json)
first construct exact rational null vectors of the linear constraints
for catalogs of sizes `2,5,8` and coarse sides `4,6,8`. Along these
fixed rays, excess is `O(tau^6)` while the squared quadratic predictor
is a positive multiple of `tau^4`. Direct conditional matrices verify
the exact gradient formula and the sixth-order coefficients.
Nine numerical continuations then solve the nonlinear gradient
equations with a fixed nonzero nullspace component. Their residuals
are below `2.9e-13`; these approximations are not exact zero certificates.
Exact existence comes from the separate topological argument above.
Twelve separately reconstructed full four-dimensional conditional matrices check
uniform, longitudinal, and unrestricted profiles, including the
degenerate case. The random-profile formula error is below `1.5e-11`.

The three finite examples can be repeated at fine period `6120`,
which preserves their equations and mean coefficients and satisfies
`100(R+1)<=6120`. This verifies that patch buffer only, not every
selected-history hypothesis. The theorem itself works at arbitrary
even coarse periods under its dimension inequality.

**A probability-weighted alternative remains.** One need not pay the
worst-case `log M` if the selected profile has low average information
cost. Let `pi_r` be a fixed positive prior on a finite catalog and
`nu_U(r)` any field-dependent probability distribution. Jensen's
inequality gives the pointwise variational bound

```text
s beta sum_r nu_U(r) R_r(U)
 <= KL(nu_U || pi) + log sum_r pi_r exp(s beta R_r(U)).
```

Using the individual genuine Wilson exponential bounds and Jensen
again proves

```text
E_Wilson sum_r nu_U(r) R_r(U)
 <= [E_Wilson KL(nu_U || pi) - 3 log(1-2s)]/(s beta),  0<s<1/2.
```

This is a proved selection-cost inequality, not a proved low-cost
selection rule. It leaves two substantive tasks: identify profiles
that capture the required predictor under the actual law, and bound
their information cost uniformly in volume with constants compatible
with the coupling budget. Evolved-law stability and physical decay
remain separate obligations. The exact blind fields invalidate the
small-catalog deterministic shortcut, but do not settle these
probability-weighted questions or prove the Yang--Mills mass gap.

### Localized fibers: linear, aligned, and spectrally controlled cases

Allowing a prescribed profile to take values in `{-1,0,+1}` localizes
the coordinate change: links with value zero stay fixed. Choose an
active reference link with sign `+1`, set `g=U_reference`, and write
`U_x=A_x g^(epsilon(x))` for links in one spatial direction. The same
Haar factorization as before holds, with the reference residual fixed
to identity. The profile and reference link are fixed before sampling.

A plaquette can now contain zero, one, or two variable factors. After
conditioning on the residual links and all other directions, its full
action is consequently an affine quadratic function on the quaternion
sphere:

```text
S(q)=q^T A q-ell^T q+c,       |q|=1,
R(q)=S(q)-min_(|p|=1) S(p) >= 0.
```

Constants may be absorbed into `A` on the sphere. A general such fiber
is not covered by the previous homogeneous Bingham estimate. The
following bounds cover genuine useful subclasses; a universal
coefficient-independent bound for the general case is still unproved.

**Linear fibers have a uniform bound at every background.** If each
plaquette meets at most one active link, `A` is scalar and the excess,
after an orthogonal change of quaternion coordinates, is
`R(q)=kappa(1-q_0)` with `kappa>=0`. For normalized Haar measure on
`S^3`, `x=1-q_0` has density proportional to `x^(1/2)(2-x)^(1/2)` on
`[0,2]`. Under the tilt `exp(-beta kappa x)`, this is a Gamma density
of shape `3/2` multiplied by the nonincreasing factor
`(2-x)^(1/2) 1_(x<=2)`. The elementary covariance inequality for an
increasing and a decreasing function therefore gives

```text
beta E_conditional R <= 3/2,
E_conditional exp(s beta R) <= (1-s)^(-3/2),       0<=s<1.
```

The zero-staple case has `R=0`. The second inequality follows by
integrating the first along the temperature parameter in the partition
function, keeping the fiber coefficients fixed. Both estimates are
uniform in the number of links controlled by the single quaternion.

On an even periodic lattice, any subset of a fixed direction and
fixed transverse parity has the one-active-link property. This is
the geometry already formalized for the repository's independent
colors; see [WilsonParallelColors](../../UnifiedTheory/Clay/YangMills/WilsonParallelColors.lean).
Here several selected links may share one quaternion coordinate,
with their residuals conditioned upon. The estimate is not a new
claim that independent-color mixing solves weak-coupling dynamics.
The existing [variance factorization](../../UnifiedTheory/Clay/YangMills/WilsonParallelPoincare.lean)
requires `beta<1/36`; these conditional estimates do not remove that
restriction from the factorization theorem.

**Aligned quadratic-plus-linear fibers also have a uniform bound.**
For any `a_1,a_2,a_3,b>=0`, let

```text
V(q)=sum_(i=1,2,3) a_i q_i^2+b(1-q_0).
```

Its minimum is zero. Under density proportional to `exp(-beta V)`,

```text
beta E V <= 9/2,
E exp(s beta V) <= (1-s)^(-9/2),                 0<=s<1.
```

Here is a proof of the first estimate; the partition-function
argument again gives the second. Absorb `beta` into the coefficients.
For each `i`, condition on the other two imaginary coordinates. The
remaining pair `(q_0,q_i)` is a uniformly parameterized circle of
some radius `r`, tilted by
`exp(-a_i r^2 sin(theta)^2+b r cos(theta))`. Folding by the sign of
`cos(theta)` changes the linear tilt to `cosh(b r |cos(theta)|)`.
This factor increases with `|cos(theta)|`, whereas `sin(theta)^2`
decreases. The earlier circle estimate then gives
`E(a_i q_i^2)<=1`. Summing gives a quadratic contribution at most 3.

For the linear contribution, condition instead on `x=|q_0|`.
Integrating the imaginary direction produces the factor

```text
g(x)=average_(n in S^2) exp(-(1-x^2) sum_i a_i n_i^2),
```

which is nondecreasing in `x`. The conditional signed mean is
`E(q_0 | x)=x tanh(bx)`, also nondecreasing. Multiplication by `g`
can therefore only increase the mean of `q_0` relative to the pure
linear tilt. The proved Gamma comparison bounds the remaining
linear energy by `3/2`. This establishes `3+3/2=9/2` without an
alignment approximation or a numerical integration premise.

**Every exactly flat background gives this aligned form.** This
includes arbitrary gauge transforms and nontrivial flat holonomies,
not only links equal to identity. Let `q_*` be the reference value
of a field whose incident plaquettes all have identity holonomy.
A face with one variable link has action `1-q_*^T q`: it is linear,
nonnegative, and vanishes at `q_*`. A face with two variable links
has action `q^T K_p q`, where `K_p` is positive semidefinite and
`K_p q_*=0`, because it is a homogeneous quadratic form nonnegative
on the whole sphere and zero at that point. Thus the full varying
action is

```text
q^T K q+N_1(1-q_*^T q),        K>=0, K q_*=0,
```

where `N_1` counts the one-variable faces. Rotate `q_*` to the real
axis and diagonalize `K` on its orthogonal complement to obtain
the preceding aligned form. No globally compatible flat comparison
field or trivial-holonomy assumption is needed for this statement.
It describes a fiber whose frozen residuals admit such a flat field;
it is not a claim that typical finite-beta fields are exactly flat.

**General fibers have an exact shifted-matrix representation.**
The global minimization theorem for a quadratic on a sphere gives
a minimizer `q_*` and scalar `mu` such that

```text
H=A+mu I >= 0,      H q_*=ell/2,
R(q)=(q-q_*)^T H (q-q_*).
```

See [Hager, Lemma 2.1](https://people.clas.ufl.edu/hager/files/sphere.pdf)
for the minimization criterion; the last identity follows by
expansion and `|q|=|q_*|=1`. The semidefinite case must be retained.
A positive-semidefinite `H` by itself is not the aligned hypothesis.

There is also a uniform bound for every shifted matrix of rank at
most two, without alignment. Project `q` onto any two-dimensional
subspace containing the range of `H`. The projection of uniform
`S^3` measure is uniform on the unit disk `D`; the projected minimizer
`alpha` belongs to `D`. The excess becomes a nonnegative quadratic
form `W(y)` centered at `alpha`. For `0<t<=1`, the contraction
`T_t(y)=alpha+t(y-alpha)` maps `D` into itself, has Jacobian `t^2`,
and satisfies `W(T_t(y))=t^2 W(y)`. Hence

```text
Z(beta) >= t^2 Z(beta t^2),
beta E_conditional R <= 1,
E_conditional exp(s beta R) <= (1-s)^(-1),       rank(H)<=2.
```

The first inequality follows by integrating over the contracted
disk. Its derivative at `t=1` gives the energy bound, and taking
`t=sqrt(1-s)` gives the exponential bound directly. This includes
singular matrices and minimizers whose disk projection lies on the
boundary. It does not resolve arbitrary shifted rank-three matrices
or supply a uniform bound as a general full-rank matrix degenerates.

If `H` is positive definite with `k=lambda_max(H)/lambda_min(H)`,
comparison with the pure linear reference gives the rigorous bounds

```text
beta E_conditional R <= (3/2) k^(5/2),
E_conditional exp(s beta R) <= k^(3/2) (1-s)^(-3/2).
```

More generally, suppose `l W<=R<=r W`, `0<l<=r`, where an aligned
reference `W` has the same zero and satisfies `t E_(tW) W<=C` for
all `t>0`. Then

```text
beta E_(beta R) R <= C (r/l)^(C+1),
E_(beta R) exp(s beta R) <= (r/l)^C (1-s)^(-C).
```

To verify this, write `Z_W(t)=integral exp(-tW)`. Integrating the
energy bound gives `Z_W(t_1)/Z_W(t_2)<=(t_2/t_1)^C` when
`0<t_1<=t_2`. Bound the numerator of the energy expectation by
`r integral W exp(-beta l W)` and the denominator from below by
`Z_W(beta r)`. The exponential estimate follows from the same
comparison of partition functions. One may use `C=3/2` for an
isotropic reference or `C=9/2` for the more general aligned reference.

These comparisons provide a computable neighborhood of the flat
case without paying an exponential factor in `beta` for perturbing
the action. For instance, after rotating the minimizer to the real
axis, write `H` in real/tangential blocks with real entry `h>0`.
Set the cross block to zero and replace each tangential eigenvalue
`d_i` by `max(d_i,h)`, obtaining `H_0`. Its reference potential is

```text
W(q)=2h(1-q_0)+sum_i max(d_i-h,0) q_i^2.
```

The smallest and largest eigenvalues of `H_0^(-1/2) H H_0^(-1/2)`
give `l,r`. At an aligned flat fiber with `N_1>0`, both equal one.
For nearby positive-definite fibers they remain close to one. If
the lower eigenvalue vanishes, this comparison does not supply a
finite constant; it must not be silently replaced by one.

**The remaining probability estimate is explicit.** Let `Gamma_K`
be the event, measurable in the frozen fiber variables, that `H`
is positive definite and its eigenvalue ratio is at most `K`.
If `N` is the number of faces touched by this fixed profile, then
`0<=R<=2N`. The actual finite Wilson law therefore satisfies

```text
E_Wilson R <= (3/(2 beta)) K^(5/2)
                         +2N P_Wilson(Gamma_K^c),
E_Wilson exp(s beta R)
 <= K^(3/2)(1-s)^(-3/2)+exp(2s beta N) P_Wilson(Gamma_K^c).
```

These displays alone do not bound the exceptional probability.
For profiles with no one-variable faces an exactly flat fiber may
already have singular `H`, so this particular event need not be
typical. The homogeneous Bingham result still covers that separate
case. The fixed-geometry argument below supplies an exceptional-fiber
estimate when there are boundary faces. Controlling the predictor by
these excesses, extending estimates to the evolved law, and obtaining
physical separation and spectral decay remain additional tasks.

**Fixed localized geometry admits an actual-Wilson bound.** Suppose
the profile is supported in a fixed cell, all its touched plaquettes
and their vertices lie in that cell, and `N_1>0`. Let `N_f` count its
touched faces. There are constants `C_profile<infinity`, `s_profile>0`,
and `M_profile<infinity`, depending on this finite geometry, such that
on the sufficiently large compatible tori specified below,

```text
E_Wilson(beta) R <= C_profile/beta,
E_Wilson(beta) exp(s_profile beta R) <= M_profile,       beta>=1.
```

This conclusion concerns the actual original Wilson law. It does not
assume a coefficient-independent theorem for all affine quadratic
sphere distributions. Here is the argument, including the source of
its nonconstructive geometry constant.

Discard the action terms independent of `q`, which change neither
`R` nor `H`. The finitely many links in the touched faces range over
a compact space. Their fiber coefficients depend continuously on those links,
including the residual coordinate change at the fixed reference link.
Let `Q` be the sum of squared plaquette chords on those faces. On the
closed set `Q=0`, the flat-fiber argument gives a unique minimizer
`q_*`, with

```text
H=K+(N_1/2) I,       K>=0, K q_*=0.
```

In particular `H` is strictly positive definite with a uniform lower
eigenvalue `N_1/2`. In a neighborhood of this flat set the minimizer
and shifted matrix vary continuously. For clarity, global minimizers
of convergent coefficients must approach the unique limiting
minimizer by compactness. The positive tangent Hessian gives local
uniqueness; the Lagrange multiplier and `H` then converge as well.

The aligned reference can be defined without choosing a discontinuous
coordinate frame. Put `P=I-q_*q_*^T`, `h=q_*^T H q_*`, and

```text
H_0=h I+(P H P-h P)_+,
```

where the subscript denotes the positive part of a symmetric matrix.
This equals the real/tangential construction above. It is continuous
there, positive definite, and equals `H` on the flat set. Consequently
the relative eigenvalue ratio `k_rel` tends to one at every flat fiber.
Fix any `K_rel>1`. Compactness yields a number `delta>0` such that

```text
Q<=delta  implies  H>0 and k_rel<=K_rel.
```

Equivalently, if no such delta existed, a sequence with `Q->0` and
bad relative spectra would have a convergent subsequence to a flat
configuration, contradicting continuity and `k_rel=1` there. This
delta depends only on the fixed finite incidence pattern and profile.
It is independent of beta and of the size of an ambient torus in
which that local pattern embeds without identifications. This compactness
argument does not evaluate it; an explicit replacement is derived below.

Call the good relative-spectrum event `Gamma`; it depends only on
the frozen fiber variables. The inclusion just proved holds for
every current fiber coordinate, so `Gamma^c` implies `Q>delta` under
the actual law as well. Enclose the faces in a cell of width `ell`.
For torus side `N` with `N/ell` an even positive integer and
`N>=12ell^4`, the earlier
[chessboard energy estimate](#local-wilson-energy-from-chessboard-reflection-and-a-boundary-budget)
gives, at any fixed `0<a<1/2`,

```text
P_Wilson(Gamma^c) <= K(ell,a) beta^(1/2) exp(-a delta beta).
```

Only the containing local energy observable must meet the
chessboard gauge-invariance and locality hypotheses. The spectral
event itself need not be gauge invariant, because it is bounded
by that energy event. The argument retains arbitrary pure-gauge
representatives and flat holonomies rather than assuming links
close to identity in a prescribed gauge.

Use the aligned comparison with `C=9/2`. On `Gamma`, the conditional
energy is at most `C K_rel^(C+1)/beta`; everywhere, `R<=2N_f`.
Define the finite elementary supremum

```text
B_p(z)=sup_(t>=1) t^p exp(-zt)
      = exp(-z)                         if z>=p,
        (p/(e z))^p                    if 0<z<p.
```

Then an admissible constant in the first asserted estimate is

```text
C_profile=C K_rel^(C+1)+2N_f K(ell,a) B_(3/2)(a delta).
```

For the exponential estimate choose
`s_profile=min(1/2,a delta/(4N_f))`. Split over the same frozen event,
use the conditional partition comparison on `Gamma`, and use
`exp(s_profile beta R)<=exp(2s_profile beta N_f)` elsewhere. This gives

```text
M_profile=K_rel^C (1-s_profile)^(-C)
          +K(ell,a) B_(1/2)(a delta/2).
```

All constants are finite, with the stated period condition. This
compactness argument alone gives no quantitative dependence on the
support or boundary-to-volume ratio. The next section supplies that
missing threshold and a bound for a growing family of cubic probes.
This closes a fixed-geometry, original-Wilson localized-excess
moment estimate; it does not close a uniform renormalization
iteration or give exponential decay in physical time. The required
comparison between predictor curvature and these localized excesses
remains unproved.

The [localized-fiber diagnostic](../../scripts/probe_yang_mills_localized_fiber.py)
and [record](../../data/yang_mills_localized_fiber_diagnostic.json)
check nine semicircle/Gamma integrals against Bessel formulas,
25 conditional-circle integrals, ten anisotropic aligned sphere
integrals, and five global quadratic minima including degenerate
cases. Nine shifted rank-at-most-two cases compare independent disk
and sphere parametrizations. Eighteen full-lattice fibers reconstruct their affine
quadratic actions directly from quaternion plaquettes, including
identity, arbitrary pure-gauge, nontrivial flat-holonomy, nearby,
and Haar backgrounds. Independent localized profiles stay linear
even in the Haar tests. The polynomial fitting error is below
`1e-12`; 36 conditional sphere integrations check the appropriate
proved bounds. These are algebraic and numerical checks of the
written argument, not a numerical evaluation of the compactness
threshold, a Lean certificate, a proof of a general nonaligned
uniform bound, or a Yang--Mills mass-gap proof.

### An explicit plaquette threshold and a growing cubic-probe bound

For a prescribed localized profile in one link direction, let `N_1>0`
and `N_2` count touched faces with respectively one and two active links.
`N_2` counts all two-active-link faces, including equal signs. Put

```text
b=N_1,    D=N_1+4N_2,
Q=sum_(touched p) chord(U_p)^2,
delta_*=N_1^2/[576(N_1+4N_2)].
```

Then `Q<=delta_*` implies that the actual shifted conditional matrix
is positive definite and that its ratio relative to the canonical
aligned reference is at most `359/191<2`. This replaces the preceding
compactness threshold with an explicit expression in the face counts.
It requires no assumption that the links themselves are close to
identity in a fixed gauge.

**Flatten each face in the parameter, without changing the law.**
Rotate the quaternion parameter so its current value is `e_0=1`.
For a touched face let `P_p(q)` be its holonomy as a function of this
parameter, and write `w_p=P_p(e_0)`. Define an auxiliary polynomial
by replacing its holonomy with `P_p(q) w_p^(-1)`. This is a comparison
of functions on the fiber, not a change to the Wilson configuration,
Haar measure, or interactions. The auxiliary holonomy equals one at
`e_0` and preserves the number of variable quaternion factors.

For one-variable faces the auxiliary action is `1-q_0`. For
two-variable faces it is a nonnegative homogeneous quadratic form
vanishing at `e_0`. The auxiliary sum therefore has the aligned form

```text
S_0(q)=q^T K q+b(1-q_0),       K>=0, K e_0=0.
```

Let `d_p=|w_p-1|`, and sum these defects separately:
`eta_1=sum_(one-variable p) d_p`,
`eta_2=sum_(two-variable p) d_p`. The difference of each original
and auxiliary action is bounded in absolute value by `d_p` on
the unit sphere, since quaternion multiplication preserves the norm.
Its degree and parity are retained. Consequently the original action
can be written, up to a constant, as

```text
S(q)=S_0(q)+q^T E q-d^T q,
||E||<=eta_2,       |d|<=eta_1.
```

For the quadratic part this follows from the spectral norm of a
symmetric quadratic form; for the linear part it is the Euclidean
coefficient norm. Set

```text
u=2eta_2+eta_1,       alpha=u/b.
```

Weighted Cauchy--Schwarz gives `u^2<=(N_1+4N_2)Q`. Thus the stated
energy threshold guarantees `alpha<=1/24`.

**Control the actual minimizer and its shifted matrix.** Let `z`
be any global minimizer of `S` on the sphere and put `r_0=|z-e_0|`.
The perturbation has Lipschitz constant at most `u` on the sphere.
Comparison with `S(e_0)` therefore gives

```text
z^T K z+(b/2) r_0^2 <= u r_0,
r_0<=2alpha,       z_0>=1-2alpha^2.
```

Stationarity gives
`H z=(b e_0+d)/2`, where `H=K+E+mu I`. Taking its real component
and using `K e_0=0` yields

```text
mu z_0=b/2+d_0/2-e_0^T E z,
|mu-b/2| <= b(alpha/2+alpha^2)/(1-2alpha^2) <= u.
```

The last inequality holds already for `alpha<=1/4`. Hence
`H>=(b/2-3u/2)I>0` in the range used here. Expansion of the action
shows `S(q)-S(z)=(q-z)^T H(q-z)`, so the minimizer is unique.

In coordinates with `z` as the real axis write
`H=[[h,v^T],[v,C_t]]`. The preceding estimates imply

```text
h >= (b/2)(1-alpha-2alpha^2),
h <= b/2+u/2,
|v| <= 3u/2,
C_t >= (b/2-3u/2) I.
```

For example, the cross term is the tangential projection of
`(b e_0+d)/2`; its norm is bounded using `|z-e_0|<=2alpha`.
The canonical aligned matrix replaces `v` by zero and raises each
eigenvalue of `C_t` below `h` up to `h`. That last change has norm
at most `2u`. Therefore

```text
||H-H_0|| <= 7u/2,        H_0>=h I,
||H_0^(-1/2) H H_0^(-1/2)-I||
 <= 7alpha/(1-alpha-2alpha^2) <= 84/275.
```

The relative eigenvalue ratio is thus at most
`(1+84/275)/(1-84/275)=359/191<2`, as asserted. The proof avoids a
factor of `||K||` when moving the minimizer, which would otherwise
worsen the dependence on the number of interior faces.

Although the comparison used coordinates centered at the current
parameter, the relative spectrum of the canonical `H,H_0` is
invariant under orthogonal changes of parameter. The good event
therefore still depends only on the frozen fiber coefficients.
The auxiliary face flattening is used solely to show that small
actual plaquette energy implies this event. Conditional integration
uses the original action and the canonical reference at its minimizer.

**Uniform constants in a specified growing-probe regime.** Select
all links in one direction whose bases lie in a cube of `r^4` sites,
`r>=1`, with any prescribed signs and a positive reference sign.
No signs may be selected freely after observing the field. Counting
faces in the three transverse directions gives

```text
N_1=6r^3,        N_2=3(r-1)r^3,        N_f=3(r+1)r^3,
delta_*=r^3/[96(2r-1)] >= r^2/192.
```

All vertices of the touched faces fit in a cell of width `ell=r+2`.
Choose compatible torus side `N` with `N/ell` an even positive
integer and `N>=12ell^4`. A conservative explicit conclusion is

```text
beta >= 2^23 r^2  implies
  beta E_Wilson R < 205,
  E_Wilson exp(s_r beta R) < 24,

s_r=1/[4608(2r-1)(r+1)].
```

Here is the budget calculation, to distinguish the statement for
all r from finite numerical checks. Use the preceding chessboard
estimate with `a=1/4`, and write `z=delta_*/4`. Its constant satisfies
`log K(ell,1/4)<41ell^4`: in the displayed one-link constants above,
`c>1/20`, `C<4`, `24^(3/2)<120`,
`log(C 2^(3/2))<3`, and `log(24^(3/2)/c)<8` suffice.
Since `ell<=3r`, the exceptional probability is bounded by

```text
exp(3321r^4) beta^(1/2) exp(-z beta),       z>=r^2/768.
```

The bad-event contribution to `beta E R` is at most
`2N_f K beta^(3/2) exp(-z beta)`. Its logarithm decreases with beta
above the stated onset. At `beta=2^23 r^2` it is bounded above by

```text
75/2 + 7 log r - (22805/3) r^4 < 0.
```

For the exponential estimate choose exactly
`s_r=z/(4N_f)`. After paying `exp(2s_r beta N_f)`, the bad-event
contribution is at most `K beta^(1/2) exp(-z beta/2)`. Its logarithm
also decreases above onset and there is at most

```text
23/2 + log r - (6421/3) r^4 < 0.
```

Thus each bad contribution is less than one, uniformly in r and
the allowed torus sizes. On the frozen good event the conditional
comparison gives energy at most `(9/2)2^(11/2)=144sqrt(2)` and
exponential moment at most `2^(9/2)(1-s_r)^(-9/2)`.
The former plus one is below 205. Since `s_r<=1/9216`, Bernoulli's
inequality gives `(1-s_r)^9>=1023/1024`; the latter plus one is
below 24. This proves the two common constants.

The large onset constant is deliberately conservative. In this
initial estimate the source coefficient is of order `r^(-2)`,
and the coupling must dominate `r^2`. A later
[energy-weighted refinement](#energy-weighted-exceptions-and-a-common-bare-wilson-source)
gives a common source under the parity-volume hypotheses below.
These local coefficients are not physical decay rates. Applying
the result to the submitted predictor would still require a
predictor/excess comparison and preservation under the evolved
law. Inspection of `Calendar.Fits` and `Schedule.Gentle` does not
supply these conditions for arbitrary patch-radius probes from the
stated patch buffer and logarithmic mesh condition alone. The next
variant removes the cell-divisibility restriction and permits a
more specific application to the logarithmic cover size.

**A fixed parity partition removes divisibility by r+2.** Suppose
only that `4` divides the torus side `N`. Group the local plaquettes
by their base-site residue in `(Z_2)^4`. For each of these 16 groups,
the two-site cells rooted at those bases have disjoint vertex sets
and belong to a translated full tiling. All six oriented faces
based at a site fit inside its cell. Put each local face into the
group of its base, and combine faces with the same base into one
cell observable.

Apply Holder with 16 factors, and within each factor apply the
actual chessboard inequality to the occupied cells. Pull each
observable back by the actual reflection copy map; its reflected
plaquette subset still lies inside the base two-site cell. Thus
every chessboard root has the earlier bound
`K(2,a) beta^(96/N)`. If `M` is the number of occupied base sites,
then `M<=N_f`, and this proves

```text
E_Wilson exp((a/16) beta Q)
 <= K(2,a)^(M/16) beta^(6M/N),       0<a<1/2.
```

No independence of these translated partitions or their events is
assumed. At `a=1/4`, using `log K(2,1/4)<41*16`, a convenient
consequence for `N>=12N_f` is

```text
E_Wilson exp(beta Q/64) <= exp(41N_f) beta^(1/2).
```

This supplies the same exceptional-fiber reduction on any such
torus of side divisible by four. For cubic profiles, the common
constants 205 and 24 continue to hold under

```text
beta>=2^23 r^2,       4 divides N,       N>=36(r+1)r^3,
beta E_Wilson R < 205,
E_Wilson exp(tilde_s_r beta R) < 24,
tilde_s_r=1/[73728(2r-1)(r+1)].
```

The smaller source coefficient is `tilde_s_r=delta_*/(256N_f)`.
For completeness, with `z=delta_*/64>=r^2/12288`, the logarithms
of the two bad contributions at the same beta onset are now bounded
by

```text
75/2 + 7 log r - (1310/3) r^4 < 0,
23/2 + log r - (286/3) r^4 < 0,
```

respectively. Both decrease above onset. The good-event bounds are
unchanged and `tilde_s_r<=1/9216`, so the preceding estimates by
205 and 24 apply. This proves the variant without requiring a
growing cell width to divide the period.

**Application to the selected history's bare logarithmic covers.**
The inspected contracts in `YM/RG/History.lean` and
`YM/Lattice/Scale.lean` give

```text
x_m=hatBeta(m)=bar+slopeConstant*scale(m) -> infinity,
r_m=coverSize(m)=ceil((log x_m)^2),
beta_(N,p,m)>=x_m/2                    for m<=N,
4 divides side(m,p),     side(m,p) -> infinity as p -> infinity.
```

The first limit uses the positive slope constant for the simple
gauge group. The beta bound is `Selected.represents` followed by
`Conv.band`. If `log x_m>=40`, then `r_m<=2(log x_m)^2` and

```text
x_m >= 2^26 (log x_m)^4,
beta_(N,p,m) >= 2^23 r_m^2.
```

Indeed `exp(t)/t^4` is increasing for `t>=40`, and at 40 the
required inequality already follows from `e>8/3`. Thus the new
coupling onset holds uniformly in depth `N>=m` and period index p
on a sufficiently deep selected-history tail.

The measure is the original Wilson law at the bare endpoint
`N=m`, by `Selected.starts`. For each such deep m, the size
condition `side(m,p)>=36(r_m+1)r_m^3` holds for all sufficiently
large p. The parity variant therefore gives the two actual-Wilson
bounds, with common constants 205 and 24, for fixed prescribed
profiles on these bare cover-size cubes. The permitted exponential
coefficient is still `tilde_s_(r_m)` and decreases with m.

This is a concrete bare-input application of the represented
history, not an application to the generally non-Wilson law at
levels `m<N`. It neither proves the required predictor comparison
nor transports the estimate through the blocking map. It also
does not identify an auxiliary source coefficient with a positive
mass or a physical imaginary-time decay rate.

The [quantitative diagnostic](../../scripts/probe_yang_mills_quantitative_fiber.py)
and [record](../../data/yang_mills_quantitative_fiber_diagnostic.json)
check 16 anisotropic matrix perturbations, 15 actual localized
quaternion fibers including arbitrary gauge frames, and exact face
counts and disjoint parity-cell placements for 12 cubic geometries.
Ten sampled fibers meet the explicit threshold and satisfy the derived
spectral estimates. An exact rational comparison checks the sufficient
logarithmic-cover onset used in the analytic tail argument. The universal
threshold and all-r budget above are written analytic proofs, not
conclusions inferred from those finite samples or new Lean endpoints.

### Local density costs for transferring the fiber bound

The preceding mean-energy ceiling can first be improved without new
assumptions. On the good frozen-fiber event `Gamma`, the comparison
already proved gives, for `0<=a<1`,

```text
E_(Wilson fiber) exp(a beta R) <= 2^(9/2) (1-a)^(-9/2).
```

At `a=1/2` the right side is 512. Jensen's inequality therefore
gives `beta E(R | frozen)<=18 log 2`. The same bad-event estimate
used above contributes less than one. Thus **14 replaces 205** in
both preceding Wilson cube theorems, including the selected bare
logarithmic covers. Their original exponential-moment bounds remain
valid. This improvement is analytic and has not been replayed in Lean.

There is also a transfer statement that isolates the missing
non-Wilson inputs in local marginals. Fix the prescribed profile and
its anchor, using a fixed Haar coordinate `q` rather than recentering
the coordinate at the observed configuration. Write its conditional
action as

```text
S(q)=q^T A q-ell^T q+c,       Y=(A,ell),
R(q,Y)=S(q)-min_(u in S^3) S(u).
```

Choose a fixed coefficient convention, for example trace-free A;
the constant c does not affect the fiber law. Both Y and q are
measurable functions of the links in the finite touched-face region.
Under the original Wilson probability `mu`, the conditional law
`mu(dq | all frozen variables)` depends only on Y and equals
`exp(-beta S(q)) dq / integral exp(-beta S(u)) du`. Conditioning again
shows that `mu(dq | Y)` is this same law. Consequently one can forget
all other frozen variables. The canonical spectral event Gamma is
Y-measurable, as is its good-fiber moment bound. No full-volume
density comparison is required for the theorem below.

Let `nu` be another probability on configurations whose local `(Y,q)`
marginal is absolutely continuous with respect to that of mu. Define
normalized density ratios and costs by

```text
g(Y)=d nu_Y/d mu_Y,
h_Y(q)=d nu(dq|Y)/d mu(dq|Y),
D_2(nu_Y||mu_Y)=log integral g^2 d mu_Y,
C=E_(nu_Y) [1_Gamma KL(nu(dq|Y)||mu(dq|Y))],
K=E_(nu_Y) [1_Gamma ||h_Y||_(L2(mu(dq|Y))) + 1_(Gamma^c)].
```

In particular `K>=1` and `C<=2 log K`. For the latter inequality,
conditional Jensen gives `KL(h mu||mu)<=log integral h^2 dmu`;
apply Jensen again to the conditional L2 norm, setting that norm
to one off Gamma. Infinite costs are allowed, but give no useful
bound. These are standard entropy and Holder arguments, consistent
with the [Renyi change-of-measure inequalities](https://arxiv.org/abs/1310.6391);
the specialization and constants here are proved directly below.

For a cube of side r, retain the parity theorem's hypotheses

```text
4 divides N,   N>=36(r+1)r^3,   beta>=2^23 r^2,
N_f=3(r+1)r^3,   delta_*=r^3/[96(2r-1)].
```

If the additional frozen marginal cost satisfies

```text
D_2(nu_Y||mu_Y) <= beta delta_*/128,
```

then the following conditional conclusions hold:

```text
beta E_nu R < 2 C+14 <= 4 log K+14,
E_nu exp(s_new beta R) < 5 K+1,
s_new=delta_*/(2048 N_f)=1/[589824(2r-1)(r+1)].
```

The second bound requires finite K; the first can use finite C
without finite K. Uniformly bounded K would therefore transfer both
estimates with constants independent of cube size and torus volume.
The source coefficient is one eighth of the preceding parity
coefficient; it is not a proposed physical mass.

Here is the full budget. Put `z=delta_*/64` and
`L=41 N_f+(log beta)/2`. The Wilson energy tail and the explicit
threshold imply `mu_Y(Gamma^c)<=exp(L-z beta)`. Holder and the
assumed D2 bound give

```text
nu_Y(Gamma^c) <= ||g||_2 sqrt(mu_Y(Gamma^c))
              <= exp(L/2-z beta/4).
```

On Gamma, the elementary entropy inequality
`a E_nu F<=KL(nu||mu)+log E_mu exp(a F)` applied conditionally
with `F=beta R`, `a=1/2`, gives
`beta E_nu(R 1_Gamma)<=2 C+18 log 2`.
For completeness this inequality follows by comparing nu to the
normalized exponential tilt of mu and using nonnegativity of relative
entropy. On the complement, `0<=R<=2N_f`, so the energy contribution
is at most `2 beta N_f exp(L/2-z beta/4)`.

For the exponential moment, conditional Cauchy--Schwarz gives the
good contribution at most
`K 2^(9/4) (1-2s_new)^(-9/4)<5K`.
Indeed `s_new<=1/1179648`, and Bernoulli bounds the fourth power
of its numerical factor by
`512/(1-18s_new)<625`. The bad contribution is at most
`exp(L/2-3z beta/16)`, since `2s_new N_f=z/16`.

Both bad contributions are less than one throughout the stated
onset range. To check this for every r, use `N_f<=6r^4`,
`z>=r^2/12288`. At `beta=2^23 r^2`, their logarithms are bounded
respectively by

```text
127/4+(13/2) log r-(143/3)r^4 < 0,
161/40+(1/2) log r-5r^4 < 0.
```

Each expression decreases for `r>=1` and is negative at one.
The numerical simplifications use `log 12<3`, `log 2<7/10`.
At fixed r both original logarithms decrease with beta above onset;
`z beta>5` is more than enough to check their derivatives.
Finally `18 log 2+1<14`. These calculations establish the asserted
universal constants without extrapolating from numerical cases.

Two distinctions matter for applying this result. First, a bound
`osc_q log w(Y,q)<=eta` on the good fibers of a positive reweighting
implies `||h_Y||_2<=exp(eta/2)`, hence `K<=exp(eta/2)`.
It does **not** bound g: multiplying w by any function of Y leaves
all conditional fiber laws unchanged. An event of reference
probability `exp(-T)` can thereby be assigned probability one half.
Conversely g can equal one while the conditional fiber law is
concentrated at high R. Both costs really need control. Even a
bounded frozen KL cost alone is inadequate for this particular tail
argument: changing `exp(-T)` to `1/T` has binary relative entropy
less than one for `T>=8`, but loses exponential suppression.
These are finite probability counterexamples to inference rules,
not counterexamples to the Yang--Mills construction.

Second, the actual `Rep.eval` contains clipped path channels,
additive activities, and a flag-constrained gas. `Rep.Lawful` and
`Envelope` supply summability, locality and finite-volume bounds;
the displayed interfaces do not directly supply the normalized
local costs above. `Selected.steps` does give the exact positive
push law with the original predictor and tag likelihood. It neither
identifies that law with Wilson nor states preserved reflection
positivity. To use this transfer theorem, one must still estimate
the displayed g and h for that actual local push marginal. No
such bound, predictor-curvature comparison, or mass gap is claimed.

**What the actual noise kernel supplies by itself.** Conditional on
all output frozen variables and on an input/tag pair, every active
link occurs once in the product noise density. Its price is affine
in q, even for inverse signs. Thus the conditional q-law is a von
Mises--Fisher law `exp(b dot q)/H(|b|)` with
`|b|<=alpha r^4`, where `alpha=beta_fine kappa`. Integrating input
and tags gives a positive mixture of these laws with posterior
weights; it does not preserve the original unconditional tag weights
inside this conditional formula. Forgetting frozen variables down
to Y gives another such mixture. It follows that

```text
exp(-2alpha r^4) <= d nu(dq|Y)/dq <= exp(2alpha r^4),
||h_Y||_2 <= exp(alpha r^4+beta N_f).
```

The reference conditional Wilson density is at least
`exp(-2beta N_f)` relative to probability Haar, which proves the
second inequality. These are finite, local bounds, but they do not
give a bounded K in the coupling regime of interest.

There is a similar direct estimate for the other cost. Let X contain
all links needed to compute `(Y,q)`, let E be its number of links,
and F the number of plaquettes touching any of those links. Write
`z(alpha)=integral exp(-alpha price(u)) du`. The output noise-mixture
density on X is at most `z(alpha)^(-E)` relative to product Haar.
The Wilson marginal density on X is at least `exp(-2beta F)`:
condition on the exterior and use that the affected action lies in
`[0,2F]`. Averaging preserves this lower bound. Therefore

```text
D_2(nu_Y||mu_Y) <= 2beta F+E log(1/z(alpha)).
```

The marginal density ratio is the reference conditional expectation
of the full local ratio, so the same supremum bound survives the
map X to Y. For cube regions E and F are of order `r^4`, whereas
the transfer's permitted D2 budget is of order `beta r^2`. The
generic density bound is too expensive by a growing geometric
factor; this does not show that the actual cost exceeds the budget.

The conditional cost really can be large for arbitrary prediction
centers. Take the single-active-link fiber, freeze its neighboring
links to identity, and set the predicted active link to minus
identity. Its original Wilson action and its conditional noise law
are exactly

```text
R(q)=6(1-q_0),
mu(dq)=exp(a q_0) dq/H(a),      a=6beta,
nu(dq)=exp(-alpha q_0) dq/H(alpha),
H(t)=integral_(S^3) exp(t q_0) dq,   A(t)=H'(t)/H(t).
```

This Wilson fiber is aligned and good. Direct integration gives

```text
beta E_nu R=6beta(1+A(alpha)),
KL(nu||mu)=log H(a)-log H(alpha)+(a+alpha)A(alpha),
||dnu/dmu||_2^2=H(a) H(a+2alpha)/H(alpha)^2.
```

As `alpha=kappa beta` with fixed positive kappa and beta increasing,
the mean R tends to 12, and `log ||dnu/dmu||_2 / beta` tends to 6.
Thus noise smoothing alone cannot imply a uniform conditional cost,
even on a good Wilson fiber. This is an actual allowed noise center
with specified frozen variables, not a claim that the selected
predictor produces this configuration with appreciable probability.
The missing estimate must control that predictor's centers and their
weights under its actual input law.

There is a direct conditional mean formula that can avoid the entropy
cost when a component is sharply concentrated. On Gamma write the
Wilson excess as `R(q)=(q-z_*)^T H(q-z_*)`, with H positive definite.
For a noise component with `b=rho m`, `|m|=1`, set

```text
A=A(rho),   c=A/rho,   d=1-4c.
E q=A m,   E qq^T=c I+d m m^T,
E R=c tr H+d m^T H m-2A z_*^T H m+z_*^T H z_*.
```

At rho zero take `A=0`, `c=1/4`, `d=0`; the formula then does
not depend on m. The second moment follows by rotational symmetry
and integration by parts on the three-sphere:
`rho E(1-q_parallel^2)=3 E q_parallel`.
The earlier spherical-integral argument gives
`c>=1/(2+sqrt(4+rho^2))`; therefore `A+4c>=1` and `d-A<=0`.
Dropping the resulting nonpositive term yields

```text
E R <= A R(m)+(1-A) z_*^T H z_*+c tr H.
```

Haar integration and `R<=2N_f` give
`tr H+4 z_*^T H z_*<=8N_f`. Since `1-A<=4c`, this proves
the convenient bound

```text
E R <= A R(m)+8 N_f c(rho),
c(0)=1/4,    c(rho)<=min(1/4,1/rho) for rho>0.
```

This holds for each component and hence after averaging with the
actual conditional posterior. For example, on components where
`rho>=c_0 beta N_f`, the second contribution to `beta E R` is at
most `8/c_0`. The remaining contribution is the posterior mean
of `beta A(rho) R(m)`; low-concentration components and bad Y also
need their actual probability budgets. This is a precise alternative
to bounding K, not an assertion that those budgets hold. In
particular a concentrated component centered near the Wilson minimum
is harmless even when its density ratio has a large L2 norm.

The [transfer diagnostic](../../scripts/probe_yang_mills_fiber_measure_transfer.py)
and [record](../../data/yang_mills_fiber_measure_transfer_diagnostic.json)
check density disintegration, entropy, conditional Holder inequalities,
local coarsening, exact source constants, onset budgets, and the two
independent failure mechanisms. Six antipodal-center cases also
compare the exact conditional formulas with independent angular
quadrature; 30 positive-matrix cases check the component excess formula
and its bound using a quadratic-exact tangent design and angular quadrature.
They use finite probability tables and sphere integration,
not Yang--Mills Monte Carlo samples. The new results are written
analytic arguments and are not additional Lean endpoints.

### Actual noise concentration and a center-source reduction

The noise concentration budget in the preceding calculation can be
discharged under the actual joint blocking law, uniformly in its input
probability and original tag choices. The direct reduction also extends
to every frozen Wilson fiber, including singular shifted matrices.
It does not require the good spectral event Gamma or a comparison of
the evolved measure with Wilson.

Fix a nonempty prescribed signed profile in one link direction, with
`n` active links and `N_f` touched plaquettes. Each active link is
incident to six plaquettes in four dimensions, so `N_f<=6n`. The
anchor has sign plus. Conditional on the input and original tags,
write P for the actual predicted configuration and

```text
V_e=eta_e P_e,    alpha=beta_fine kappa,
d law(eta_e)=exp(-alpha price(eta_e)) dHaar/z(alpha).
```

The eta variables are independent in this joint law. Set `q=V_anchor`
and freeze the other Haar coordinates `V_e=W_e q^(epsilon_e)`.
The active part of the conditional penalty is exactly

```text
alpha sum_e price(W_e q^(epsilon_e) P_e^-1)=alpha n-b dot q,
b=alpha sum_e c_e,   |c_e|=1,   rho=|b|.
```

Quaternion multiplication gives `c_e=W_e^-1 P_e` for positive
signs and `c_e=P_e^-1 W_e` for negative signs. In particular, at
the current q,

```text
b dot q=alpha sum_e Re eta_e,
rho>=alpha [n-sum_e price(eta_e)].
```

These are pointwise identities for arbitrary predicted links and
noise values. The nonlinear dependence of W on the anchor does not
affect them. Conditional on the input, tags and frozen coordinates,
the q-law is precisely `exp(b dot q)/H(rho)`. After marginalization
its components have posterior weights. Bounds on expectations of
rho below use the original joint law and the tower identity; no
independence after conditioning on the frozen variables is asserted.

**The concentration estimate.** The already proved linear SU2
fiber bound gives
`E exp((alpha/2) price(eta))<=2^(3/2)`. Applying Markov's inequality
to the independent active noises yields

```text
Pr(rho<alpha n/2)
 <=Pr(sum_e price(eta_e)>n/2)
 <=2^(3n/2) exp(-alpha n/4)
 <=exp(-alpha n/8),                         alpha>=16.
```

This bound survives arbitrary input and tag averaging, since its
right side is independent of both. With `c(rho)=A(rho)/rho`,
`c(0)=1/4`, the earlier spherical-integral bounds therefore imply

```text
E_joint c(rho) <= 2/(alpha n)+(1/4)exp(-alpha n/8).
```

For `x=alpha n>=16`, `x exp(-x/8)<=16/e^2<8/3`. Combining this
with `N_f<=6n` gives the useful uniform estimate

```text
8 N_f E_joint c(rho)<128/alpha.
```

This is a result for the actual blocking noise with every input law,
not a hypothesis about the selected history or a numerical estimate
of a rare-event probability.

**No spectral good event is needed for the direct mean reduction.**
For the frozen Wilson action `S_Y(q)=q^T A_Y q-ell_Y^T q+c_Y`, put
`R_Y(q)=S_Y(q)-min S_Y`. The sphere minimization criterion gives
`R_Y(q)=(q-z_*)^T H_Y(q-z_*)` with `H_Y>=0` for every Y; positive
definiteness is unnecessary. This includes the hard case in
[Hager's Lemma 2.1](https://people.clas.ufl.edu/hager/files/sphere.pdf).
All inequalities in the previous component mean calculation only
used positive semidefiniteness and `0<=R_Y<=2N_f`. Thus they extend
unchanged:

```text
E(R_Y(q) | input,tags,frozen)
 <= A(rho) R_Y(m)+8N_f c(rho),     m=b/rho, rho>0.
```

Define the center source by

```text
C(input,tags,frozen)=A(rho) R_Y(b/rho) for rho>0,
C=0 for rho=0.
```

It is measurable without choosing a measurable minimizer: R is
defined by the continuous minimum of a quadratic on the compact
sphere, and the bounded product tends to zero as rho tends to zero.
The previous concentration estimate now proves, for the actual
pushed output law nu,

```text
E_nu R <= E_joint C+128/alpha,               alpha>=16.
```

Here `E_joint C` means the original input probability, original tag
likelihood, and original product noise together. Equivalently one
may integrate over their conditional posterior and frozen variables.
The formula does not permit changing those weights. This removes
the concentration obligation and the bad-Gamma obligation from this
direct mean route. Controlling `E_joint C` is still essential.

**An exponential version with a source independent of profile size.**
The exact centered vMF bound established earlier says that the
conditional vector `q-A(rho)m` is subgaussian with proxy `c(rho) I`.
For any positive semidefinite H and `D=I-2t c H>0`, integration
against an auxiliary four-dimensional standard Gaussian gives

```text
E exp(t (q-z_*)^T H(q-z_*))
 <=det(D)^(-1/2)
   exp(t (A m-z_*)^T H D^-1(A m-z_*)).
```

This also holds for singular H. On the event `rho>=alpha n/2`,
use `c<=2/(alpha n)` and `||H||<=tr H<=8N_f<=48n`. If
`0<=t<=alpha/384`, then `D>=I/2`, so its determinant prefactor is
at most four. Moreover `h=z_*^T H z_*<=N_f/2`, since
`R_Y(-z_*)=4h<=2N_f`. Young's inequality in the H seminorm gives

```text
2t (A m-z_*)^T H(A m-z_*)
 <=4t A^2 R_Y(m)+4t(1-A)^2 h
 <=4t C+2tN_f(1-A)^2.
```

The linear-fiber estimate `1-A(rho)<=3/(2rho)` bounds the last
term by `18tN_f/(alpha^2 n^2)<=9/512` for alpha at least 16.
Consequently the good-concentration contribution is at most
`5 E_joint exp(4t C)`, using
`4 exp(9/512)<=2048/503<5`.
The remaining contribution is bounded by

```text
exp(2tN_f) Pr(rho<alpha n/2)
 <=exp(-3alpha n/32)<1.
```

Thus the actual pushed-law reduction is

```text
E_nu exp(t R) <=5 E_joint exp(4t C)+1,
alpha>=16,             0<=t<=alpha/384.
```

This is a reduction to a single center source with an admissible
coefficient independent of n, N_f and volume. It is not yet a uniform
moment bound: no bound on the center-source expectation has been
supplied. C still depends on the frozen output noise as well as the
predicted links. It must not be silently replaced by the excess of
the predicted configuration alone.

**The coefficient budget fits the selected-history tail.** For
SU2, the hatted coupling increases with the scale. The already
inspected `Selected.represents` coupling bands imply
`beta_m/beta_(m+1)<=4`. The fixed penalty kappa is positive, and
`alpha=kappa beta_(m+1)>=16` eventually, uniformly in period and
finer starting depth. Hence at sufficiently deep actual blocking
steps these reductions admit the common choices

```text
beta_m E_nu R <=beta_m E_joint C+512/kappa,
E_nu exp(s beta_m R) <=5 E_joint exp(4s beta_m C)+1,
0<=s<=kappa/1536.
```

They apply to every prescribed nonempty profile that is present at
that step, including logarithmic-cover profiles, without adding the
earlier chessboard volume or beta-versus-probe-size assumptions.
The uniform admissible source in this conditional reduction is not
a physical heat-decay rate or a uniform iterated output moment.
The unresolved center estimate, its iteration, and the bridge to
physical spectral decay remain necessary for a mass-gap proof.

**The remaining center mean is controlled for identity prediction.**
There is a positive test case for the new obligation. Suppose the
predicted links are exactly `P_e=1` in the fixed trivialization and
all active profile signs are plus. Write `N_1>0` and `N_2` for the
one-active and two-active touched faces. The torus side is at least
four, so distinct elementary plaquettes share at most one edge.
The following estimate concerns the actual independent compact
noise, with no Gaussian approximation:

```text
E_noise R(V) <=72/alpha
               +(189/2)(1+16N_2/N_1)/alpha^2,     alpha>=16.
```

For a nonwrapping r-cube, `N_2/N_1=(r-1)/2`; in particular

```text
E_noise R(V) <=72/alpha+756r/alpha^2,
E_joint C <=584/alpha+756r/alpha^2.
```

Thus when `alpha>=max(16,r)`, these bounds are respectively
`828/alpha` and `1340/alpha`, independent of volume and cube side.
They are mean bounds for this specified prediction. They do not
give the center exponential moment or a bound for the actual
generally nonflat predictor distribution.

Here is an exact expansion proving the cancellation needed for
this result. Use a relative parameter g so that the observed field
is `g=1` and every active link is changed from `eta_e` to `eta_e g`.
Put

```text
A=A(alpha),   v=1-A^2,   a=A^4,
eta_e=A 1+xi_e,       E xi_e=0,   E |xi_e|^2=v.
```

Expand each plaquette product in its four independent centered
variables xi. The expectation of the touched action is

```text
E S_V(g)=a N_1(1-g_0)+(1-a)N_f.
```

Write its fluctuation as `g^T E g-d^T g+constant`, taking E
trace-free. For a two-active face the noiseless holonomy is
`g g^-1=1`. Every term with just one centered noise is also constant
as a function of g: its real part is unchanged by conjugation.
Only terms with two or more centered noises contribute to E.
One-active faces are linear in g and contribute only to d.

For one term whose centered-edge set has size k, multiplicativity
of the quaternion norm bounds its linear coefficient norm by
`A^(4-k) product |xi_e|`. A homogeneous quadratic coefficient has
Frobenius norm at most twice this quantity: its operator norm is
bounded by the supremum of its quadratic polynomial on the sphere.
Removing its trace only decreases the Frobenius norm.

Terms with different centered-edge sets are orthogonal in L2,
because some independent centered variable occurs in only one
factor. Distinct faces cannot have the same centered-edge set of
size at least two. For the first-order linear terms, at most six
faces share an edge; Cauchy--Schwarz pays that factor. Consequently,
with

```text
B=6 A^4 v^2+4 A^2 v^3+v^4,
E ||d||^2 <=24 N_1 A^6 v+N_1 B,
E ||E||_F^2 <=4 N_2 B.
```

For each realized noise field, the fluctuation changes between g
and 1 by at most `L |g-1|`, where `L=2||E||+|d|`.
The mean action rises by `(a N_1/2)|g-1|^2`. Maximizing the
resulting scalar quadratic proves the deterministic inequality

```text
R(V)<=L^2/(2a N_1),
E R(V)<=24 A^2 v+(1+16N_2/N_1)B/a.
```

Here `L^2<=8||E||_F^2+2|d|^2` was used. The linear-fiber bound
implies `v<=3/alpha` and `A>=29/32` for alpha at least 16.
Therefore `1/a<3/2` and
`B<=v^2(6+4v+v^2)<7v^2<=63/alpha^2`, proving the stated
mean estimate. This argument needs no event excluding large noise
realizations; their contribution is included in the exact second
moments of the multilinear expansion.

Finally, the exact component formula also gives
`C-E(R|component)<=(A-1+4c)m^T H m<=32N_f c(rho)`.
The concentration estimate bounds its average by `512/alpha`.
This proves the displayed center-mean bound. The positive boundary
coercivity `N_1>0` matters: fully supported profiles have `N_1=0`
and are not covered by this flat-prediction estimate.

**A mean transfer for nonflat predicted configurations.** Keep the
all-plus profile and `N_1>0`, but now let P be arbitrary. Let `H_P`
be the shifted matrix of the predictor's own fiber action, and
suppose `lambda_min(H_P)=lambda_P>0`. Left noise and common right
profile multiplication give the exact identity

```text
E_noise S_V(g)=a S_P(g)+(1-a)N_f.
```

The same centered expansion applies, with deterministic predicted
links inserted in each product. All norm and orthogonality bounds
are preserved. Interior first-order terms need not cancel now, so
the variance bounds become

```text
W=24 A^6 v+B,
E ||d||^2<=N_1 W,       E ||E||_F^2<=4N_2 W.
```

At a minimizer `z_P` of the predicted action, its mean increases
by at least `a lambda_P |g-z_P|^2`. The same scalar maximization
therefore bounds the minimum's fluctuation by
`L^2/(4a lambda_P)`. More explicitly,

```text
E_noise R(V)
 =a R(P)+E_noise [S_V(z_P)-min_g S_V(g)]
 <=a R(P)+(N_1+16N_2)W/(2a lambda_P).
```

This identity separates the predictor's excess from the noise-induced
change of its minimum. It does not exchange expectation and minimum.
For alpha at least 16 the previous estimates give `a>2/3` and
`W<76/alpha`. The explicit plaquette threshold already proved earlier,

```text
Q(P)<=delta_*=N_1^2/[576(N_1+4N_2)],
```

implies `lambda_P>=7N_1/16`: the perturbation bound there was
`H_P>=(N_1/2-3u/2)I` with `u<=N_1/24`. Consequently

```text
E_noise R(V)
 <=a R(P)+131(1+16N_2/N_1)/alpha,
```

whenever that predictor-energy condition holds. This condition is
on plaquette holonomies, not fixed-gauge link distances. On its
complement use `R(V)<=2N_f`. Averaging over any actual input
probability and the original tag likelihood proves

```text
E_pushed R
 <=a E_(input,tags) R(prediction)
   +131(1+16N_2/N_1)/alpha
   +2N_f Pr_(input,tags)(Q(prediction)>delta_*).
```

For r-cubes the middle term is at most `1048r/alpha`.
The center mean obeys this same bound with an additional
`512/alpha`. Thus a concrete nonflat mean comparison is available,
but its two predictor expectations remain to be estimated under
the actual input law. The geometric factor r, the exceptional
predictor event, and accumulated errors must all be paid for in
any iteration. This establishes neither a uniform iterated moment
nor the required exponential center-source estimate.

The [posterior-concentration diagnostic](../../scripts/probe_yang_mills_posterior_concentration.py)
and [record](../../data/yang_mills_posterior_concentration_diagnostic.json)
test full-lattice signed fibers with flat, pure-gauge and rough
predicted configurations, including fully supported profiles with
no one-active-link faces. They check the exact resultant identity,
original noise penalty, quadratic action, singular shifted matrices,
and conditional means. Separate checks cover scalar tail budgets
and the determinant moment estimate using two sphere quadratures.
Centered plaquette expansions check the interior first-order
cancellation and coefficient bounds, and incidence enumeration
checks the edge-sharing fact on periods four and five. The
flat-prediction variance budgets are evaluated separately.
Nine further expansions with nonflat predicted links verify the
coefficient bounds and exact mean-action identity, together with
the near-flat coercivity budget.
The lattice configurations are algebra probes, not samples of the
selected history. These universal results are written analytic
proofs and have not been added to the Lean replay.

### Uniform exponential fiber estimates for flat and near-flat predictions

For a prescribed all-plus profile, the preceding identity-prediction
calculation extends to arbitrary flat predicted configurations and
to an exponential moment. Flat here means that the touched predicted
plaquette holonomies are identity; the links need not be close to
identity in any chosen gauge, and nontrivial flat holonomies are allowed.

Assume the torus side is at least four, `N_1>0`, and

```text
alpha>=16,         alpha N_1>=N_f=N_1+N_2.
```

With the actual independent compact SU2 blocking noise, the original
fiber excess R, and the posterior center source C defined above,
the analytic estimates are

```text
sigma_0=2^(-37),
E_noise exp(sigma_0 alpha R)<8,
E_joint exp(sigma_0 alpha C)<10.
```

The constants and sigma_0 are independent of volume, profile size,
and the flat predicted configuration. For an r-cube the additional
condition is simply `alpha>=(r+1)/2`. The proof below retains the
actual noise law and covers all its realizations. These are local
fiber-source estimates, not an imaginary-time decay rate or a mass gap.

**First-order fluctuations measured by the predicted action.** Use
the relative parameter g, with the observed field at `g=1`. Since
the prediction P is flat on the touched faces,

```text
S_P(1)=0,       S_P(g)=(g-1)^T H_P(g-1),
H_P>= (N_1/2) I.
```

The earlier flat-fiber argument proves this even in an arbitrary
gauge frame. Put `A=A(alpha)`, `a=A^4`, and expand
`eta_e=A 1+xi_e` as before. The exact centered vMF estimate says
that each independent xi is subgaussian with proxy
`c_alpha I`, where `c_alpha=A/alpha<=1/alpha`.
Write the first-order action fluctuation as T1.

For a face p and one of its four edges e, the coefficient of xi_e
is a unit quaternion, possibly after quaternion conjugation for
an inverse edge. At `g=1` this coefficient is identity, up to the
common action sign. The squared norm of its change is exactly
`chord(P_p(g))^2`: cyclic permutation and inversion preserve the
real part of the plaquette holonomy. At most six faces use an edge.
Consequently the combined coefficient vector h(g), including the
factor A^3, satisfies

```text
T1(g)-T1(1)=sum_e <xi_e,h_e(g)>,
sum_e |h_e(g)|^2 <=48 A^6 S_P(g).
```

This is a coefficient inequality, so it controls the subgaussian
proxy as well as the covariance. The large interior-face count
does not appear as a separate loss.

The finite polynomial dimension makes this bound uniform in g.
Use the ten orthonormal symmetric-quadratic coefficients and four
linear coefficients. There are at most `d=14` of them. With
`f(g)=features(g)-features(1)`, write

```text
T1(g)-T1(1)=Z dot f(g),
Z=sum_e M_e xi_e,       G=sum_e M_e M_e^T.
```

Thus `f(g)^T G f(g)<=48 A^6 S_P(g)`. Z belongs to the range of G.
The whitened vector `Y=G^(+1/2) Z`, using the inverse square root
on that range and zero on the kernel, is subgaussian with proxy
`c_alpha` times the range projection. In particular

```text
|T1(g)-T1(1)|<=L1 sqrt(S_P(g)),
L1=sqrt(48) A^3 |Y|,
E exp(u |Y|^2)<=(1-2u c_alpha)^(-d/2),   2u c_alpha<1.
```

The last inequality follows by Gaussian integration of the linear
MGF bound on the range of G. No inverse is taken on a zero eigenvalue,
and the argument does not assume Gaussian link noise.

**Higher-order fluctuations have a uniform Bernstein bound.** Let
Z2 be the vector of trace-free quadratic and linear coefficients
from centered-noise terms of orders two through four, and put
`L2=2||E2||+|d2|<=sqrt(5)|Z2|`. Their change between g and 1 is
at most `L2 |g-1|`.

For one face, each order-k term has coefficient-vector norm at
most `2 A^(4-k) product |xi_e|`. Since `|xi_e|<=2`, averaging the
two-factor bound over all pairs in a k-subset gives

```text
2 product_(e in subset) |xi_e|
 <=(2^(k-1)/k) sum_(e in subset) |xi_e|^2.
```

Summing its six pairs, four triples and one quadruple proves that
the complete higher-order face coefficient vector has norm at
most `9 sum_(e in p) |xi_e|^2`. Every such vector has mean zero
by centering and independence. For any unit scalar projection X_p,
Gaussian integration of the one-link subgaussian bound gives

```text
E exp(alpha |X_p|/288)
 <= product_(e in p) E exp(alpha |xi_e|^2/32)
 <=(16/15)^8<2.
```

Hence, with `K=288/alpha`, its moments obey
`E |X_p|^k<=2 k! K^k`. Expanding the MGF and using `E X_p=0`
gives

```text
log E exp(t X_p)<=2K^2 t^2/(1-K|t|),     K|t|<1.
```

The graph joining faces that share an edge has maximum degree
at most twenty and can be colored with twenty-one colors. Within
each color the noise variables are disjoint and hence independent.
Holder over the colors, rather than an independence assumption
between neighboring plaquettes, gives for one coordinate of Z2

```text
log E exp(t (Z2)_j)
 <=42 N_f K^2 t^2/(1-21K|t|).
```

Chernoff optimization yields the two-sided tail
`2 exp(-x)` at threshold `K(sqrt(168 N_f x)+21x)`.
A union bound over fourteen coordinates and `L2<=sqrt(5)|Z2|`
therefore gives, with the convenient numerical constant `b=65536`,

```text
Pr(L2>(b/alpha)(sqrt(N_f x)+x))<=28 exp(-x),   x>0.
```

Indeed `b>288 sqrt(11760)` and `b>288*21 sqrt(70)`.
This bound is uniform in the deterministic predicted links; flatness
was needed for the first-order action metric, not this face estimate.

**Keep both the quadratic and linear bounds on the excess.** The
mean action is `a S_P(g)+(1-a)N_f`. Split its coercive term equally
between the first- and higher-order fluctuations. Maximizing the
first part as a scalar quadratic and using `|g-1|<=2` gives

```text
R(V)<=R1+R2,
R1=L1^2/(2a)=24 A^2 |Y|^2,
R2=min(L2^2/(aN_1),2L2).
```

The linear cap in R2 matters for large noise realizations; keeping
only the quadratic expression would not prove the next estimate.
Let `c0=1/(8b^2)`. For u positive, `alpha R2>u` requires

```text
L2>max(sqrt(a N_1 u/alpha),u/(2alpha)).
```

Since `a>1/2` and `alpha N_1>=N_f`, the Bernstein threshold at
`x=c0 u` is no larger than this maximum: its square-root term is
at most half the first entry and its linear term at most half the
second. Thus

```text
Pr(alpha R2>u)<=28 exp(-c0 u),
E exp((c0/2) alpha R2)<=29.
```

Take `sigma_0=c0/4=2^(-37)`. The first-order MGF at doubled
source is at most `(1-96 sigma_0)^(-7)<2`; Bernoulli's inequality
and `672 sigma_0<1/2` give the last comparison. Cauchy--Schwarz,
without requiring independence of R1 and R2, now proves

```text
E exp(sigma_0 alpha R)<=sqrt(2*29)<8.
```

The same decomposition also gives the more useful mean estimate
`E R<=336/alpha+1512r/alpha^2` on r-cubes: the first term uses
`E|Y|^2<=14/alpha`, and the second uses the exact higher-order
coefficient variances proved in the preceding section. The
identity-prediction mean bound remains sharper in that special case.

**Recover the posterior center source.** The exact component
formula gives `C<=E(R|component)+32N_f c(rho)`. On
`rho>=alpha n/2`, its last term is at most `384/alpha`.
Conditional Jensen and the output moment just proved bound the
good-concentration contribution by `8 exp(384 sigma_0)<9`.
On the complement, `C<=2N_f`, and the actual concentration tail
gives a contribution at most `exp(-alpha n/16)<1`, since
`sigma_0<1/192`. Therefore `E exp(sigma_0 alpha C)<10`.

**Quantitative extension to near-flat predictions.** The first-order
action metric can also be controlled under the previously proved
explicit predictor threshold

```text
Q(P)<=delta_*=N_1^2/[576(N_1+4N_2)].
```

Keep the all-plus profile and the noise conditions above. Let z
minimize the predictor's fiber action, and write
`R_P(g)=S_P(g)-S_P(z)`, `R(P)=R_P(1)`. The minimum field P(z)
has plaquette energy at most Q(P). Rotate the parameter so z
is the identity, and flatten each face only in an auxiliary
comparison: `w_p(g)` is replaced by `w_p(g) w_p(z)^-1`.
Let S0 be the sum of their prices. The earlier algebra gives

```text
S0(g)>= (N_1/2)|g-z|^2,
S_P=S0+T+constant,       T(q)=q^T E q-d^T q,
||E||<=eta_2, |d|<=eta_1,
u=2eta_2+eta_1<=N_1/24.
```

Both the actual action and S0 are stationary at the current
parameter. Thus, in coordinates where z is 1,
`2E 1-d=k 1` with `|k|<=u`. Expanding T about 1 and using
`q_0-1=-|q-1|^2/2` proves

```text
|T(g)-T(z)|<=u |g-z|^2<=S0(g)/12,
(11/12)S0(g)<=R_P(g)<=(13/12)S0(g).
```

This comparison uses the minimizer's stationarity, not just a
Lipschitz bound on the perturbation.

For completeness, the first-order coefficient comparison also
accounts for the moving prefixes of each plaquette word. Up to
quaternion conjugation, the face-edge coefficient is
`L(g)^-1 w_p(g) L(g)`, with L containing at most two parameter
factors. Hence `|L(g)-L(z)|<=2|g-z|`. Writing
`d_p=|w_p(z)-1|` and subtracting identity inside the conjugation
term gives

```text
|u_(p,e)(g)-u_(p,e)(z)|^2
 <=2|w_p(g)-w_p(z)|^2+32 d_p^2 |g-z|^2.
```

Sum four edges per face, then pay the six-face edge overlap. The
first-order coefficient Gram form is at most

```text
A^6 [96 S0(g)+768 Q(P(z)) |g-z|^2]
 <=A^6 [96+1536 Q(P(z))/N_1] S0(g)
 <=108 A^6 R_P(g).
```

Here `Q(P(z))/N_1<=1/576` and `S0<=(12/11)R_P` were used;
the intermediate constant is `1184/11<108`. This removes the
factor `N_2/N_1` from the first-order metric estimate without
assuming that individual links are close to identity.

Whitening now gives `L1=sqrt(108) A^3 |Y|`. The actual shifted
matrix satisfies `lambda_P>=7N_1/16`. Consequently the noise
excess measured at the predictor minimizer,

```text
J(V)=S_V(z)-min_g S_V(g),
```

is bounded by `R1+R2`, where

```text
R1=54 A^2 |Y|^2,
R2=min(L2^2/(2a lambda_P),2L2).
```

The same higher-order tail proof applies, since
`2a lambda_P> N_1/2`. The first-order doubled-source moment is
at most `(1-216 sigma_0)^(-7)<2`. Thus
`E_noise exp(sigma_0 alpha J)<8`. The corresponding mean estimate
on r-cubes is `E J<=756/alpha+1728r/alpha^2`.
Since `E_noise R(V)=aR(P)+E J`, this improves the earlier near-flat
mean transfer to `aR(P)+756/alpha+1728r/alpha^2`. In particular,
its additive error is at most `2484/alpha` when `alpha>=r`.

To return to the observed field, retain the exact identity
`R(V)=S_V(1)-S_V(z)+J(V)`. The first-order difference at 1 is
centered subgaussian with proxy at most
`108 A^6 R(P)/alpha`. The higher-order difference satisfies

```text
|T2(1)-T2(z)|<= (a/2)R(P)+R2.
```

This follows from both Young's inequality using
`|1-z|^2<=R(P)/lambda_P` and the cap `|1-z|<=2`, taking the
minimum of the resulting bounds. Therefore

```text
R(V)<= (3a/2)R(P)+[T1(1)-T1(z)]+J(V)+R2.
```

Apply Holder with three factors to the last three random terms.
For `0<=s<=sigma_1=2^(-39)`, their source `3s` is at most
sigma_0. The J and R2 factors give `(8*29)^(1/3)<7`; the linear
subgaussian factor adds at most `162s^2 A^6 alpha R(P)` to the
exponent. Since `(3a/2)s+162s^2 A^6<=2s`, this proves the
actual conditional noise transfer

```text
E_noise exp(s alpha R(V))<=7 exp(2s alpha R(P)),
E_joint exp(s alpha C | predicted P)<=9 exp(2s alpha R(P)).
```

The second inequality uses the same concentration/Jensen argument
as above: its good part is at most `exp(384s)` times the output
moment, its bad part is less than one, and `7exp(384s)<8`.
These statements hold for every P below the displayed plaquette
threshold, for `alpha>=16` and `alpha N_1>=N_f`.

Averaging the original input probability and original tag
likelihood, and bounding the complementary predictor event by
`R,C<=2N_f`, gives the concrete reductions

```text
E_pushed exp(s alpha R)
 <=7 E_(input,tags) exp(2s alpha R(prediction))
   +exp(2s alpha N_f) Pr_(input,tags)(Q(prediction)>delta_*),

E_joint exp(s alpha C)
 <=9 E_(input,tags) exp(2s alpha R(prediction))
   +exp(2s alpha N_f) Pr_(input,tags)(Q(prediction)>delta_*).
```

For logarithmic-cover cubes, the noise condition
`alpha>=(r+1)/2` is compatible with the selected coupling tail.
The two predictor quantities in these reductions remain unbounded
under the actual evolved input law. In particular, the exceptional
term has the large multiplier `exp(2s alpha N_f)`; the existing
tail at threshold delta_* must not be assumed to absorb it for
growing cubes. The doubled source, prefactors, and accumulated
errors also require an iteration budget. This establishes a
conditional exponential transfer, not the actual uniform evolved
moment or physical spectral decay.

The [covariant-fiber diagnostic](../../scripts/probe_yang_mills_covariant_fiber_source.py)
and [record](../../data/yang_mills_covariant_fiber_source_diagnostic.json)
check the coefficient and Gram identities on identity, arbitrary
pure-gauge and nontrivial flat-holonomy predictions, and small
nonflat perturbations, in three profile geometries. They verify
the minimizer flattening comparison, singular coefficient whitening,
edge-disjoint face colors, higher-order coefficient majorants, and
the source constants. These checks support the written universal
argument; they are not Yang--Mills samples or Lean verification.

### Energy-weighted exceptions and a common bare Wilson source

The exceptional predictor contribution need not pay the maximum
fiber energy `2N_f`. Retaining its actual local energy removes the
factor exponential in `alpha N_f`. The same observation improves
the bare Wilson estimate to a common exponential coefficient.

**A source independent of cube size for the bare Wilson measure.**
Keep the parity-cube assumptions already established:

```text
beta>=2^23 r^2,       4 divides N,       N>=36(r+1)r^3,
N_f=3(r+1)r^3,        delta_*=r^3/[96(2r-1)].
```

For every prescribed signed one-direction cube profile covered by
that result,

```text
E_Wilson exp(beta R/64)<26.
```

Thus the source `1/64` replaces the decreasing source coefficient
in the earlier parity bound, with the ceiling changed from 24
to 26. The mean bound `beta E R<14` remains valid.

To prove this, use the same frozen spectral event Gamma. Its
conditional moment bound at `1/64` is
`2^(9/2)(1-1/64)^(-9/2)=(128/63)^(9/2)<25`.
On the complement, `Q>delta_*`, and the original excess obeys
`R<=Q/2`: the minimum of the touched Wilson action is nonnegative.
Consequently its bad contribution is at most

```text
E_Wilson [1_(Q>delta_*) exp(beta Q/128)]
 <=exp(-beta delta_*/128) E_Wilson exp(beta Q/64)
 <=beta^(1/2) exp(41N_f-beta delta_*/128)<1.
```

The last logarithm, evaluated at `beta=2^23 r^2`, is at most
`(23/2)log 2+log r-(286/3)r^4<0`; it decreases for all larger
beta because `beta delta_*>64`. For all real `r>=1`, the displayed
bound decreases with r: its derivative is `1/r-(1144/3)r^3<0`,
and its value at one is negative already using `log 2<1`.
This uses the existing chessboard energy bound, not a new
assumption about the Wilson law. The result applies to the selected
history's bare logarithmic covers under the same period tail as
before. It concerns a local energy exponential moment, not heat
correlation decay.

**Use the exact product-noise energy estimate on the bad predictor.**
Let P be any fixed predicted configuration, V its noisy output,
and `alpha=kappa beta_fine`. Write `n_e` for the actual edge load
of the touched faces. Then `n_e<=6` and `sum_e n_e=4N_f`.
For `0<=lambda<=alpha/96`, the already verified
[BlockingEnergyMoment](BlockingEnergyMoment.lean) comparison, with
its source set to `lambda/2`, and `R(V)<=Q(V)/2`, gives

```text
E_noise exp(lambda R(V))
 <=T_noise(lambda) exp(lambda Q(P)),
T_noise(lambda)=product_e z(alpha-8lambda n_e)/z(alpha).
```

Here `z(t)=integral exp(-t price(u)) du`; the factor eight
includes `chord^2=2 price`. The exact linear SU2 fiber moment
implies `z((1-u)alpha)/z(alpha)<=(1-u)^(-3/2)` for `0<=u<1`.
Using `-log(1-u)<=2u` for `u<=1/2` and retaining the sum of the
edge loads proves

```text
log T_noise(lambda)
 <=(3/2) sum_e [-log(1-8lambda n_e/alpha)]
 <=96 (lambda/alpha) N_f.
```

No independence of plaquettes is used; independent link noise is
integrated with each edge's full load. This estimate holds for
every P and every positive alpha.

Define the actual predictor expectations, including the original
input probability and original tag likelihood, by

```text
M_R(t)=E_(input,tags) exp(t R(prediction)),
M_Q(t)=E_(input,tags) exp(t Q(prediction)).
```

Let `u>lambda` be an available energy source. Restrict the preceding
noise estimate to `Q(P)>delta_*`, then retain the exponential weight
on Q before applying its tail bound. Its contribution is at most

```text
B(lambda,u)
 =exp(96(lambda/alpha)N_f-(u-lambda)delta_*) M_Q(u).
```

The source factor is now exponential in `N_f`, not `alpha N_f`.
Combine this with the near-flat theorem for an all-plus profile
with `N_1>0`, using `delta_*=N_1^2/[576(N_1+4N_2)]`, and assuming
`alpha>=16`, `alpha N_1>=N_f`, and
`0<=lambda<=2^(-39)alpha`. The actual full-kernel reductions are

```text
E_pushed exp(lambda R)<=7 M_R(2lambda)+B(lambda,u),
E_joint exp(lambda C)<=9 M_R(2lambda)
                         +(exp(384lambda/alpha)+1) B(lambda,u).
```

For the center bound on the bad predictor set, use the generic
conditional relation
`E_noise exp(lambda C)<=exp(384lambda/alpha) E_noise exp(lambda R)+1`.
Its extra probability is at most the bad output moment because
`exp(lambda R)>=1`. This avoids restoring the earlier maximum-energy
multiplier. The relation uses the same actual conditional posterior
and the same input and tag weights.

These are conditional reductions: the two actual predictor moments
M_R and M_Q have not been bounded. Their geometric budgets are now
compatible with the already established bare Wilson estimates,
as the following precise benchmark demonstrates.

**An unconditional benchmark with a Wilson-distributed prediction.**
Consider a separate probability experiment on the coarse torus:
sample P from the original Wilson law at coupling beta, then apply
the original product-noise kernel at `alpha=kappa beta`, for any
fixed positive kappa. This does not identify the output of the
submitted nonlinear predictor with a Wilson law.

For an all-plus r-cube satisfying the parity-volume assumptions,
suppose additionally

```text
beta>=max(2^23 r^2,16/kappa,(r+1)/(2kappa)).
tau=min(kappa*2^(-39),1/128),       lambda=tau beta.
```

The new bare bound gives `M_R(2lambda)<26`. Use
`u=beta/64`, so `u-lambda>=beta/128`, together with the original
Wilson energy moment. Since `96lambda/alpha<=96*2^(-39)<1`,

```text
B(lambda,u)
 <=beta^(1/2) exp(42N_f-beta delta_*/128)<1.
```

At the beta onset its logarithm is at most
`(23/2)log 2+log r-(268/3)r^4<0`, and it decreases for larger
beta. The same derivative argument establishes negativity for
every r at least one. Therefore the generally non-Wilson noise-smoothed probability
nu in this benchmark satisfies the common bounds

```text
E_nu exp(tau beta R)<183,
E_joint exp(tau beta C)<185.
```

The first is `7*26+1`. For the second, the generic center relation
applied to the whole probability gives
`183 exp(384*2^(-39))+1<185`, sharper than adding its two pieces
separately. The positive source tau depends on kappa but not on
cube side or volume. The mean and exponential statements are for
this specified benchmark; the actual RG predictor distribution
has not been substituted for it.

The remaining task is to prove usable bounds on the original
nonlinear predictor's two moments and propagate them through the
actual selected history. The doubled source and prefactors still
need an iteration estimate. A local excess bound alone also does
not control all predictor curvature, as the earlier blind-field
examples demonstrate. No mass gap or physical-time contraction
follows from the benchmark by itself.

The [exceptional-source diagnostic](../../scripts/probe_yang_mills_exceptional_fiber_source.py)
and [record](../../data/yang_mills_exceptional_fiber_source_diagnostic.json)
check exact Bessel tilt ratios with shared-edge loads, restricted
exponential tilts, rational good-fiber constants, all-r onset
budgets at representative sizes, and the convolution benchmark
across small and large kappa. Large-cube cases exhibit failure of
the old maximum-energy bound while the new budget remains negative.
The all-r proof is the analytic logarithmic comparison above;
finite checks do not prove it by extrapolation. These new arguments
are not Lean endpoints or Yang--Mills Monte Carlo estimates.

### A fixed-depth Gaussian upper bound uniform in block size and volume

The full quadratic frame kernel admits a coarse analytic upper bound
in the same Gaussian comparison. There is a finite absolute constant
`C`, independent of the odd block length, depth, and compatible
periods, such that

```text
I_(L,J) <= C (J+3)^4,                       L>=3, J>=4.
```

The analogous normalized discrete momentum sum on every compatible
fine/coarse torus has the same kind of bound, with the zero Gaussian
mode omitted. Thus, for fixed `J`, the frame contribution's local
second moment is `O_J(beta^-2)` uniformly in block size and volume.
The bound does not decay with `J`, and it concerns the quadratic
frame contribution. No upper bound for the complete raw-plus-frame
remainder or the actual evolved law is asserted here.

The useful point is that a single extra coordinate weight makes the
massless covariance integrable in a suitable anisotropic norm. Here
is a self-contained reduction. For circular distance `d(theta)` to
zero define

```text
rho(theta)=1/[1+L d(theta)],
a(theta)=min(L,1/d(theta)),                 a(0)=L,
K0(p,q)=rho(p+q)^2+rho(p)rho(q).
```

Let `B=B_R`, `W=u_L^J`, and
`H_p(y)=[B(p)-exp(i p y)]/[exp(i p)-1]`, with its continuous value
at zero. The elementary scalar bounds are, with absolute constants,

```text
|B(p)| <= (1+pi) rho(p),
|B^(k)(p)| <= [(J+3)L]^k,                   k=1,2,
|W^(k)(p)| <= C J^k L^k rho(p)^2,           k=0,1,2.
```

For the last line, differentiate `u_L^J`, use
`|u_L'|<=L/2`, `|u_L''|<=L^2/4`, and discard powers down to
`|u_L|^2`; this is valid because `J>=4`. The constants do not grow
exponentially in `J`. A shift of size at most `1/L` changes `rho`
by at most a factor two.

These bounds imply

```text
|E_w H_p| <= C (J+3) a(p) rho(p),
|E_w[H_p exp(i q y)]| <= C (J+3) a(p) K0(p,q),
|E_w[H_p H_q]| <= C (J+3)^2 a(p)a(q) K0(p,q).
```

For clarity, the last numerator before division is
`B(p)B(q)-B(p)W(q)-B(q)W(p)+W(p+q)`.
When both frequencies exceed `1/L`, bound its four terms directly.
When just one frequency is small, subtract its value at zero and
use a first derivative; the remaining factor decays as `rho` of
the other frequency. When both are small, the numerator vanishes
on both coordinate axes, so its mixed second derivative supplies
both small factors. The denominator obeys
`|exp(i p)-1|>=2d(p)/pi`. The first two inequalities follow from
the corresponding single difference. This also covers exact zero
frequencies by continuity.

In each coordinate, a product of two factors chosen from
`B(p),exp(i p y)` and their `q` analogues is bounded in expectation
by `C K0(p,q)`. Insert the preceding bounds whenever an `H` occurs.
The original frame symbol is a convex combination of eight such
separable route terms, with exactly one `H`. There are only two
`H` factors in a frame-pair expectation. Product structure of the
original roll law, and subtraction of the two means, therefore give

```text
|Cov_w(F_m(p),F_n(q))|
 <= C (J+3)^2 a(p_m)a(q_n) product_r K0(p_r,q_r),
|Cov_w(F_m(p),exp(i q.y))|
 <= C (J+3) a(p_m) product_r K0(p_r,q_r).
```

Use `|S_L(p)|<=pi a(p)`, `a(p)<=2L rho(p)`, and the exact kernel
formula. The phase factors have modulus at most two. Also circular
triangle inequality gives `rho(p)rho(q)<=rho(p+q)`, hence
`K0(p,q)<=2rho(p+q)`. It follows that

```text
|D_ab^(mn)(p,q)|
 <= C (J+3)^2 L^2 rho(p_m)rho(q_n)
                          product_r rho(p_r+q_r).
```

Now rescale `P=Lp`, `Q=Lq`, keeping the periodic sum on the torus
of side `2pi L`. On its centered fundamental domain,
`lambda(p)>=4|P|^2/(pi^2 L^2)`. All powers of `L` cancel between
the squared kernel, the two covariance denominators, and the
eight-dimensional volume element. What remains is bounded by a
constant times `(J+3)^4` and sums of

```text
integral G_m(P) G_n(Q) K(P+Q) dP dQ,
G_m(P)=(1+|P_m|)^(-2)/|P|^2,
K(S)=product_r (1+d_(2pi L)(S_r))^(-2).
```

Apply the trilinear Holder inequality with
`p=7/4` for the two `G` factors and `s=7/6` for `K`.
Its constant is one for unnormalized Haar measure on this torus.
Indeed, write the integrand as

```text
(G_m(P)^p G_n(Q)^p)^(1/7)
 * (G_m(P)^p K(P+Q)^s)^(3/7)
 * (G_n(Q)^p K(P+Q)^s)^(3/7).
```

Then apply Holder on the product group. Translation invariance
evaluates each factor's integral. The result is

```text
integral G_m(P) G_n(Q) K(P+Q) dP dQ
 <= ||G_m||_(7/4) ||G_n||_(7/4) ||K||_(7/6).
```

The continuous norms are bounded by their full Euclidean versions:

```text
integral_(R^4) G_m(P)^(7/4) dP
 = (32/15) pi^(3/2) Gamma(1/4)/Gamma(7/4) < infinity,
||product_r (1+|S_r|)^(-2)||_(7/6) = (3/2)^(24/7).
```

For the first formula, integrate the three transverse coordinates
first, obtaining a constant times
`|P_m|^(-1/2)(1+|P_m|)^(-7/2)`. Both its origin and tail are
integrable. This is the coordinate regularity that is lost if one
replaces the kernel by a supremum over all input directions.

The same proof works on the discrete rescaled momentum group, whose
mesh is `delta=2pi/c<=2pi` for coarse period `c>=1`, using cell
measure `delta^4`. Set `G_m(0)=0` to omit the constant Gaussian
mode. On the layer `P_m=0`, its `7/4`-power sum is bounded by
`delta^(1/2) sum_(z in Z^3, z!=0) |z|^(-7/2)`. On nonzero layers,
the transverse lattice sum is bounded by a constant times
`|P_m|^(-1/2)`; the remaining decreasing one-dimensional sum is
bounded by its integral. These give a uniform norm bound. For `K`,
each one-dimensional power sum is at most `delta+3/2<=2pi+3/2`.
The finite-group Holder proof is unchanged. This covers wrapped
samples and all compatible periods without a large-volume assumption.

The [majorant diagnostic](../../scripts/probe_yang_mills_gaussian_majorant.py)
and [record](../../data/yang_mills_gaussian_majorant_diagnostic.json)
stress the scalar bounds, including exact zero and near-canceling
frequencies, and check the finite-grid Holder normalization. The
universal estimates above are analytic arguments; those finite checks
are not promoted to Lean proofs. The next calculation addresses the raw
quadratic contribution and exposes a problem with the nonlinear fine
curvature proxy. A sharper dependence on `J`, higher orders, the true
field law, and the separation/continuum spectral argument remain open.

### A logarithmic obstruction in the transported fine-curvature proxy

The Gaussian comparison distinguishes the quadratic **output** from its
remainder relative to `T Im H_fine`. The latter has no bound uniform in
block length at fixed `J`, even after the coarse frame recentering. The
following is an analytic coefficient calculation, not a Lean theorem or
an assertion about the actual evolving field law.

For two different directions `i,j`, take input color 1 on direction `i`
at momentum `p` and color 2 on direction `j` at momentum `q`. Put

```text
C_ij(p,q)=(1+exp(i p_j))(1+exp(i q_i))-2,
k=p+q,       W(p)=product_r u_L(p_r)^J.
```

The four fine plaquette generators, in order, are
`(A_i, exp(i q_i)A_j, -exp(i p_j)A_i, -A_j)`.
Their six ordered cross products give `C_ij`. Since each segment has
only one color in this test, its imaginary second coefficient is zero.
The exact mixed coefficient of the raw remainder is therefore

```text
Rraw_ij^(ij)(p,q)
 = S_L(p_i) S_L(q_j) W(p) W(q) C_ij(Lp,Lq)
   - W(k) S_L(k_i) S_L(k_j) C_ij(p,q).
```

These are coefficients of `t^2`, not second derivatives. Normalizing
the connector mean changes only its real second coefficient. The
[raw-kernel diagnostic](../../scripts/probe_yang_mills_raw_quadratic.py)
and [record](../../data/yang_mills_raw_quadratic_diagnostic.json) compare
this identity with explicit quaternion jets using original roll samples,
fine link products, and fine tile sums. Additional same-direction tests
include the ordered segment areas used below. These are finite checks;
the identities themselves follow by expanding the ordered products.

There is already a continuous-momentum lower bound. Fix `J>=4`, set
`eta=1/10`, `K=100`, `epsilon=1/10`, and restrict to

```text
|k_r| <= eta/(L sqrt(J))  for every r,
K/L <= |p| <= epsilon,                  q=k-p, L>1000.
```

Here `u_L(k_r)>=1-eta^2/(24J)` from `cos x>=1-x^2/2`.
Bernoulli's inequality gives `W(k)>=1-eta^2/6`, and the two segment
factors have product at least `L^2[1-eta^2/(12J)]`.
Also `|q|<=1.001|p|`, and
`|C_ij(p,q)-2|<=2(|p_j|+|q_i|)<0.401`, so `|C_ij|>1.5`.
Some coordinate has `|p_r|>=K/(2L)` and `|q_r|>=K/(4L)`.
The elementary bound `|u_L(theta)|<=pi/(L|theta|)` then gives
`|W(p)W(q)|<=(8pi^2/K^2)^J`. Since `|C_ij|<=6` and
`|S_L|<=L`, the first term is negligible relative to the second;
in particular `|Rraw_ij^(ij)|>=L^2` on this region.

With `lambda(p)=4 sum_r sin^2(p_r/2)`, we have
`lambda(p)lambda(q)<=4|p|^4`. Integrating this single nonnegative
squared component, with normalized Haar measure on each momentum torus,
proves

```text
integral |Rraw_ij^(ij)(p,q)|^2/[lambda(p)lambda(q)] dp dq/(2pi)^8
 >= eta^4/(32 pi^6 J^2) log(epsilon L/K).
```

The frame kernel has bounded weighted L2 norm at fixed `J` by the
preceding section. The triangle inequality thus prevents it from
canceling the divergent norm of this raw remainder. This conclusion
uses the stated independent-direction, independent-color Gaussian law;
no such orthogonality or covariance formula is assumed for Yang--Mills.

A particularly transparent finite-volume example gives the leading
logarithmic coefficient exactly. Take one coarse site and fine period
`f=L`. This is allowed by `StepData.sizes` and positive lattice sides;
patches may wind. Every nonconstant fine-grid momentum satisfies
`W(p)=0`, since one centered uniform roll is already uniform modulo `L`.
The zero input mode is omitted. Thus every predicted coarse link has
zero first coefficient: its segment mean is zero, and the two endpoints
share the same physical site frame. A coarse face is a commutator of
these links, so its entire second coefficient is zero. The frame curl
also vanishes exactly. This statement includes the actual smooth
predictor branch at fixed geometry; it does not require finding its
second frame coefficient.

Nevertheless, `T` transports the fine quadratic coefficient to
`L^2` times its spatial mean. For the one mixed input component above,
its variance times `beta^2` is

```text
V_L = L^(-4) sum_(p in (2pi/L)Z_L^4, p!=0)
                       |C_ij(p,-p)|^2/lambda(p)^2
    = log(L)/(2pi^2) + O(1).                 L odd, L -> infinity.
```

The normalization uses point covariance
`beta^(-1)L^(-4) sum_(p!=0) exp(i p.x)/lambda(p)` for each independent
real color/direction field. Wick contraction of the two different
fields gives the displayed sum, without an extra factor two.
Other direction/color monomials are orthogonal to this component.
To verify the asymptotic, near zero its summand is
`4/|p|^4+O(|p|^(-3))`; the normalized error sum is bounded uniformly.
Comparison with unit cubes gives
`sum_(0<|n|<=N) |n|^(-4)=2pi^2 log N+O(1)`:
the integral has this value, and the cell errors are bounded by a
summable `O(|n|^(-5))`. Away from zero the summands are bounded.
Substitution `p=2pi n/L` gives the claimed coefficient.

Finite sums in the diagnostic give

| L | V_L | V_L - log(L)/(2pi^2) |
| ---: | ---: | ---: |
| 3 | 0.101814 | 0.046157 |
| 7 | 0.139007 | 0.040426 |
| 15 | 0.177388 | 0.040196 |
| 31 | 0.214138 | 0.040170 |
| 63 | 0.250059 | 0.040165 |
| 127 | 0.285574 | 0.040164 |

An [independent real-space check](../../scripts/probe_yang_mills_raw_quadratic_covariance.py)
builds the plaquette bilinear form `M` and the full real Gaussian
covariance matrix `G`, then computes `tr(M G M^T G)`.
Its [record](../../data/yang_mills_raw_quadratic_covariance_diagnostic.json)
agrees with the Fourier formula within `6e-17` on fine periods 3 and 5.
This checks the real-field normalization and the absence of an extra
Wick factor; it is not a numerical proof of the asymptotic.

The logarithm is a fluctuation, with zero mean in this mixed color
component. Subtracting its vacuum expectation does not remove it.
The example concerns a proposed uniform coefficient estimate and
does not represent a continuum mass-gap construction. In particular,
the coarse output itself has zero second coefficient in this example.

### A uniform Gaussian bound for the quadratic output itself

The preceding obstruction can be avoided at the level of the second
coefficient by comparing to the **linear** fine curl instead. If
`Q2` is the full quaternion second coefficient of the recentered
predicted face, then the same Gaussian comparison satisfies the
analytic bound

```text
E |Q2|^2 <= C (J+3)^4 beta^(-2),
```

uniformly in odd `L>=3` and all compatible volumes, for `J>=4` and
with the constant input mode omitted. This bound concerns the
coefficient at the flat field. It is not a uniform Taylor remainder
for finite random fields or a bound under the evolving Yang--Mills law.

Here is a direct estimate of the missing raw part. A raw coarse link
has first symbol `l_i(p)=S_L(p_i)W(p)`. For two colors both on
direction `i`, its imaginary second symbol is

```text
W(p+q) T_L(p_i,q_i),
T_L(x,y)=sum_(0<=a<b<L)
                   [exp(i a x+i b y)-exp(i a y+i b x)].
```

Its normalized mean has the same imaginary coefficient. With the
previous `rho(theta)=1/[1+L d(theta)]`, the ordered geometric sums give

```text
|T_L(x,y)| <= C L^2 [rho(x)+rho(y)].
```

Indeed `sum_(a<b) exp(i a x+i b y)` equals
`[S_L(y)-S_L(x+y)]/[1-exp(i x)]` when the denominator is nonzero.
Its magnitude is at most `2L/|1-exp(i x)|` and also at most `L^2/2`.
Apply both estimates, and then interchange `x,y` for the second sum.
This covers exact zeros by continuity. For `J>=4`,
`|W(p)|<=C product_r rho(p_r)^4`, with an absolute constant
independent of `J`, by discarding powers down to four.

The raw plaquette second coefficient is the coarse curl of these
second link coefficients plus the six ordered cross products of
the first link coefficients. After squaring, rescaling `P=Lp,Q=Lq`,
and including the two massless covariance denominators, the first
part is bounded by a sum of integrals of the form

```text
integral [(1+|P_i|)^(-2)+(1+|Q_i|)^(-2)]
           K8(P+Q)/[|P|^2 |Q|^2] dP dQ,
K8(S)=product_r (1+d_(2pi L)(S_r))^(-8).
```

All powers of `L` cancel. These integrals are uniformly finite.
In fact, on the rescaled torus,

```text
integral K8(P+Q)/|Q|^2 dQ <= C/(1+|P|^2).
```

For `|P|>1`, write `S=P+Q` and split at `|S|=|P|/2`, using torus
distance. The inner part has `|Q|>=|P|/2`. On the outer part,
`K8(S)<=C |P|^(-2) K2(S)`, where `K2=product_r(1+d(S_r))^(-2)`.
The convolution of `K2` with `|Q|^(-2)` is uniformly bounded:
use boundedness of `K2` on `|Q|<=1`, local integrability of
`|Q|^(-2)` in four dimensions, and the uniformly bounded L1 norm
of `K2` outside that ball. This also treats `|P|<=1`.
It remains to integrate

```text
(1+|P_i|)^(-2)/[|P|^2(1+|P|^2)],
```

which is integrable at zero. On a dyadic shell of radius `R>=1`,
the coordinate weight has integral at most `C R^3`, whereas the
denominator contributes `O(R^(-4))`; the resulting `O(R^(-1))`
dyadic series converges.

The same estimates hold for discrete cell measure `delta^4`,
`delta=2pi/c<=2pi`, with each zero covariance mode omitted.
The local singular sum is bounded by four-dimensional shell counting.
The weighted shell count at radius `R>=1` is at most `C R^3`, since
`delta sum_n(1+|delta n|)^(-2)<=delta+2` and the other three
coordinates have at most `C(R/delta+1)^3` choices. These give the
same convolution and integrability bounds uniformly in `delta`.

For the cross products of the first link coefficients use
`|l_i(p)|<=C L product_r rho(p_r)^4`. Their squared Gaussian
integrals factor into two uniformly finite integrals of
`product_r(1+|P_r|)^(-8)/|P|^2`. This proves an absolute uniform
bound for the raw imaginary second coefficient. Add the preceding
frame bound to obtain `C(J+3)^4` for the recentered coefficient.
Finally its real second coefficient is `-|fbar|^2/2`.
The same first-symbol bound controls the covariance of `fbar`, and
Gaussian fourth moments control this real coefficient as well.

This changes the next target. The quadratic contribution of
`T Im H_fine` cannot simply be put into a uniformly small error.
One can instead retain the fine linear curl as the Gaussian proxy,
or track the composite fine-curvature term and its cancellations
explicitly. Neither choice yet supplies a gauge-fixed comparison for
the true field law. Linear-cubic covariance terms enter energy at
the same order as the square of the quadratic coefficient, and a
uniform higher-order/branch estimate is still required. No
renormalization prescription, nonlinear moment closure, or mass gap
is proved by these coefficient bounds.

There is a useful but limited exponential consequence at the coefficient
level. At finite volume each real component of `beta Q2` is a quadratic
form `Z^T M Z` in standard real Gaussians. The second-moment bound controls
both `tr(M)` and the Hilbert--Schmidt norm of its symmetric matrix by
`C(J+3)^2`. Diagonalizing that matrix and expanding
`-log(1-2s lambda)/2-s lambda` gives

```text
log E exp[s(Z^T M Z-tr(M))]
 <= s^2 ||M||_HS^2/[1-2|s| ||M||_op],
                         2|s| ||M||_op < 1.
```

The operator norm is at most the Hilbert--Schmidt norm. Applying this
to both signs and then Holder to the four quaternion components proves,
for absolute positive constants `c,C`,

```text
E exp[c beta |Q2|/(J+3)^2] <= C.
```

This is exponential integrability of the **absolute quadratic
coefficient**. It does not permit exponentiating its square. For any
nonzero homogeneous quadratic polynomial in a finite-dimensional
nondegenerate Gaussian vector, `E exp(s |Q2|^2)` is infinite for every
`s>0`: on a cone where the polynomial is nonzero, its quartic growth
in the exponent dominates the Gaussian quadratic decay. Thus an
exponential energy estimate cannot substitute the untruncated Taylor
polynomial for the compact group-valued predictor. Controlling a
small-field region, the nonlinear remainder, and the complementary
field configurations remains necessary.

The [separate verification record](../../data/yang_mills_frame_alignment_verification.json)
binds all 80 source inputs and axiom reports. A fresh isolated rebuild of
46 upstream modules and 76 proof modules checked **1016 endpoints**, all
using only `propext`, `Classical.choice`, and `Quot.sound`. This includes
the previous all-branch remainder interface and eleven additional
endpoints for quaternion jets, second-frame cancellation, weighted
coefficient covariances, and the cancellation of site differences
into the coarse curl.
The complete analytic stability, ribbon-counting,
local-energy chessboard, sharp noise-threshold and optimized iteration
arguments are not claimed as Lean endpoints. Neither are the subsequent
rectangle balance, linear blocking, compact-noise, predictor-derivative,
frame-Hessian, full finite-geometry Taylor calculations, and the
analytic quadratic predictor and Fourier-symbol applications.
The Gaussian integral bounds, transverse-coefficient calculation,
logarithmic proxy obstruction, quadratic-output bound, and joint Wilson
branch/remainder estimates are also analytic/numerical additions, not
formal endpoints. The color-rotation mixed-moment countermodel is likewise
an analytic finite-dimensional example, not a new Lean endpoint. The
periodic predictor cubic certificate uses exact rational number-field
arithmetic; its Taylor application and the derivative-margin covariance
argument are not new Lean endpoints either.
All 80 local source hashes, 46 upstream source hashes, and 246 downloaded
log/audit hashes were checked before installing the record. The new
proof-module compiler log is empty. Replay with
`python3 scripts/verify_yang_mills_frame_alignment.py --checkout PATH_TO_PINNED_YM`.
It uses Lean 4.32 and pinned Mathlib dependencies; it does not replay the full
construction. These checks are separate from the 403 retained-response
endpoints in the main project.

Bounded measurable closure, support localization, and finite covariance
iteration are now proved. A separation schedule and a decay rate that
survives support growth, weak coupling, and the continuum limit remain open.
A blocking step has not been identified with a fixed interval of physical
imaginary time.
The original weak-coupling
limits hold for fixed geometric
objects; growing patches, decay with separation, and a physical-time/continuum
limit remain open. Small absolute loop error alone does not bound normalized
correlations. The alignment estimates do not need a separate small-branch
probability or a uniqueness assumption. The noisy-kernel extension uses
uniqueness through the proved viable-branch contract. No mass gap is proved.

## Mass-gap obstruction attack (2026-11-11)

The upstream `EveryPhase.light_bound` bounds the spectral mass in `(0,u]` by
`M_w u²`. Its constant depends on the finite word polynomial `w`: a spatial
locality radius, its vacuum-vector norm, and its adjoint-vector norm. Uniformity
over phases for each fixed word does not give uniformity over normalized states.
`EveryPhase.inverse_square` consequently supplies polynomial heat decay for
each word, rather than a common positive exponential rate.

[Infrared.lean](Infrared.lean) replaces the compact-phase supremum in this
estimate by the actual two vector norms in the chosen phase. It also proves
a quantitative limitation on using density: if `x` lies in `(0,ε]` and a
localized word vector approximates it within `‖x‖/4`, its shell price satisfies
`price * ε² ≥ (9/16) ‖x‖²`. Qualitative density supplies no upper bound on this
price. The hypothesis `LowEnergyLocalization` states the missing upper bound
explicitly; the conditional theorem then makes the actual phase's spectral
projection onto `(0,ε]` vanish, including continuous spectrum.

[CommutatorShell.lean](CommutatorShell.lean) attacks the support-volume
overestimate in the shell proof. For the upstream time-averaged vacuum
commutator `D_w(x)`, the improved inequality is

```text
μ_w((0,u]) ≤ κ u² ∫ |D_w(x)| dx,       0 < u ≤ 1,
κ = 32 π volume(B₃(0,1)) / Probe.pref Space3.
```

For words made from compactly supported test functions, the new
`finite_commutator_integrable` discharges integrability using locality and
finite spectral measures. `finite_commutator_light_bound` therefore gives
this inequality directly for those observables in the constructed phase.
The general version retains integrability as an explicit hypothesis. The
proof keeps the actual spatial integral instead of replacing it with the
volume of a support ball times a sup-norm estimate. It does not prove a
uniform bound on that integral.
The adjoint observable still occurs inside `D_w`; its dependence has not been
assumed away. This adapted proof retains the upstream
[license](LICENSE.upstream) and [notice](NOTICE.upstream).

The concrete next target is `CommutatorLocalization`: at some fixed
`0 < ε ≤ 1`, every state `x` in the low-energy band has a word approximant `v`
such that `‖x-v‖ ≤ ‖x‖/4` and `κ ε² ∫ |D_v| ≤ ‖x‖²/4`.
`no_low_energy_of_commutator_localization` proves that this would exclude the
band in the **same reconstructed phase**. The analytic target remains open;
neither UV estimates, finite-dimensional Gram coercivity, nor vacuum uniqueness
supplies it. A common positive exponential decay rate is a separate sufficient
route: the main project's existing `OSPhysicalDecay` allows the exponential
prefactor to depend on the observable.

The main-project [OSOneTimeGap](../../UnifiedTheory/Clay/YangMills/OSOneTimeGap.lean)
proves that a strict squared-norm contraction `q < 1` at one physical time
`T > 0`, on all centered finite combinations, gives the resolvent gap
`(1-q)/(2T)`. A normalized uniform inverse-square estimate also suffices.
[LowEnergyProjection](../../UnifiedTheory/Clay/YangMills/LowEnergyProjection.lean)
proves dense-set and approximation criteria and a scalar spectral-mass
counterexample to upgrading word-dependent polynomial constants to a gap.
These conditional results do not establish the analytic estimate for Yang–Mills.

The next attack tested whether the existing finite-lattice transfer estimate
could supply that physical-time contraction by batching many time steps.
[WilsonSlabRateObstruction](../../UnifiedTheory/Clay/YangMills/WilsonSlabRateObstruction.lean)
proves that it cannot: at spacing `a = 1/(n+1)` on a unit spatial torus, the
available norm cap after one physical unit of time is

```text
q_n = (1 - exp(-24 β_n (n+1)^3))^(n+1) → 1
```

whenever `β_n ≥ 1` eventually. More generally, this estimate can reach a
target `q < 1` in `k` steps only if `k exp(-A) ≥ 1-q`, where `exp(-A)` is
its one-step improvement. This is a limitation of the proved upper bound,
not a claim that the actual operator norm tends to one. A useful replacement
must control the physical slab without this spatial-volume penalty.

The subsequent attack uses the actual SU(2) ground-law transfer instead of
this minorization cap. [WilsonSlowModeEnergy](../../UnifiedTheory/Clay/YangMills/WilsonSlowModeEnergy.lean)
proves, for every continuous real observable,

```text
∫ (V/N_links) f² dμ_ground ≤ C(β) ∫ f² dμ_ground + 8 loss(f),
C(β) = 16 envelope(β) + 8/β → 0.
```

This controls the observable's own squared-amplitude weight, not just the
vacuum law. It is a bare spatial-action estimate, not a Hamiltonian gap.

[WilsonLowFieldCompression](../../UnifiedTheory/Clay/YangMills/WilsonLowFieldCompression.lean)
retains the favorable volume dependence in high-density suppression. Write
`P` for the ground-state transfer step, `r=8 envelope(β)`, and
`L=1-energyCutoff(r)`. Then, for `β≥1`,

```text
‖(P-LPL)f‖² ≤ 4 β^(-N_links) ‖f‖².
```

The norm is exactly the same ground-law L2 norm on both sides. The cutoff
vanishes above total action density `2r`; it does not require every plaquette
to be small. All nonlinear interactions and the actual ground law remain in
`LPL`. No Gaussian replacement or rare-event hypothesis is used.

[WilsonLowFieldIteration](../../UnifiedTheory/Clay/YangMills/WilsonLowFieldIteration.lean)
controls error accumulation for these actual iterates:

```text
‖(P^k-(LPL)^k)f‖² ≤ 4 k² β^(-N_links) ‖f‖².
```

At spacing `a=1/(j+1)` on a unit spatial torus, take `k=j+1` and
`N_links=3(j+1)^3`. `physical_dynamics_approximated` proves that the error
tends to zero for every sequence with bounded ground norm and `β_j≥2`.
If also `β_j→∞`, the density cutoff shrinks to zero. For gauge-invariant
inputs, the gauge-invariant cutoff and the existing `step_full`/`step_gauge`
identities identify these steps with full physical Wilson dynamics.

`volume_uniform_physical_dynamics_approximated` extends this to arbitrary
spatial lattice sides `s_j+1 ≥ j+1`. The physical side `(s_j+1)/(j+1)` may
grow without bound: the error is dominated by
`4 (j+1)² 2^(-(j+1)) → 0`, independently of that spatial side.

[WilsonVacuumCompression](../../UnifiedTheory/Clay/YangMills/WilsonVacuumCompression.lean)
now removes the vacuum exactly. With the actual ground law `mu`, put
`Pi f = f - integral(f, mu)` and `E_k = Pi (LPL)^k Pi`. It proves

```text
‖P^k Pi f - E_k f‖² ≤ 4 k² β^(-N_links) Var_mu(f).
|<Pi g, P^k Pi f - E_k f>|²
    ≤ 4 k² β^(-N_links) Var_mu(f) Var_mu(g).
```

`Pi f` is orthogonal to the actual complex Hilbert-space vacuum. For physical
inputs the first estimate is also proved directly for the original normalized
Hilbert-space transfer powers. The error tends to zero at one physical time,
uniformly over growing spatial boxes, for variance-bounded observables even
when their means are unbounded. `E_k` has exactly zero mean; it is
`Pi (LPL)^k Pi`, not the generally different `(Pi LPL Pi)^k`.

This removes high **total density** with a controlled error in the excited
sector. It does not prove existence of a continuum or infinite-volume limit
or identify the lattice route with the external family. The precise next
dynamical target is `‖E_k f‖ ≤ q ‖Pi f‖` with one `q<1`, uniformly along a
physically calibrated coupling/spacing trajectory and over growing physical
volume. The proved transfer criterion gives the original norm bound with
constant `q + 2 k sqrt(rate)`. That error must fit inside the margin below one.
The approximation assumptions `β_j≥2` alone do not supply a calibrated
trajectory, nontrivial continuum states, or this strict contraction.

[WilsonClusterCompression](../../UnifiedTheory/Clay/YangMills/WilsonClusterCompression.lean)
uses the connected-cluster estimates to construct one continuous,
gauge-invariant cutoff `chi` for clusters at **every** spatial root. It equals
one whenever a cluster has at least `m` plaquettes above twice the existing
shrinking defect threshold. For `beta >= 256`, with `N` possible plaquette
roots, it proves on the actual ground-law norm

```text
||P f - (1-chi) P ((1-chi) f)||²
    <= [8 N / (2 beta + 5)] 2^(-(m-1)) ||f||².
```

Detailed balance controls both input and output removal, including inputs
concentrated on rare configurations. Exact vacuum subtraction gives the same
coefficient times `Var(f)` for `P Pi f - Pi (1-chi) P (1-chi) Pi f`.
The cutoff is gauge invariant. The explicit factor `N` must be paid as the
volume grows; a fixed cluster-size cutoff does not give a volume-uniform
error. This controls removal of large clusters, not contraction of the
retained dynamics. Small-cluster suppression and pointwise curvature still
do not bound all non-vacuum modes. The earlier masked-update counterexample
in `WilsonMaskedCoercivityObstruction` remains relevant.

A check of outside results did not supply this remaining estimate.
[Shen–Zhu–Zhu](https://arxiv.org/abs/2204.12737) assumes a strong-coupling range.
The [one-cube proposal](https://hexagonmath.org/2610.00341v4) explicitly leaves
its cube estimate along the continuum tuning open. Neither paper's claims
have been imported as axioms or treated as a proof of the missing bound here.

Inspection of the pinned RG definitions also excludes an immediate
strong-coupling shortcut. `RG.Levels.fits.delayed` gives `hatBeta m > 1` at
every submitted level; at level zero, `hatBeta 0 = clock.bar` and
`Family.Makes.wilson.reaches` identifies the actual reference coupling with
that value. The levels run from the reference scale toward the ultraviolet;
the existing calibration does not supply additional infrared blocking into a
strong-coupling regime. `KernelChoices.penalty` is a block-kernel parameter,
and choosing it freely is not a proof of a physical Hamiltonian gap. Numerical
thresholds from a different Wilson normalization cannot be transplanted here.

The [Rohan Arun auto-research repository](https://github.com/rohanarun/yang-mills-mass-gap-auto-research)
was reviewed at `3e4346626680f8ef782d0e2daca99056428d9c7d`; see the
[local review and replay record](../../data/yang_mills_rohan_research_review.json).
All nine cited source hashes match our pinned construction. Independent runs
of its endpoint and buffered-posterior Python checks passed: 12 convolution
certificates, 792 rational remainder cases, 12 radial integrals, symbolic
posterior identities and 10 buffered-chain cases. These are finite controls;
no new Yang–Mills decay estimate or independent Lean replay is claimed.

Its variable-time averaging argument improves the written support cost to
`F(u) <= 768 r² M u²` for `r>0`, `u>0`, `2ru<=1`, where
`M=||A Omega||²+||A* Omega||²`. The inspected Lean theorem assumes the
rescaled spectral bound and verifies its scalar optimization. The actual
measure-rescaling bridge remains to be formalized. Preparation costs still
prevent a normalized uniform estimate. Its connected-source audit also
retains the covariance term after integrating out the remaining field:
`connected = E[conditional cumulant] + Cov(normalized one-marker ratios)`.
That covariance requires independent spatial control. Predictor truncation
or noise smoothing alone does not provide it.

Run `python3 scripts/verify_yang_mills_mass_gap_route.py local` for the
Lean 4.28 reductions. After building the pinned upstream dependency tree, run
`python3 scripts/verify_yang_mills_mass_gap_route.py external --checkout PATH`
for the Lean 4.32 shell and localization results. Both stages audit the exact
theorem endpoints and record `mass_gap_proved: false`.

After a successful `constructed` or `full` integration run, reproduce the
nontriviality, bounded-packet, and actual-PVM heat-criterion checks with
`python3 scripts/verify_yang_mills_external_excitation.py --construction-record PATH/result.json`.
The checker verifies the construction inputs and hashes its imported review
and adapter objects before freshly compiling all three modules and their exact axiom audit.

## Reproduction

From the UnifiedTheory repository root, install the pinned toolchain and run:

```sh
elan toolchain install leanprover/lean4:v4.32.0
python3 scripts/verify_external_yang_mills.py adapter
python3 scripts/verify_external_yang_mills.py constructed
python3 scripts/verify_external_yang_mills.py full
```

The stages are increasing in scope; running `full` directly includes the
earlier checks. `integrity` alone checks upstream hashes and the four
specification-correspondence declarations without a Lean build. `adapter`
compiles the unchanged public specification and the existing local interface
sources under the pinned toolchain, compiles the bridge, and audits its named
proof dependencies. `constructed` also runs the upstream source build and
fresh review checks, then compiles and audits the construction adapter.
`full` additionally replays the upstream Comparator procedure. Its macOS
mode does not provide Linux Landrun isolation or a second kernel.

The runner creates dated logs and a `result.json` in
`tmp/ym-integration-runs/`. It checks source hashes before and after, rejects
changed pins, and permits only `propext`, `Classical.choice`, and `Quot.sound`
in audited endpoint dependencies. The original local interface files can
emit newer-toolchain linter warnings; the new adapters must compile without
warnings. Interrupted, failed, or disk-blocked stages are never a successful
construction verification.

Upstream reports about 52 GiB for a completed dependency/build tree, plus
space for verification tools. Allow at least 60 GiB free for a full replay.
Use `--checkout /larger/disk/YM --output-root /larger/disk/ym-runs` to move
the downloads, builds, and run objects. `--threads` defaults to 4. The runner
terminates its process group if free space falls below `--reserve-gib`
(default 5); it does not remove unrelated files or old research evidence.

The upstream [assessment and reproduction documentation](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/docs)
describe the independent review. Those historical results do not substitute
for this repository's own recorded verification stages.
