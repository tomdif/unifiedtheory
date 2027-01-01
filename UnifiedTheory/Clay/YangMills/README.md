# Yang–Mills research program

Current review: **2026-11-12**. **This repository has not certified a nontrivial
continuum Yang–Mills theory with a positive finite physical mass gap.** All twelve full-target
requirements are open in the [requirements ledger](../../../data/yang_mills_requirements.json).

The [October external construction integration](../../../external/yang_mills/README.md)
pins the Yang–Mills group's November 10 release in a separate Lean 4.32.0
environment. Seventeen adapter endpoints have passed kernel and standard-axiom
checks: they translate the upstream Wightman specification into local field,
locality, adjoint, cyclicity and translation-vacuum statements. The larger source
build was moved to the supplied RunPod after the local disk-capacity stop.
That source build and all 43 review modules passed; the construction adapter
also compiled and its two endpoints passed their standard-axiom checks.
The four Comparator controls and public-submission check passed. Acceptance
then hit the persistent-volume quota; acceptance passed on separate scratch
storage, and OPE passed too. All three targets passed across these runs. A
fresh constructed replay and the 20
[Excitation](../../../external/yang_mills/Excitation.lean),
[EnergyWindow](../../../external/yang_mills/EnergyWindow.lean), and
[HeatGap](../../../external/yang_mills/HeatGap.lean) endpoint checks passed.
The selected phase supplies a non-vacuum word in the local field interface
and a nonzero packet in `(delta,R]` with two-sided heat-correlation bounds.
The lower endpoint depends on the packet. The gap for the actual PVM is
proved equivalent to a uniform strict heat contraction at one positive time;
the analytic contraction and local Hamiltonian-spectrum conversion remain open.
The [verification record](../../../data/yang_mills_external_verification.json)
and [requirement mapping](../../../data/yang_mills_external_integration.json)
distinguish these checked implications from the remaining existence, physical
identification and spectral obligations. The external assessment does not prove
a mass gap.

The [mass-gap obstruction attack](../../../external/yang_mills/README.md#mass-gap-obstruction-attack-2026-11-11)
adds a sharper shell estimate using the actual spatial commutator integral,
an explicit low-energy localization target for the upstream phase, and
[OSOneTimeGap](OSOneTimeGap.lean) and [LowEnergyProjection](LowEnergyProjection.lean)
criteria in the main toolchain. Integrability of the commutator is proved for
compactly supported word observables. [WilsonSlabRateObstruction](WilsonSlabRateObstruction.lean)
shows why batching the current finite-volume contraction cap does not give a
uniform physical-time bound. The actual-transfer follow-up in
[WilsonSlowModeEnergy](WilsonSlowModeEnergy.lean),
[WilsonLowFieldCompression](WilsonLowFieldCompression.lean), and
[WilsonLowFieldIteration](WilsonLowFieldIteration.lean) proves low-density
compression with error vanishing at fixed physical time, uniformly over growing
boxes under the stated lattice scaling.
[WilsonVacuumCompression](WilsonVacuumCompression.lean) removes the actual
vacuum exactly, controls the error by variance alone, and identifies the
original physical Hilbert-space transfer. A strict contraction of
`Pi (LPL)^k Pi` along a physically calibrated trajectory and the
continuum/infinite-volume bridges remain open.
[WilsonClusterCompression](WilsonClusterCompression.lean) removes large
high-defect clusters at every spatial root with a proved squared operator
error `8 N/(2 beta+5) * 2^(-(m-1))`, also after vacuum subtraction. The cutoff
is gauge invariant. The root count grows with volume and the retained dynamics
still require a strict contraction estimate.
Eighty-six theorem endpoints have passed
axiom checks. The analytic estimate that would exclude low-energy states has
not been proved; the [record](../../../data/yang_mills_mass_gap_route_verification.json)
does not claim a mass gap.

A separate retained-response attack has **403 checked theorem endpoints**;
see the [replay record](../../../data/yang_mills_retained_contraction_verification.json).
[GibbsResponseContraction](GibbsResponseContraction.lean) turns a within-fiber
action oscillation bound `C` into the variance factor `1-exp(-C)` for a source
supported in the integrated block. [WilsonRetainedBlockContraction](WilsonRetainedBlockContraction.lean)
identifies both laws with actual Wilson marginals and proves, for SU(2),
`Var(response F) <= (1-exp(-24*abs(beta)*card(T))) * Var(F)`.
This holds after arbitrary previous elimination, without assuming the evolved
action still has Wilson form. The factor has no total-volume or earlier-elimination
count, but depends on the new block size. Its fixed-block weak-coupling limit is one.

[SU2PlaquetteResponseContraction](SU2PlaquetteResponseContraction.lean) improves
the loss to an inverse-square function of the coupling for one actual plaquette.
If the eliminated link belongs to that plaquette and `beta >= 0`, then
`Var(response Fp) <= (1-exp(-100)/(4*(1+12*beta)^2)) * Var(Fp)` under the
original periodic Wilson law (`n>1`). The unit norm of the single plaquette's
weighted staple prevents cancellation in the existing SU(2) covariance floor.
Its conditional variance is at least `exp(-100)/(1+12*beta)^2`; its original
variance is at most four. The exact law of total variance gives the stated
fractional loss. The constant is conservative and independent of lattice volume.

A second contraction is now proved for the actual nonlinear first response.
[WilsonSecondResponseContraction](WilsonSecondResponseContraction.lean) uses
its proved support of at most eighteen links after an independent first block.
Integrating that whole support under the true evolved law yields
`Var(R2) <= (1-exp(-432*abs(beta))) * Var(R1)`; the second block need not be
independent. Its law is identified as a pushforward of the original Wilson
probability. [WilsonSingletonResponseBridge](WilsonSingletonResponseBridge.lean)
identifies the singleton-block and one-link coordinate APIs, including normalized
responses and variances. For a first link incident to the plaquette, the two
losses therefore compound:
`Var(R2) <= (1-exp(-432*beta)) * (1-exp(-100)/(4*(1+12*beta)^2)) * Var(Fp)`
for `beta>=0`, `n>1`. For a singleton first elimination and `beta>=1`, the
new three-spoke argument below improves the second loss to an explicit
inverse power of the coupling.

[ResponseLossIteration](ResponseLossIteration.lean) checks the quantitative
obstruction to extending these bounds. The scalar comparison envelope
`product(j=0..k-1, 1-r^(j+1))` is at least `2/3` at every depth when
`0<=r<=1/4`, even though every step strictly contracts when `r>0`. With
`r=exp(-24*abs(beta))`, these are precisely the comparison factors for the
test schedule of block sizes `j+1`. This is a counterexample to the inference
from summably small step losses to decay, not a constructed Yang–Mills law
or a disproof of its mass gap.

[WilsonRetainedSmallRotation](WilsonRetainedSmallRotation.lean) improves the
comparison cost for small moves after **arbitrary** previous elimination:
changing one retained link by quaternion chord distance `d` changes the exact
effective action by at most `12*abs(beta)*d` (`n>1`). Thus a rational rotation
with parameter `t` satisfying `abs(beta*t)<=1` costs at most `exp(24)` in the
true retained-link conditional density. For every continuous nonlinear test
`f`, its squared rotation difference has conditional expectation at most
`2*(exp(24)+1)*Var(f)`. This establishes the law-comparison side of a possible
polynomial variance estimate; a lower rotation-energy estimate is still needed.

[SU2ResponseAlignment](SU2ResponseAlignment.lean) gives a global shape bound
for the **actual first one-link plaquette response**, for every exterior.
Write `Rmin=2-2*axisMean(12*beta)` and let `D` be the sum of squared quaternion
distances from the six exterior staples to the target plaquette's unit staple.
For `beta>=0`,
`R-Rmin >= beta*exp(-100)/(2*(1+12*beta)^2)*D`.
The proof integrates the established covariance floor along radial segments
and identifies the plaquette's additive constant as exactly two. At positive
coupling, attaining `Rmin` forces all six staples to align. This controls
height above the aligned value, not fluctuations around the retained-law mean.

[SU2NonlinearResponseRotation](SU2NonlinearResponseRotation.lean) treats the
aligned configuration explicitly. Rotating one of the other five staples with
parameter `t` gives `R(t)-R(0)>=t^2/48` for `beta>=1`, `0<=t<=1`.
At `t=1/(beta+1)` this is at least `1/(48*(beta+1)^2)`, despite a zero first
derivative at alignment. Conversely, if the other staples sum to zero,
rotating only the target staple is exactly invisible. A proposed uniform
rotation frame must therefore include other staples and handle second-order
variation. The aligned-path estimate alone is not such a frame bound.

The separate [numerical frame diagnostic](../../../data/yang_mills_response_frame_probe.json)
tests 30 signed rotations of the five other staples with the target fixed at
one. It sampled 161 configurations and ran six local optimizations at each
of `beta=1,3,10,30,100`, with `t=1/(1+12*beta)`. The smallest observed squared
response sum divided by `t^4` was attained at alignment in each case, ranging
from about `0.793` to `0.374`. Each selected minimum was reevaluated with
70-digit arithmetic. This is a finite falsification search, not a proved
positive infimum or a simulation of the interacting Wilson law. Replay it with
`python3 scripts/probe_yang_mills_response_frame.py`.

A uniform **adaptive local-response witness** is now proved for every
six-staple configuration, using one or two of three non-target staples.
[SU2MeanTaylor](SU2MeanTaylor.lean) derives a global quadratic remainder for
the actual normalized Haar mean, with coefficient `12*beta^2*norm(B)`, and
represents its derivative by the actual connected covariance. The established
covariance floor supplies a nonzero ambient gradient uniformly for `norm(A)<=6`.
These are discharged estimates, not assumptions supplied to the final witness.

[QuaternionPairedRotation](QuaternionPairedRotation.lean) and
[QuaternionResponseWitness](QuaternionResponseWitness.lean) supply the geometry.
Either a single staple has a substantial tangent component of that gradient,
or two staples have substantial radial projections of the same sign. In the
second case, take a common unit tangent `W` and move them to `c*Vi+s*W` and
`c*Vj-s*W`, where `c=cosine(t)`, `s=sine(t)`. Their tangent changes cancel
exactly; their sum changes by `(c-1)*(Vi+Vj)`. The quadratic remainder controls
both cases, including configurations where single-direction derivatives vanish.

[SU2PairedResponseWitness](SU2PairedResponseWitness.lean) binds this argument to
the exact response `R(A,B)=2-2*tiltMean(beta,A,B)`. Set `k=exp(-100)/4`. For
`beta>=1`, every six-unit-staple configuration admits a change of one or two
of three non-target staples, each by chord distance at most `2*t`, with

`t = k/(384*beta*(1+12*beta)^2)`,

`abs(Rnew-Rold) >= delta = k^3/(384^2*beta*(1+12*beta)^6)`.

In particular, `delta >= k^3/(384^2*13^6*beta^7)` and `beta*t<=1`.
The replacements are literal unit quaternions. The selected indices are
proved distinct from the target, and a paired replacement uses distinct indices.
This is an all-configuration local oscillation bound, not just an aligned-path
estimate or a numerical search.

The separation persists on a neighborhood: for any scalar center, one of the
old and new field values has response distance at least `delta/4` from that
center throughout the field ball of radius `delta/(16*beta)`. That radius has
an explicit inverse-eighth-power lower bound. The chosen motions depend on the
configuration; they are not claimed to define a Haar-preserving map.

The **lattice-link realization is now proved** in
[WilsonStapleSpokes](WilsonStapleSpokes.lean) and
[WilsonLatticeResponseWitness](WilsonLatticeResponseWitness.lean).
For every direction, both orientations, every incident target plaquette,
and every exterior on a periodic lattice with `n>1`, one or two of three
transverse links realize the witness. Each link step has exactly the intended
staple chord. The target staple and central link are unchanged. The geometry
also covers `n=2`, without assuming that all surrounding links are distinct.
The response is identified with the existing normalized Wilson conditional
plaquette source. The final configuration differs on at most two links, each
by at most `4*t`; the individual path steps are bounded by `2*t`.

[WilsonWitnessMarginalCost](WilsonWitnessMarginalCost.lean) proves that the
witness costs at most `48*abs(beta)*t<=48` under the true evolved action,
provided its three controlling spokes remain available. They automatically
remain after integrating out the central link. The combined endpoint
`conditional_weight_witness` gives the same conditional-response separation
and a lower ratio `exp(-48)` for the actual integrated Wilson weight of the
witness versus the starting exterior. For later eliminations, the action-cost
theorem does not assert that the response itself is preserved.

[SU2HaarChordBall](SU2HaarChordBall.lean) also proves that every SU(2) chord
ball of radius `8/K` has normalized Haar mass at least `(2*K+1)^(-8)` for
positive integer `K`. Every product of three such balls has product Haar mass
at least `(2*K+1)^(-24)`, uniformly in its center. The proof uses the constructed
quaternion matrix representation and the existing finite-grid Haar estimate.

The **polynomial second-step variance loss is now proved**. The argument
controls actual conditional probabilities through their normalized integrals:
[WilsonSpokeContinuity](WilsonSpokeContinuity.lean) bounds arbitrary one-spoke
response changes by `4*beta*chord`, and the evolved action costs at most
`12*beta*chord`. [WilsonSpokeFiber](WilsonSpokeFiber.lean) constructs the actual
three-link fiber of the existing retained `blockAction`, proves its cardinality,
and transports the response witness into that same fiber. All generated
interactions remain in its action.

[GibbsPeakPatch](GibbsPeakPatch.lean) bounds the conditional partition by its
maximum density. Choose an action minimizer in each compact three-link fiber,
then use the already proved nearby response witness. For any scalar center,
one endpoint is separated from it by at least `delta/2`. On a product of chord
balls of radius `8/K`, the response changes by at most `96*beta/K`, and the
action changes by at most `288*beta/K`. With `K=ceil(384*beta/delta)` and
`delta<=1`, this patch stays at response distance `delta/4` and at action cost
at most `49` from the minimum. [SU2ProductPatch](SU2ProductPatch.lean) and
[SU2PeakVariance](SU2PeakVariance.lean) therefore give the normalized centered
integral lower bound

`exp(-49)*delta^2/(16*(2*K+1)^24)`.

[WilsonSpokeVariance](WilsonSpokeVariance.lean) removes the grid ceiling and
proves the explicit **conditional variance floor** `v(beta)=c/beta^206`, where

`c0=(exp(-100)/4)^3/(384^2*13^6)`,

`c=exp(-49)*c0^26/(16*1536^24)>0`.

The exponent is conservative. The same positive constant works for every
exterior, every direction and incident target, and every periodic lattice
with `n>1`, at `beta>=1`. The singleton source bridge identifies this observable
with the genuine normalized first plaquette response after the central link
is integrated. Statements about other elimination sets concern the original
response evaluated on those fibers, not an identification with later responses.

[WilsonPolynomialResponseContraction](WilsonPolynomialResponseContraction.lean)
then applies total variance under the true retained law. Integrating the three
controlling spokes removes at least `v(beta)` of variance. Since the first
response has variance at most four,

`Var(R2) <= Var(R1)-v(beta) <= (1-v(beta)/4)*Var(R1)`.

The factor is proved to lie in `[0,1)`. The second law is identified as a
pushforward of the original interacting Wilson law, and the two integrations
compound to

`Var(R2) <= (1-v(beta)/4)*(1-exp(-100)/(4*(1+12*beta)^2))*Var(Fp)`.

This establishes polynomial loss through the second nonlinear integration.
The following results control the response after four outgoing links are
integrated, and now prove a further polynomial conditional variance loss.

The next response now has an analytic route beyond the first one-link formula.
[SU2TiltMixtureVariance](SU2TiltMixtureVariance.lean) treats the joint density
proportional to `exp(-C(y)+2*beta*inner(q,S(y)+H))`, where `q` is a unit
quaternion and `y` ranges over arbitrary compact neighboring variables.
The continuous outer action `C` may contain unrestricted interactions.
If `norm(S(y)+H)<=6` for every `y`, the exact joint law satisfies

`Var(inner(q,B)) >= k*norm(B)^2/(1+12*beta)^2`, with `k=exp(-100)/4`.

The proof conditions on the neighbors and then integrates under their actual
Gibbs marginal. This bounds the central spin's variance; it is not a variance
lower bound for the later retained response. The corresponding ambient-field
source derivative is also proved, without assuming an ellipticity estimate.
[SU2CoupledMeanTaylor](SU2CoupledMeanTaylor.lean) proves a global quadratic
remainder `12*beta^2*norm(B)*norm(D)^2` for its normalized mean and represents
its derivative as a covariance gradient. The bounds do not depend on the
number of neighbor variables or the oscillation of `C`.

Only **two selectable staples** are needed for a response witness.
[QuaternionTwoRotation](QuaternionTwoRotation.lean) handles opposing radial
gradients by rotating the pair while preserving its sum exactly. The response
stays unchanged during this preparatory motion, but a useful tangent direction
appears. [QuaternionTwoResponseWitness](QuaternionTwoResponseWitness.lean)
then moves one staple at a smaller scale. It proves a signal of at least
`ell*t^3/4` from a gradient floor `ell` and quadratic remainder constant `K`,
assuming `0<t<=1` and `64*K*t<=ell`. Each final replacement has chord at most `4*t`.

[SU2TwoResponseWitness](SU2TwoResponseWitness.lean) applies this to the actual
six-staple one-link formula. More generally,
[SU2CoupledResponseWitness](SU2CoupledResponseWitness.lean) applies it to the
fully integrated coupled model above. For a unit target, `beta>=1`, and
`t=k/(384*beta*(1+12*beta)^2)`, two replacements change `R(H)=2-2*E[inner(q,B)]`
by at least

`delta2=k^4/(384^3*beta^2*(1+12*beta)^8) >= k^4/(384^3*13^8*beta^10)`.

The coupled model is now **identified with the actual four-link Wilson
response**, and its two-staple witness is realized by literal boundary links.
[WilsonOutgoingStarModel](WilsonOutgoingStarModel.lean) derives the action and
backward-target dictionary by integrating all four outgoing links at a vertex.
It proves the field bound for every exterior and every neighbor configuration.
[WilsonStarConditionalBridge](WilsonStarConditionalBridge.lean) supplies the
Haar-preserving coordinate equivalence and identifies the normalized integral
with the standard `retainedSource` on the four-element `outgoingLinks` block.

[WilsonMiddleBoundary](WilsonMiddleBoundary.lean) proves the geometry for
**every periodic side length `n>2`**. A backward middle parallel link
`(x-e_nu,mu)` shares a plaquette with the outgoing star only through its central
link. This excludes the other three outgoing links from its action increment.
The restriction avoids a genuine periodic overlap at `n=2`.
[WilsonStarBoundaryTransport](WilsonStarBoundaryTransport.lean) then proves
that changing this middle link changes exactly one backward staple, leaves
the neighbor field unchanged, and changes the outer action only by a scalar
independent of the integrated neighbors. That scalar cancels from the exact
normalized Gibbs law at every value of the external field.

[WilsonStarResponse](WilsonStarResponse.lean) transfers the coupled-model
signal to two actual non-target boundary links. For each backward target,
`beta>=1`, and every exterior, there is a response change of at least `delta2`
above. [WilsonStarWitnessCost](WilsonStarWitnessCost.lean) proves both links
survive the four-link elimination, all other links remain fixed, and the
**exact evolved action changes by at most 96**. The cost theorem for one
link also permits arbitrary earlier elimination when that link survives;
this broader cost statement does not identify further nonlinear responses.
[WilsonStarResponseContinuity](WilsonStarResponseContinuity.lean) proves a
`4*beta*chord` response bound for arbitrary values of either controlling link.
This is the neighborhood control needed to preserve the separated signal.

The **normalized two-link patch integral and its averaged contraction are now
proved**. [WilsonStarFiber](WilsonStarFiber.lean) constructs the two-link
conditional fiber, proves its cardinality, places the witness in that fiber,
and identifies its observable with the standard four-link retained source.
Its action is the actual evolved Wilson action, including all generated
interactions.

[SU2TwoPeakVariance](SU2TwoPeakVariance.lean) selects a minimum of that action,
uses the response witness to find an endpoint separated from any scalar
center, and preserves separation on a two-link Haar box. The action increase
on the box is at most 97. With `K=ceil(256*beta/delta2)`, the normalized
conditional centered square is at least

`exp(-97)*delta2^2/(16*(2*K+1)^16)`.

The adaptive choice of the box center requires no claim that an adaptive
transformation preserves Haar measure. The exact normalizing partition is
bounded using the action minimum.
[WilsonStarVariance](WilsonStarVariance.lean) removes the grid ceiling and proves

`v_star(beta)=c_star/beta^196`,

`d=(exp(-100)/4)^4/(384^3*13^8)`,

`c_star=exp(-97)*d^18/(16*1024^16)>0`.

This floor holds for every exterior and every scalar center, hence for the
true conditional variance. [WilsonStarContraction](WilsonStarContraction.lean)
then averages it under the true exterior law and applies total variance:

`Var(R_next) <= Var(R_star)-v_star(beta)`

`Var(R_next) <= (1-v_star(beta)/4)*Var(R_star)`.

Here `R_star` integrates the four outgoing links and `R_next` then integrates
the two controlling middle links. Each variance uses its own actual Wilson
marginal. The fractional factor is proved to lie in `[0,1)`, and the resulting
law is an explicit pushforward of the original Wilson probability. The same
factor also bounds `Var(R_next)` against the original plaquette variance.
All these results hold for `n>2` and `beta>=1`.

The earlier and newer bounds are now **compounded through three actual
integrations**. [FiniteBlockFlattening](FiniteBlockFlattening.lean) constructs
an explicit measure-preserving equivalence between the two inside-coordinate
blocks and their union. It proves equality of normalized responses for any
continuous action and source, including the exact partition denominators.
[WilsonStarNestedBridge](WilsonStarNestedBridge.lean) identifies the earlier
singleton-then-three-spoke `R2` with the four-link source, both pointwise and
in variance under the corresponding Wilson pushforwards.

[WilsonSixLinkResponse](WilsonSixLinkResponse.lean) also identifies the next
response with the standard retained source on the six-link union. For the
original plaquette `Fp` and this source `R6`,

`Var(R6) <= (1-v_star(beta)/4)*(1-v(beta)/4)`

`           *(1-exp(-100)/(4*(1+12*beta)^2))*Var(Fp)`.

The three blocks have respectively one, three, and two links. The union is
proved to contain exactly six links for every target in scope. Thus all three
factors refer to the same genuine Wilson integration chain, rather than to
unrelated comparison models.

There is now a precise **fourth-step obstruction to repeating this particular
witness at the same center**: both non-target backward middle links are already
inside the six-link union. Every forward staple also contains an integrated
outgoing leg. The theorem `no_retained_backward_controller` rules out a
remaining external backward controller of the type used in the two-staple
proof. It does not rule out a different argument, an enlarged observable
class, or moving the center with a new covariance estimate.

Two further checks constrain that change of center.
[SU2MovingProbeObstruction](SU2MovingProbeObstruction.lean) uses the normalized
two-quaternion Gibbs action `A(q,y)=-2*beta*inner(q,a*y+H)` and the moving probe
`F(q,y)=inner(q,y)`. Its mean is exactly `axisMean(2*beta*a)`, independent of
every external field `H`, while its variance at `a=1` is at least
`k/(1+12*beta)^2>0`. For `beta>=1`, changing `a` from zero to one changes the
mean by at least `1/4`. Thus the fixed-probe gradient bound does not extend to
arbitrary neighbor-dependent probes. This comparison model is not asserted
to be a Wilson marginal or a gapless theory.

[WilsonGaugeProbeObstruction](WilsonGaugeProbeObstruction.lean) proves a
related obstruction **under the actual Wilson law and its arbitrary block
marginals**. If `R_S` is a retained plaquette response and `e` is a retained
link with distinct endpoints, then
`Cov(R_S,inner(U_e,D))=0` for every fixed quaternion `D`. A local center gauge
transformation reverses the bare link probe while preserving the physical
source and normalized measure; an exact conditional-expectation pairing
transports the identity through arbitrary elimination. The four-outgoing-link
response has proved positive variance for `n>2`, `beta>=1`. Consequently even
the sum of squared averaged covariances with all bare retained-link probes
cannot bound that variance below by a positive fraction.

This concerns **averaged covariances with fixed bare link directions**. It
does not rule out the earlier staple-dependent witnesses, squared conditional
rotation differences, or gauge-invariant boundary tests. Continuing the proof
requires quantitative control in one of those classes; replacing the missing
estimate by a bare-link covariance frame is now explicitly ruled out.

Arbitrary-depth closure and spatial decay remain open. The existing
[cumulative variance budget](GibbsCoordinateTower.lean) explains why a fixed
positive additive loss cannot continue indefinitely: its sum cannot exceed
the original variance. A repeatable argument must control the removed
fluctuation relative to the shrinking retained variance.

These results do not prove separation decay. Subsequent responses need not
remain supported in a fixed block. A sufficiently strong rate for this evolving
class of observables, together with the physical-time and continuum bridges,
remains to be proved. Conditional link integration is not physical heat-time
evolution. Replay these results with
`python3 scripts/verify_yang_mills_retained_contraction.py`; they are separate
from the earlier 86 route endpoints and 20 external excitation endpoints.

## Upstream minimizing-frame control

[FiniteFrameAlignment.lean](FiniteFrameAlignment.lean) supplies a complete-pair
energy estimate with no patch-cardinality loss. The separate Lean 4.32
[upstream application](../../../external/yang_mills/FrameAlignment.lean) proves
that every actual minimizing frame on `Patch.usesMin` differs from any
center-rooted axial frame by at most `10*frame_cut` at every point. This includes
`Patch.selected` and assumes no minimizer uniqueness or `Patch.Branches`.

The [connector and predictor bounds](../../../external/yang_mills/PredictorAlignment.lean)
give connector error at most `20*frame_cut` when both endpoint patches use the
minimizing branch. If the axial connectors are within `eta` of a common reference,
the actual prediction is within `40*frame_cut+2*eta`. A weighted version controls
the actual bond-tag mean squared error by
`3200*frame_cut^2+8*weighted_axial_error`; it tolerates individual bad connector
points. The coefficients in these radius bounds are independent of patch cardinality.

The [route-cost extension](../../../external/yang_mills/FrameTransportControl.lean)
now covers **both frame branches**, with no fixed cutoff error or `Branches`
hypothesis. The squared frame error is bounded by `100*R`, where `R` is the
configuration's sum of squared axial route-loop errors. This cost is proved
continuous and gauge invariant. Under the actual Wilson law, the outer
probability of a frame error at least `r` anywhere in the patch, for any tag,
is at most `100*E[R]/r^2`. The unconditional bond-tag mean squared prediction
error is at most `1600*(R_source+R_target)+8*weighted_axial_error`.
The unnormalized cost `R` can grow with patch size. Outer measure avoids
assuming measurability of the classical frame selection.

[RoutePlaquetteControl](../../../external/yang_mills/RoutePlaquetteControl.lean)
proves a configuration-independent filling of every cover-closed loop of length
`L` by at most `L^2` positive-axis plaquettes. Consequently a common plaquette
squared-chord moment bound `M>=0` gives loop moment at most `L^4*M` under the
actual Wilson law and `E[R]<=K(P,l)*M`. The explicit geometric bound is
`K(P,l)<=24*N^2*(24*rho)^4`, with `N=card(P.Points)` and `rho=P.radius`.
The simultaneous frame-error outer tail is therefore at most
`100*K(P,l)*M/r^2`.
Loops closed only by torus winding are outside the filling theorem's scope.

[WilsonPlaquetteMoments](../../../external/yang_mills/WilsonPlaquetteMoments.lean)
now proves the input directly for every upstream `Gauge` and its actual
Wilson law:
`E[chord(plaquette)^2] <= 96*r^2-8*log(q_G(r))/beta`, where `r,beta>0` and
`q_G(r)>0` is the Haar mass of `chord<r`. A product Haar tube bounds the
partition function; Jensen's inequality and translation invariance then
give a bound independent of the fine volume. Choosing `r` and then `beta`
proves that these plaquette moments vanish uniformly over all fine tori.
Each fixed cover-closed loop and fixed patch route cost also vanishes.
For a fixed patch and positive error tolerance, the simultaneous frame-error
outer tail tends to zero uniformly in fine volume, basepoint, and kernel
choices. The coupling threshold may depend on patch size and the gauge group.

[WilsonConnectorMoments](../../../external/yang_mills/WilsonConnectorMoments.lean)
controls the actual axial connectors against a common center-to-center
straight transport. Each relative holonomy is a cover-closed loop of length
at most `18*rho`, including at torus seams. If `A` is their summed squared
error, `E[A]<=N*(18*rho)^4*M_G(beta,r)`. The actual prediction's squared error
is at most `1600*(R_source+R_target)+8*A` for every site and bond tag choice.
Its outer tail at error `s>0` is bounded by
`[3200*K(P,l)+8*N*(18*rho)^4]*M_G(beta,r)/s^2`.
At fixed patch geometry it vanishes uniformly in lattice volumes, the chosen
bond, and kernel choices. This covers every frame and predictor branch.
The reference is an open transport with the same endpoints; the theorem
controls the prediction before the kernel adds noise.

[WilsonKernelNoise](../../../external/yang_mills/WilsonKernelNoise.lean)
includes the actual noise and its exact product normalization. Its one-bond
squared-chord moment is at most
`N_G(beta,kappa,r)=r^2-2*log(q_G(r))/(beta*kappa)` for positive coupling, penalty,
and radius. Consequently the actual noisy-output mean squared error against
the center path is at most `2*N_G+2*D(P,l)*M_G`. Both nested integrals are proved
integrable. Mixture normalization and measurability use `Patch.Branches`.
The final theorem obtains a common kernel satisfying this contract for every
patch from the upstream `YM.Axial.viable`, at any prescribed positive penalty.
For those choices the error vanishes at weak coupling for each fixed patch,
uniformly in compatible volumes and the chosen bond. Arbitrary varying-kernel
families retain the branch contract and a positive penalty floor explicitly.

[PushedLaw](../../../external/yang_mills/PushedLaw.lean) now constructs a
normalized actual output law for every input probability, with an exact
expectation identity and no Wilson-form assumption. The
[coarse geometry](../../../external/yang_mills/CoarsePlaquetteGeometry.lean)
and [arbitrary-input moments](../../../external/yang_mills/PushedPlaquetteMoments.lean)
give `M_out <= A*M+64*N`, where `A=512*L^4+64*D(P,l)>1` and `N` is the actual
noise moment. The reference plaquette is a fine cover-closed rectangle,
including seam crossings; the four link errors retain multiplicity.

[PushedIteration](../../../external/yang_mills/PushedIteration.lean) proves
this recurrence for every valid finite chain of actual coarse laws, each
of which is a probability. The initial Wilson moment input and the existence
of one common viable kernel are both discharged by earlier proved estimates.
The propagated budget is nonnegative and at least its initial value. This
describes an amplifying upper bound, not growth of actual moments or decay
of correlations; it supplies no uniform-depth smallness.

[LocalKernelNoise](../../../external/yang_mills/LocalKernelNoise.lean) proves
the exact density on any finite link support, including the actual tag
mixtures. [KernelVarianceContraction](../../../external/yang_mills/KernelVarianceContraction.lean)
then proves `Var_mu(TF) <= (1-exp(-2*beta*kappa*k))*Var_nu(F)` for continuous
observables on `k` links. Here `nu` is the actual pushed probability and
`TF` the actual kernel conditional mean; `beta>=0` and `Branches` are explicit.
The coefficient is below one and independent of ambient volume. For the
gauge-invariant plaquette price, `k=4` suffices, including repeated-edge tori.

The proved covariance decomposition retains `E_mu[T(F*H)-TF*TH]` in addition
to `Cov_mu(TF,TH)` for general observables.
[KernelConditionalSeparation](../../../external/yang_mills/KernelConditionalSeparation.lean)
now proves that the residual is zero when the observables' link supports
have disjoint endpoint-site sets. It factors the exact product noise, then
the conditional bond tags, then the site tags. Shared endpoint tags are
handled explicitly; the fine input field is not assumed independent.

[SeparatedPlaquetteContraction](../../../external/yang_mills/SeparatedPlaquetteContraction.lean)
therefore proves
`Cov_nu(F_p,F_q)^2 <= (1-exp(-8*beta*kappa))^2*Var_nu(F_p)*Var_nu(F_q)`
for endpoint-separated plaquette prices. For positive variances this bounds
absolute correlation by a coefficient below one, uniformly in ambient volume.
That coefficient does not improve with separation and approaches one as
coupling grows. The result supplies neither a uniform weak-coupling
contraction nor exponential spatial decay.

[BoundedKernelTransfer](../../../external/yang_mills/BoundedKernelTransfer.lean)
removes continuity from the expectation, variance, and covariance estimates.
[BoundedLocalCovariance](../../../external/yang_mills/BoundedLocalCovariance.lean)
connects them to the upstream bounded measurable gauge-invariant `Interior`
class. Actual kernel transfer preserves this class on the explicit support
`shadow(S,A)={wrap(z)+embed(x):x in A,z in box(9*patch.radius)}`.

[LocalCovarianceIteration](../../../external/yang_mills/LocalCovarianceIteration.lean)
proves finite-chain covariance transport and the bound
`Cov_output(F,H)^2 <= loss(A)*loss(B)*Var_output(F)*Var_output(H)`, where
`loss(A)` is the product of the actual support-dependent coefficients
`1-exp(-2*beta_j*kappa_j*k_j(A))`. Disjointness is required at every
factorization step; all intermediate measures are the actual pushed laws.

The same module proves a limitation: for fixed `beta,kappa>=0`,
`2*beta*kappa>=log(2)` and support sizes `k_j>=j+2`, every such finite product
is at least `1/2`. This concerns the bound, not a lower bound on actual
correlations, and the support-growth condition is explicit. Iteration of
these coefficients alone cannot establish decay in that regime.

[QuadraticNoiseComparison](../../../external/yang_mills/QuadraticNoiseComparison.lean)
now proves a displacement-sensitive replacement at the noise-law level:
`chiSquare(p_Q||p_R) <= exp(beta*kappa*sum_e d(Q_e,R_e)^2)-1`.
It applies to every upstream compact matrix gauge group and extends to the
actual mixture over site and bond tags. The proof uses a dimension-independent
unitary-matrix second-difference inequality and the original normalized noise.

[NoiseObservableComparison](../../../external/yang_mills/NoiseObservableComparison.lean)
turns this into a squared expectation-difference bound for bounded measurable
observables, weighted by their variance about any center under reference
noise. Prediction geometry controls its exponent, but the center transport
can still retain fine-input correlations.

[PairwiseVarianceTransfer](../../../external/yang_mills/PairwiseVarianceTransfer.lean)
and [LocalPairwiseContraction](../../../external/yang_mills/LocalPairwiseContraction.lean)
now prove `Var_mu(TF) <= D_mu(K)*Var_(pushed mu)(F)`, where `D_mu(K)` is the
average chi-square cost between two independently drawn input kernels.
The coefficient is bounded by the actual two-input, two-tag average of
`exp(beta*kappa*sum_e d(prediction(U,t)_e,prediction(W,s)_e)^2)-1`.
This uses true output variance directly. The positive density floor
justifies integrability and does not multiply the coefficient.

[GaugeAlignedContraction](../../../external/yang_mills/GaugeAlignedContraction.lean)
permits replacing the second input by any measurably chosen gauge-equivalent
representative depending on both inputs, for gauge-invariant observables.
The actual kernel preserves both required moments; the input law itself
need not be gauge invariant or preserved by the adaptive choice.

[ConditionalPairwiseVariance](../../../external/yang_mills/ConditionalPairwiseVariance.lean)
and [NormalizedGaugeContraction](../../../external/yang_mills/NormalizedGaugeContraction.lean)
then center at the conditional mean and prove the stronger factor `D/(1+D)`.
The same factor with the exponential majorant `C` is valid and lies in
`[0,1)`. Thus a uniform **finite** bound on `C` suffices; a bound below one
is unnecessary.

[TransportGaugeAlignment](../../../external/yang_mills/TransportGaugeAlignment.lean)
constructs `g(U,W,x)=a(U,x)^-1*a(W,x)` from a continuous frame and bounds the
aligned two-input cost by `M^2-1`, where
`M=E_mu exp(beta*kappa*Gamma_a)` and `Gamma_a` is four times the sum of
prediction costs and squared residual-loop chords. The resulting contraction
factor is **`1-M^-2`**.

[PathFrameCurvature](../../../external/yang_mills/PathFrameCurvature.lean)
constructs the frame from fixed coordinate transports. It proves that
`Gamma` is gauge invariant and reduces its first moment to actual plaquette
moments. Cover-closedness requires compatible endpoint lifts; this is
established for source radius `r` when `finePeriod>2*(r+L)`. The resulting
geometric bounds are independent of ambient period, with explicit support
and radius dependence. The actual Wilson moment bound discharges the
plaquette premise; the arbitrary-law version also applies to evolved laws.

[WilsonExponentialObstruction](../../../external/yang_mills/WilsonExponentialObstruction.lean)
proves that a continuous cost with `kappa*C(U)>energy(U)` at even one
configuration has an exponentially growing Wilson moment. The exact
[SU(2) obstruction](../../../external/yang_mills/SU2MajorantObstruction.lean)
constructs such witnesses for the uncapped `Gamma` on a family of individual
steps satisfying `100*(radius+1)<=finePeriod`, with any fixed positive
penalty and actual viable branches. Thus a general uniform bound for this
particular majorant is false. No entire fixed `Calendar` realization,
running-coupling diagonal obstruction, actual chi-square divergence, or
failure of mass gap is asserted.

[CappedTransportAlignment](../../../external/yang_mills/CappedTransportAlignment.lean)
uses the squared chord diameter to cap each flat-reference error.
[MaxRoutePrediction](../../../external/yang_mills/MaxRoutePrediction.lean)
then replaces the unnormalized route and axial sums by their maxima,
removing repeated-route multiplicity before capping. These maxima are
continuous, at most `4`, and at most the previous sums. The resulting cost
`Cmax=1600*(Rmax_source+Rmax_target)+8*Amax` still controls every actual
prediction tag and both branches.

[MaxCappedAlignment](../../../external/yang_mills/MaxCappedAlignment.lean)
proves the complete variance comparison with
`GammaMaxCap=2*sum_A min(2*Cmax+2*residualChord^2,4)` and
`MMaxCap=E_mu exp(beta*kappa*GammaMaxCap)`. This gives the actual-kernel
factor `1-MMaxCap^-2`, with `GammaMaxCap<=GammaCap<=Gamma` and
`GammaMaxCap<=8*card(A)`. The general uniform-moment target for this maximum-based cost is now
[refuted by an exact periodic-line witness](../../../external/yang_mills/MaxMomentObstruction.lean).
A small SU(2) rotation `g` obeys `g^R=-I`. Placing it on one periodic axis line
gives action at most `48*f*(pi/R)^2`, while the maximum-based capped cost is
at least `8`. In the admissible family `100*(R+1)<=f<=200*R`, this forces
exponential moment growth at any fixed positive kernel penalty, on supports
containing the origin edge, for every continuous frame. Viable branches
are supplied. This concerns the cost surrogate, not the actual kernel,
a specified full `Calendar` diagonal, or a failure of mass gap.

[CoupledTagComparison](../../../external/yang_mills/CoupledTagComparison.lean)
allows any coupling of the original tag likelihoods in the chi-square
comparison. [CoupledTagVariance](../../../external/yang_mills/CoupledTagVariance.lean)
carries measurable couplings and adaptive fine-input gauge alignment through
the full actual-kernel variance factor `C/(1+C)`.
[CommonTagCoupling](../../../external/yang_mills/CommonTagCoupling.lean)
constructs a measurable choice: match `min(likelihood(U,t),likelihood(W,t))`
on identical tags, then pair the residual masses independently. Its
marginals are exact, including zero residual mass; its unaligned self cost
is zero. A uniform average cost under evolving laws and growing supports
remains unproved. This coupling is not asserted to be cost-optimal or
pointwise better than independent tags. No scale-dependent retuning of
the fixed kernel is assumed.

[EligibleFrameEnergy](../../../external/yang_mills/EligibleFrameEnergy.lean)
now bounds the actual fallback frame's squared internal-link cost using
eligibility, including its average under the original frame weights.
[TagGaugeKernel](../../../external/yang_mills/TagGaugeKernel.lean) proves that
each sampled prediction may receive its own measurable coarse-site gauge
without changing bounded gauge-invariant first or centered second moments.
[TagGaugeVariance](../../../external/yang_mills/TagGaugeVariance.lean) preserves
the original kernel and output variance in the normalized coupled bound.

For a single plaquette,
[PlaquetteTagGauge](../../../external/yang_mills/PlaquetteTagGauge.lean)
constructs a continuous gauge setting three links to one. The comparison
energy becomes exactly the squared distance between the two predicted loop
holonomies, using the original coupled tag weights. This removes three
frame-dependent link contributions. A uniform exponential moment of the
remaining predicted-loop cost is unproved, as is its extension to enough
observables and growing supports. The fallback eligibility bound alone is
not such a moment estimate.

[ConnectorLoopGeometry](../../../external/yang_mills/ConnectorLoopGeometry.lean)
proves that shared endpoint frames cancel around a connector loop, leaving
an actual translated fine-field block rectangle.
[PredictionLoopBound](../../../external/yang_mills/PredictionLoopBound.lean)
then bounds predicted plaquette curvature on every branch by
`C=2*R+(16+4/predictor_cut)*B`, where `R` is the normalized weighted squared
rectangle chord and `B` sums normalized pair dispersion of the four actual
connectors. Fallback is charged to dispersion using its defining cutoff.
[WeightedLoopMoment](../../../external/yang_mills/WeightedLoopMoment.lean)
reduces the actual plaquette variance contraction to
`M=E_mu sum_r frameWeight(U,r)*exp(2*beta*penalty*C(U,r,q))`:
the coefficient is `q(M^2-1)`, with `q(D)=D/(1+D)`. Bond tags sum out exactly.
The moment is finite at fixed parameters; a uniform bound under evolving
laws, support growth, and the continuum limit is still missing.

[SmoothedRectangleAction](../../../external/yang_mills/SmoothedRectangleAction.lean)
proves `weight(y)<=L^-4` and `R(U,q)<=512*energy(U)` when the patch fits
injectively into the fine torus. It also proves the necessary condition
`M>=exp(4*beta*penalty*E_mu R)`. A
[Gaussian comparison diagnostic](../../../data/yang_mills_gaussian_rectangle_diagnostic.json)
finds a growing perimeter contribution in this raw rectangle majorant:
averaging squared loop errors loses cancellations retained by averaging
the real circulation first. This is not a counterexample for Wilson or
the actual evolved laws. Controlling curvature directly after the
nonlinear predictor, with its nonabelian remainder, is the next target.

That deterministic cancellation is now retained exactly for SU(2).
[AveragedPredictionLoop](../../../external/yang_mills/AveragedPredictionLoop.lean)
proves `chord(predicted_loop)^2<=2*A+(50+4/predictor_cut^2)*B2` on every
predictor branch, where `A` is the squared norm of the averaged quaternion
connector loop minus identity and `B2` sums the four squared connector
dispersions. The all-minimizing branch uses coefficient `50`.
Exactly `A=R-D(loopSamples)`: the loop is averaged before taking its norm.
The proof uses the actual SU(2) minimizing predictor and an ordered
noncommutative covariance expansion.
[AveragedLoopMoment](../../../external/yang_mills/AveragedLoopMoment.lean)
then gives the original-kernel variance coefficient `q(Mavg^2-1)` for the
corresponding weighted single-input exponential moment. This moment remains
unbounded by the present estimates across the required scales; no claim
of its actual divergence under Wilson or evolved laws is made. Radial bias,
the squared-dispersion moment, support growth, and the continuum bridge
still require control.

The new [directional refinement](../../../external/yang_mills/DirectionalPredictionLoop.lean)
removes radial bias from the shared-loop term: use the squared chord of
the normalized quaternion loop mean, with cost `4` at a zero mean. This
cost vanishes for every positive real multiple of the identity. Every
actual predictor branch is bounded by
`Cdir=2*H+(200+4/predictor_cut^2)*B2`. Taking `Cref=min(Cavg,Cdir)` preserves
the earlier bound pointwise. The [refined moment reduction](../../../external/yang_mills/RefinedLoopMoment.lean)
proves the original-kernel variance estimate with `Mref<=Mavg`.
The separate Gaussian diagnostic supplies a directional moment bound for
fixed commuting frames; it does not control the actual frame-dependent
loop or squared connector dispersion. Uniform evolving-law moments and
the mass gap remain unproved.
The model's remaining dispersion constraint can be paid numerically by
raising the upstream stage-entry coupling threshold before fixing a
calendar. This scheduling observation supplies no actual-law moment bound;
the detailed distinction is recorded in the external integration notes.

The [actual connector-gradient identity](../../../external/yang_mills/ConnectorGradient.lean)
now reduces neighboring sample variation to endpoint framed fine links and
an `L`-by-`1` curvature strip, for every gauge group and frame tag. The
[weighted estimate](../../../external/yang_mills/WeightedConnectorGradient.lean)
bounds the strip contribution by `2*E/L^2` and connector gradient by three
times the sum of the endpoint frame gradients plus `6*E/L^2`. Weighted frame gradients are
controlled by fourth powers of framed links. The actual fallback
eligibility rule yields an explicit bound on those fourth powers, still
depending on patch size. Analytic sampling arguments give a Poincare
constant `J*L^2/8` and peak weight at most `81/(J^2*L^4)`; these arguments
are not yet formalized in Lean.

The [axis-frame diagnostic](../../../data/yang_mills_axis_frame_diagnostic.json)
exposes a failure in the proposed unweighted completion: every axis-last
fallback tag has framed-link fourth sum at least `72*R`, and these tags
carry at least one quarter of the original fallback probability. Thus the
tag mean is at least `18*R`, while the total action tends to zero.
For the same field, classifying every root and order at `R>=97` instead
gives weighted connector dispersions tending to zero **uniformly over all
eligible tags** (`axial_factor=16`, `frame_cut<=2`). The axis-family counting
and geometry are analytic and numerically checked, not Lean verified.

The general [exceptional-sample theorem](../../../external/yang_mills/ExceptionalConnectorSamples.lean)
is Lean checked: a connector within `epsilon` of a reference off a set of
roll mass `q` has dispersion at most `epsilon^2+4*q`; its best predictor
lies within `2*(epsilon+2*q)` of that reference. With a flat plaquette
reference, the all-branch loop estimate is quadratic in exceptional mass
when `epsilon=0`. This retains the small sampling weight of the thin axis.
The [automatic construction](../../../external/yang_mills/AutomaticExceptionalControl.lean)
now builds a flat reference from each actual connector sample, defines its
exceptional set by a distance threshold, and takes a finite minimum.
Measurability and the all-branch bound are Lean checked. Its minimum with
the previous refined cost is pointwise no larger. The
[moment reduction](../../../external/yang_mills/AutomaticLoopMoment.lean)
proves `1<=Mauto<=Mref` and the corresponding actual plaquette variance
bound under the unchanged tag law. A finite probe finds strict improvement
at a positive tolerance; it supplies no input-law estimate.
A uniform moment bound under Wilson and evolved laws remains unproved,
as does the mass gap. The external notes give the hypotheses and formulas.

The [first-moment implication](../../../external/yang_mills/ConnectorFirstMoment.lean)
now bounds every predicted plaquette by
`(16+4/predictor_cut^2)*sum_face m_e^2`, where `m_e` is the original
weighted mean distance of an actual connector from a flat reference.
An analytic extension to arbitrary noncommuting axis profiles gives a
bound proportional to **local** curvature energy with a coefficient
`O(J^-2)` at fixed block length and kernel choices. Eligibility controls
fallback frames, including a class absent in the earlier constant-rotation
example. A further analytic score-minimization argument controls the
minimizing frames using the small fraction of paths that hit the physical
axis. Together they cover every frame and predictor branch on this family.
Finite diagnostics check actual paths, connector averages and the
minimizing-frame equations; they do not certify the selected minimizer.
That geometric extension is not Lean checked and does not estimate the
Wilson or evolved input law.

The [minimizing-row theorem](../../../external/yang_mills/MinimizingFrameRows.lean)
now handles arbitrary SU2 transport data and the actual selected frame.
It derives a weighted alignment estimate from the exact incoming/outgoing
row equation, retaining averaging before the quaternion norm. The
reference-score condition is discharged on the minimizing branch for a
compatible cutoff, and existence of a viable such kernel is proved.
The external notes also give an analytic small-cutoff bootstrap to an
explicit reference-path forcing term. A further exact path-current
calculation shows that the forcing's isolated uniform and roll-weighted
exponential moments grow with scale in a commuting Gaussian comparison
model, even at arbitrarily weak coupling. This rules out that model
shortcut and directs the next estimate toward cancellations between
neighboring frames and connectors. It does not refute a Wilson/evolved-law
moment or the actual predicted-loop cost. The bootstrap and Gaussian
obstruction are analytic, not Lean checked; no mass gap is claimed.

The [coupled-frame module](../../../external/yang_mills/CoupledFrameTransport.lean)
now cancels both endpoint frames from the discrepancy between the source
and target transport problems. The discrepancy is exactly a closed
translation-ribbon holonomy. It checks the actual connector's minimizing
property, the centered price perturbation, and the coupled row estimate.
A written analytic argument gives `D_w<=32(E+Ew)` for the actual connector
when both endpoint frames minimize and `frame_cut<=1/168`, with `E,Ew`
the uniform and original-weighted squared ribbon averages. Its constant
is independent of patch size. The full coercivity/averaging proof is not
yet an unconditional Lean theorem.

An additional analytic filling and path-counting estimate gives
`D_w<=256 R L^2 [(2R+1)^-3+(p*)^3] Qbox`, where `Qbox` is the local
sum of squared plaquette chords and `p*` is the original one-coordinate
roll peak. With `R=(J+3)L`, its coefficient is `O(J^-1/2)` using the earlier
roll-peak bound. This covers arbitrary noncommuting fields on the stated
minimizing branches and a patch box embedded without overlap. It retains
the growing local energy. Finite diagnostics check 40 transport arrays,
157,464 paths, and 48 noncommuting ribbon fillings. The counting theorem
is analytic, not Lean checked. Uniform actual-law exponential moments
and generic fallback control remain open; no correlation decay or mass
gap follows yet.

The [capped-moment reduction](../../../external/yang_mills/CappedDispersionMoment.lean)
now uses both `D<=1` and `D<=b Q` to prove
`E exp(t beta D^2)<=1+2 t b^2 M/(beta eta^2)` from the explicit hypothesis
`E exp((t b+eta) beta Q)<=M`. It includes measurable minimizing events,
the actual connector, and the complete original likelihood mixture.
The exact Wilson energy tilt retains its partition-function ratio; no
uniform ratio bound or Wilson-form closure of evolved laws is inferred.

The [diagnostic and source review](../../../data/yang_mills_capped_moment_diagnostic.json)
separate coordinate tails from joint energy control. A coherent Gaussian
countermodel shows why the former cannot supply an energy exponent
independent of dimension. In the commuting Gaussian curvature model,
the covariance is instead a projection. This gives an analytic local
energy-moment bound independent of ambient volume and hence a guarded
actual-connector dispersion bound in that comparison model. The bound's
local-geometry prefactor remains explicit. Four Fourier grids and 25
scalar integrals check these model arguments. The essential remaining
step is joint curvature control for the actual nonlinear evolving law,
alongside the averaged loop term and generic frame fallback. The Gaussian
comparison is not a Yang–Mills mass-gap proof.

A separate [analytic chessboard argument](../../../external/yang_mills/README.md#local-wilson-energy-from-chessboard-reflection-and-a-boundary-budget)
now treats local energy under the original SU2 Wilson law. For a local
box of width `ell` inside a compatible periodic torus of side `N`,
it gives `E exp(s beta Q)<=K(ell,s) beta^(6ell^4/N)`, for
`beta>=1` and `0<=s<1/2`. The periodic-boundary factor is retained.
When `N>=12ell^4`, the capped-moment reduction turns this into a
guarded dispersion error of order `beta^(-1/2)`. This combines the
pinned Wilson reflection-positivity theorem with an explicit tree-gauge
partition estimate; the local specialization and partition argument
are not yet Lean verified. The [diagnostic](../../../data/yang_mills_chessboard_energy_diagnostic.json)
checks finite combinatorics and scalar integrals, not an integration of
the full Wilson law. At fixed geometry, an older global route bound
also removes the guard for a sufficiently small geometry-dependent
exponential coefficient, including every fallback tag. Its allowable
coefficient shrinks rapidly with patch size. The result does not cover
evolved laws, fallback at a general prescribed coefficient, the
loop-direction term, or a selected construction history.

The new [blocking energy transfer](../../../external/yang_mills/BlockingEnergyMoment.lean)
controls local-energy exponentials under the actual pushed law by the
original likelihood average of predicted-energy exponentials, multiplied
by explicit one-link noise partition ratios. It works for any input
probability and retains all shared-edge multiplicities. This isolates
the missing input without assuming Wilson-form closure of evolved laws.

The [noise and iteration analysis](../../../external/yang_mills/README.md#exponential-energy-through-the-actual-blocking-kernel)
shows that a flat predicted plaquette has a sharp noise-moment threshold
`sigma=beta_fine*kappa/8`; its moment is unbounded as coupling grows at
or above that coefficient. Thus lowering kappa also lowers the moment
radius available at the next step. The optimized sufficient propagation
budget is `1/s_out>(beta_coarse/beta_fine)*(a/s_in+8k/kappa)`, where
`a` bounds predicted energy amplification and `k` is the edge load.
An eventually fixed amplification greater than one exhausts this
coefficient along a gentle calendar. This is an obstruction to the
crude majorant, not a refutation of the actual history. A law-dependent
bound on the likelihood-averaged predictor exponential remains the
next target; prefactors, growing supports and physical-time decay
still require separate estimates.

The [dedicated replay](../../../data/yang_mills_frame_alignment_verification.json)
freshly rebuilt 46 upstream modules and 73 proof modules and checked
**991 endpoints**, including 14 additional endpoints for exact noise tilts,
shared-edge energy accounting and the actual pushed-law exponential transfer,
using only the standard three axioms. It is separate from the 403 retained-response endpoints.
The proved weak-coupling limits concern fixed geometry under the original
Wilson input law; the finite-chain estimates apply to the evolved laws.
The remaining analytic target is an improved contraction estimate that
survives support growth, followed by separation scheduling and the
physical-time and continuum bridges. No mass gap follows from finite-chain
iteration alone. See the
[external notes](../../../external/yang_mills/README.md) for the proof and replay.

## Current route: flux bootstrap and thermal excess

The active [twisted-lattice program](Twisted/README.md) studies a small twisted
SU(2) torus and the estimates needed to reach large volume and a continuum
limit. The [band statement and numerical record](GAP_BAND_STATEMENT.md)
track the current target and registered tests.

[TwistedFluxInduction](Twisted/TwistedFluxInduction.lean) proves conditional
iteration estimates. Sufficient spectral inputs for that version are (S), the
sector-thermal inequality for the transverse step, and K-bar, a uniform
in-plane thermal bound beyond an onset scale. Both need control along the
renormalization trajectory.

[TwistedFluxBasis](Twisted/TwistedFluxBasis.lean) gives the algebraic
transverse relation through `K0/Ke`. [TwistedSubArea](Twisted/TwistedSubArea.lean)
relaxes the bounded-constant iteration: a log cost `m_j <= A + B q^j`,
`0 <= q < 4`, suffices with initial margin `u_0 > A/3 + B/(4-q)`.
The corresponding lattice estimates, initial margin, and renormalization
control remain open. This is a specific growth condition, not a theorem for
every `o(L^2)` cost.
[TwistedWeightedBudget](Twisted/TwistedWeightedBudget.lean) sharpens this to a
summable normalized-cost budget, with an explicit `4^j/j²` envelope and a
counterexample showing why pointwise subarea growth alone is insufficient.
[TwistedSlabCriterion](Twisted/TwistedSlabCriterion.lean) specializes this
recurrence to `q=2`. Its physical interpretation keeps two transverse
directions fixed and does not provide the four-dimensional continuum limit.

[TwistedThermalExcess](Twisted/TwistedThermalExcess.lean), updated November 9,
proves a finite thermal-excess sandwich, a finite logarithmic telescoping
identity, and conditional flux-sector bounds. The eight-sector application
bounds `Kper` by the zero-flux ratio within factors `1/8` and `64`, provided
the required sector positivity and normalized-sum bounds hold. This reduces
the analytic target; it does not establish the uniform thermal bound or the
physical trace correspondence.

[SectorTraceMatrix](Twisted/SectorTraceMatrix.lean) proves sector doubling for
positive semidefinite matrices commuting with a symmetric involution.
[KernelDoubling](Twisted/KernelDoubling.lean) proves the even-time version for
bounded symmetric measurable kernels on a probability space. Its sector
composition identity uses a measure-preserving involution. [WilsonTransferKernel](Twisted/WilsonTransferKernel.lean) formalizes the
identification with the lattice partition functions (Fubini over time slices,
kernel symmetry, twist invariance) for a general lattice gauge model;
uniform thermal bounds and the continuum limit remain open.

[Z2Torus](Twisted/Z2Torus.lean) proves the finite four-dimensional Z₂
rectangular Wilson-loop bound under its explicit strong-coupling condition
`2^24 t < 1` and rectangle-size hypotheses. Its combinatorial inputs are proved
for that torus; this separate model does not close the SU(2) continuum problem.

The November 8 transverse scan supports registered test (16) on the sampled
boxes and fails test (17) as written. Its fixed cross-section and two couplings
do not establish a large-volume or continuum theorem. The November 9
[thermal-excess results](../../../data/yang_mills_thermal_excess_2026_11_09.json)
miss test (18)'s central-value threshold, though by less than half a reported
standard error, and fail test (19)'s monotonicity requirement. The
[thermal-excess script](../../../scripts/yang_mills_thermal_excess.py)
subsequently registered test (20), which the
[second batch](../../../data/yang_mills_thermal_excess_2026_11_09b.json)
misses as written: beta 2.6, L=12 gives `2.78 ± 1.02` versus `< 1.0`.
The [higher-statistics follow-up](../../../data/yang_mills_thermal_excess_2026_11_09c.json)
misses test (21)'s beta 2.6 threshold on its central value: `1.40 ± 0.58`
versus `< 1.0`, about `0.7 sigma`; the beta 2.5 threshold holds.
The [sector-slab probe](../../../scripts/yang_mills_sector_slab.py) records
failure of test (22)'s subarea criterion at beta 2.4; beta 2.3 remains
undetermined by the noise.

## Earlier constructions and limits

The Wilson/OS modules in this directory retain finite-regulator transfer,
positivity, spectral, and reconstruction results. They include a bare scalar
Wilson limit, OS Hilbert/time-generator constructions, and conditional
renormalized candidates. The analytic hypotheses needed for a nonzero
physical branch and the field identifications remain open; a particular
explicit branch is proved to collapse.

The all-input distant-covariance premise is challenged by the
[pi-flux input experiment](../../../data/yang_mills_pi_flux_input_2026_10_30.json).
It is numerical evidence against that uniform premise, not a proof against
all weighted/integrated alternatives. These negative findings remain relevant
to choosing a viable route. The [current attempt assessment](Twisted/BEST_ATTEMPT.md)
and [coercivity analysis](Twisted/COERCIVITY_SCALE_INVARIANT.md) record further
obstructions and conditional alternatives.

## Full-target obligations

| ID | Obligation still open |
|---|---|
| YM01 | Required compact simple gauge groups |
| YM02 | Nontrivial continuum theory in four dimensions |
| YM03 | Renormalized physical Yang–Mills observables |
| YM04 | Physical fields, Hilbert space, common domains, and adjoints |
| YM05 | Full strongly continuous Poincaré covariance |
| YM06 | Physical translation generators and forward-cone spectrum |
| YM07 | Vacuum uniqueness and full-space cyclicity |
| YM08 | Spacelike locality of physical observables |
| YM09 | Complete adequate quantum-field axioms |
| YM10 | Required ultraviolet behavior and physical operator structure |
| YM11 | Positive spectral gap of the physical Hamiltonian |
| YM12 | Finite nonzero excitation scale |

Each row must refer to the same compatible candidate. A finite-volume gap,
a scalar limit, and a conditional field construction cannot be assembled
into a physical certificate without identification theorems. The ledger's
RG01–RG04 packages describe this repository's chosen strategy.

## Verification

From the repository root:

```sh
python3 scripts/check_yang_mills_requirements.py
python3 scripts/audit_repository.py --build --output /tmp/unifiedtheory-audit.json
lake env lean scripts/CheckYangMillsTwisted.lean
```

The ledger checker verifies references and open-target consistency. The
repository audit requests all library modules, including the modules omitted
by the top-level root imports. The Twisted checker inspects the axiom
dependencies of its explicitly listed declarations. Historical reports under
`data/yang_mills_*_audit.json` retain their original snapshot semantics.
See the [repository status](../../../STATUS.md) for current audit outcomes.
