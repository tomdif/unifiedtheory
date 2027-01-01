# Reflection, color rank and compact Gaussian interpolation for Wilson theory

29 December 2026 · Proposed argument for review · [Index](WILSON_MASS_GAP_PROGRESS.md) · [Flow definitions](WILSON_COMPACT_GAUSSIAN_FLOW.md)

## 1. Proposed results

Use a periodic Gibbs state of the ordinary four-dimensional isotropic $SU(2)$ Wilson law on $\mathbb Z^4$. Set $B=\sqrt b$, $g=1/B$, $X_f=b(1-\operatorname{Re}U_f)$ with half trace, and fix
$$
               0<\sigma<1/4,\qquad S=b^{1-\sigma}.
$$
Assume the [periodic mirror argument](WILSON_PERIODIC_MIRRORS.md). The following deductions concern this infinite-lattice setting. In particular no diagonal reflection hypothesis is silently imposed on ordinary finite periodic rectangles.

* On open cubes through side $C S$ we obtain [a single rooted Coulomb section](WILSON_EXTENDING_THE_CHARTS.md) with the scaled logarithm and its two-form primitive bounded by $B^\varepsilon$ for every fixed $\varepsilon>0$, off events of smaller than any inverse-power probability. At interior faces the smoothed curl of the scaled logs has size $O_p(r^{-2})$ for the indicated filters through this distance.
* [Prediction of a local price](WILSON_LONGER_ENERGY_PREDICTION.md) from the exterior beyond a fixed large multiple of $S$ gives
$$
     \mathbb E[X_f\mid\mathcal E]
             =\tfrac34+c_2/b+c_4/b^2+c_6/b^3+O_p(b^{-4+4\sigma}).
$$
  For the centered prediction there is a replacement by a smoothed curl half-square with error smaller by a power than $S^{-4}$.
* [Separated energy products and spectral consequences](WILSON_LONGER_WILSON_SPECTRUM.md) include the free quadratic scalar mass density $3m^5/(512\pi^5)$ against $dm\,d^3p/E$ at $1\ll D=o(S)$. The implied upper bound on the positive scalar threshold in lattice units is $o(b^{-1+\varepsilon})$ for each fixed $\varepsilon>0$.

The underlying question about a positive lower edge for an interacting continuum theory remains open. This scale window is short compared with the expected physical length in lattice steps. The expansion order and the number of gauge enlargements used here can grow as $\sigma$ decreases. The argument is at each fixed $\sigma$.

## 2. Why reflection matters

There are six two-form orientations and only three color coordinates. A nearly constant smoothed curl across two reflected boxes has a nearly constant Gram matrix after aligning the common color frame. Every off-diagonal entry and each difference of diagonal entries with one shared axis is odd in a suitable mirror. Positivity forces the size of these entries or differences to be controlled by their spatial changes. A nonzero multiple of the six-dimensional identity cannot have rank at most three. This yields [an estimate in all fixed moments](WILSON_COLOR_GRAM_REFLECTION.md) for the size of the six-vector itself.

The flow proof estimates **changes** of the curls first. At maximum scale $H$ the preliminary chart may have a primitive bound $A$ too large to give even a bounded normalized field at radius $r$. For changes over distance $O(r)$ the remaining cost is $A(r/H)^3$, because a spatial difference gains a further derivative. The reflection argument converts this stronger estimate to a bound on the field. A [reconstruction of the primitive](WILSON_RECOVERING_PRIMITIVES.md) then allows the next enlargement. Each step uses only earlier sizes and a rougher preliminary bound from [joining frames](WILSON_COARSE_FRAMES.md).

## 3. Flow estimates and dependencies

1. Use [the compact filter and Gaussian bridge](WILSON_SMOOTH_LINK_SHELLS.md), [the transverse log derivative](WILSON_TRANSVERSE_WILSON_SCORE.md), [the identity with later tests](WILSON_FUTURE_TEST_IDENTITY.md) and [the flat-field cancellation](WILSON_FLAT_SHIFT_CANCELLATION.md). Their algebra and their local chart hypotheses enter here. The previous large-scale moment conclusion is not needed as an induction input.
2. In a long determinant cycle, [retain three freely chosen inputs](WILSON_THREE_FREE_SLOTS.md) while applying the primitive bound to the others. The [fixed-order polynomial estimates](WILSON_HIGHER_FLOW_ORDERS.md) then lose at most the scale to power $\lfloor n/2\rfloor$ at order $n$ relative to the dimensional bounds. This is affordable below $B^2$ by a fixed power.
3. [A weak iteration](WILSON_WEAK_FLOW_ITERATION.md) transfers errors with an explicit norm on the test. [The moment argument](WILSON_SMOOTHED_OSCILLATION.md) uses the conjugate norm on the remaining powers to avoid a loss that grows with the desired moment order.
4. The [chart induction](WILSON_EXTENDING_THE_CHARTS.md) starts with one-face moments and bounded cubes. The probability of each chart is estimated using a larger one. The local test itself is defined by the smaller rooted chart, a requirement for both reflection positivity and independent conditional integrations.

## 4. Checks and limits of verification

|Finite check|Selected Lean proof|
|---|---|
|[Rank and oriented reflections](scripts/wilson_color_gram_checks.py)|[Three-color trace inequality](UnifiedTheory/Audit/WilsonColorGramBounds.lean)|
|[Reduction of ordered matrix products](scripts/wilson_free_slot_checks.py)|[Removal of curl factors](UnifiedTheory/Audit/WilsonFreeSlotBounds.lean)|
|[Orders and power margins](scripts/wilson_flow_order_checks.py)|[General integer degree bounds](UnifiedTheory/Audit/WilsonFlowOrderBounds.lean)|
|[Finite lattice oscillation rows](scripts/wilson_oscillation_checks.py)|[Moment absorption](UnifiedTheory/Audit/WilsonOscillationBounds.lean)|
|[Reconstruction and path gradients](scripts/wilson_primitive_recovery_checks.py)|[Scale and correction algebra](UnifiedTheory/Audit/WilsonPrimitiveRecoveryBounds.lean)|
|[Coefficient extraction](scripts/wilson_longer_energy_checks.py)|[Extrapolation signs](UnifiedTheory/Audit/WilsonLongerEnergyBounds.lean)|

The combined replay is `python3 -B scripts/check_wilson_invariant_return.py`. The checks do not certify the analytic estimates. In particular the use of periodic mirrors, chart domains, multilinear expansions and the uniformity of the norm estimates require independent review.

