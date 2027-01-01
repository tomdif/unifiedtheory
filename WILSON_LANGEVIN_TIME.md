# The 1.030047 threshold and the renormalization of Langevin time

25 December 2026 · Review of [Route B Wave 28, Block 1A](mass_gap_swarm_20261221/route_b_affinity/WAVE28_OMEGA1_KERNEL_OPT_AND_0600_POLCHINSKI_LSI.md) and [Route E Wave 85, Thm E85-2](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE85_PILLAR4_130_107_FUSION_AND_OMEGA1_SCALING.md) · [Script](scripts/wilson_langevin_time.py)

**Status.** One-loop perturbation theory plus the usual assumption that it describes the slow modes as b → ∞. This is not a theorem. It proves no mass gap.

## Result

Track Ω-1 wants a lifting inequality at every factor-two step,

    λ_{j+1} ≤ (4 − c₁/b_j + O(b_j⁻²)) λ_j ,   b_{j+1} = b_j − β₀′ ,   β₀′ = 11 log 2/(3π²),

where λ_j is the Poincaré (Langevin) gap of the scale-j measure in the unit link metric. It asks for c₁ ≥ c₁* = 4β₀′ = 1.030047.

1. **No kernel can keep c₁ ≥ c₁\* at every step.** After iteration the coefficient is universal:

       c₁^∞ = 6 log 2/π² = 0.421383 = (9/22) c₁* .

2. **The Wave 28 number does not test this.** Its 1.039927 is one step from the bare Wilson action. That number depends on the kernel (0.60 to 1.00 across the kernels its own L_c = 3 table marks safe), and so does the finite shift in the coarse coupling. Such constants telescope under iteration. Only c₁^∞ accumulates.

3. **The threshold is not needed for a lattice gap.** See "What would suffice" below.

4. **The route cannot give a continuum gap in this metric.** In perturbation theory λ/b behaves like (aΛ)² b^(−13/22). The bound of [WILSON_SCALAR_FLOW.md](WILSON_SCALAR_FLOW.md) (1) is asymptotic to √(2λ/(3b)), so even the exact λ gives only aΛ · b^(−13/44). In physical units that tends to zero.

## Derivation

Use time units in which ∂_t A = DF + g η, so rates are proportional to λ/b, with b = 4/g². Add the Zwanziger drift force (1/α) D(D·a). Let B be a slow abelian background and integrate the charged fluctuation once. With ℓ = g² log(scale ratio)/(8π²),

    (1 + z ℓ) ∂_t B = (1 + s ℓ) DF + noise of variance 2g²(1 + ν ℓ),
    z = α ,   ν = 2α + 3 ,   s = α − 13/3 .

* **Control.** The equilibrium coupling is s + z − ν = −22/3 for every α. This is the SU(2) beta function.
* **Rate.** s − z = −13/3 for every α.
* **Literature.** Baulieu and Zwanziger, [hep-th/9909006](https://arxiv.org/abs/hep-th/9909006), eq. (6.43), quote b_t = −(13N/3)/(16π²) for the Monte Carlo time, independent of the gauge parameter. At N = 2 this is the same number. Their (6.53) has the exponent −13/22.

For one factor of two, ℓ = log 2/(2π² b). Rates in these units obey λ̃_j = ¼(1 − (13/3)ℓ) λ̃_{j+1}, where λ̃ = λ/b. Since b_{j+1}/b_j = 1 − (22/3)ℓ,

    λ_{j+1}/λ_j = 4(1 − (22/3)ℓ + (13/3)ℓ) = 4(1 − 3ℓ) = 4 − (6 log 2/π²)/b .

If the lifting inequality held at every step with some c₁ and a fixed terminal gap, iteration would give λ̃₀ ≥ C (aΛ)² b₀^(−(1−c₁/c₁*)). Compatibility with b₀^(−13/22) forces c₁ ≤ (9/22) c₁*.

## What would suffice for a gap at fixed b

The variance split and Wave 28's joint Schur lemma (1.5) give

    1/λ_j ≤ 1/λ_j^fiber + C_j/λ_{j+1} ,   C_j = 1 + sup_V ‖C_lift(V)‖ .

For fixed b only finitely many steps occur, so **any** finite C_j and any positive λ_j^fiber, uniform in volume, give a gap in all volumes. Neither 4 nor c₁* matters. What is missing is:

* a volume-uniform fiber gap and a finite bound on C_lift for **every** coarse field, including rough ones, where Wave 85 (Obs E85-2c) reports collapse, or a substitute that avoids the supremum. *Update:* the uniform version is false at large b for straight blocking, see [WILSON_FRUSTRATED_FIBER.md](WILSON_FRUSTRATED_FIBER.md), so a substitute is needed;
* a proof that the blocked measures, which are not Wilson measures, reach a region where a gap is known.

The second item is the passage from weak to strong coupling. Nothing in Wave 28 addresses it, and I have no argument for it.

## Not checked

The Wave 28 numerics for c₁ (I did not rerun them) and Blocks 2–3. Its largest certified 4D coupling is b = 0.6462 for the heat-kernel action, so those blocks do not concern weak coupling. Its L_c = 2, 3, 4 values of c₁ are all below 1.030047. The value above it is an extrapolation.
