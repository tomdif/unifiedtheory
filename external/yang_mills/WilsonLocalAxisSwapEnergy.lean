import Mathlib

/-! Weighted estimates for a proposed local axis swap of a Wilson cut.
The acceptance, bad-set mass and total swap energy are inputs. -/

namespace YangMillsMassGap.WilsonLocalAxisSwapEnergy

open scoped BigOperators

variable {ι : Type*}

open scoped Classical

/-- The pointwise charge on a proposed swap. -/
theorem accepted_swap_point {g g' : ℂ} {w α X ε : ℝ} {good : Prop}
    (hε : 0 < ε) (hw : 0 ≤ w) (ha : 0 ≤ α) (hgood : good → Real.exp (-X) ≤ α) :
    (if ε * ‖g‖ < ‖g' - g‖ then w * ‖g‖ ^ 2 else 0) ≤
      (if ¬good then w * ‖g‖ ^ 2 else 0) +
      w * α * ‖g' - g‖ ^ 2 / (Real.exp (-X) * ε ^ 2) := by
  let rate := Real.exp (-X) * ε ^ 2
  have hr : 0 < rate := by dsimp [rate]; positivity
  have hcharge : 0 ≤ w * α * ‖g' - g‖ ^ 2 / rate := by positivity
  by_cases hg : good
  · simp only [hg, not_true_eq_false, if_false, zero_add]
    split_ifs with hf
    · apply (le_div_iff₀ hr).2
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ ε * ‖g‖) (norm_nonneg _)).2 hf.le
      calc
        w * ‖g‖ ^ 2 * rate = w * (Real.exp (-X) * (ε * ‖g‖) ^ 2) := by dsimp [rate]; ring
        _ ≤ w * (α * ‖g' - g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hgood hg) hsq (sq_nonneg _) ha) hw
        _ = _ := by ring
    · exact hcharge
  · simp only [hg, not_false_eq_true, if_true]
    split_ifs <;> linarith [mul_nonneg hw (sq_nonneg ‖g‖)]

/-- Unnormalized mass of an event, tilted by the squared amplitude. -/
noncomputable def eventMass (s : Finset ι) (w : ι → ℝ) (g : ι → ℂ) (A : ι → Prop) : ℝ := by
  classical
  exact ∑ i ∈ s, if A i then w i * ‖g i‖ ^ 2 else 0

/-- The bad-set and accepted-energy bound holds without dividing by the
amplitude at individual points, including points at which it vanishes. -/
theorem accepted_swap_mass_bound (s : Finset ι) (w α : ι → ℝ) (g g' : ι → ℂ)
    (good : ι → Prop) {X ε B E : ℝ} (hε : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ α i)
    (hgood : ∀ i ∈ s, good i → Real.exp (-X) ≤ α i)
    (hbad : eventMass s w g (fun i ↦ ¬good i) ≤ B)
    (henergy : ∑ i ∈ s, w i * α i * ‖g' i - g i‖ ^ 2 ≤ E) :
    eventMass s w g (fun i ↦ ε * ‖g i‖ < ‖g' i - g i‖) ≤
      B + E / (Real.exp (-X) * ε ^ 2) := by
  classical
  let rate := Real.exp (-X) * ε ^ 2
  have hr : 0 < rate := by dsimp [rate]; positivity
  have hpoint (i : ι) (hi : i ∈ s) :
      (if ε * ‖g i‖ < ‖g' i - g i‖ then w i * ‖g i‖ ^ 2 else 0) ≤
        (if ¬good i then w i * ‖g i‖ ^ 2 else 0) +
        (w i * α i * ‖g' i - g i‖ ^ 2) / rate :=
    accepted_swap_point hε (hw i hi) (ha i hi) (hgood i hi)
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hbad' : (∑ i ∈ s, if ¬good i then w i * ‖g i‖ ^ 2 else 0) ≤ B := by
    refine le_trans (le_of_eq ?_) hbad
    unfold eventMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : good i <;> simp [hi]
  refine le_trans (le_of_eq ?_) (hsum.trans
    (add_le_add hbad' (div_le_div_of_nonneg_right henergy hr.le)))
  unfold eventMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ε * ‖g i‖ < ‖g' i - g i‖ <;> simp [hi]

/-- Probability under the normalized squared-amplitude tilt. B is the
bad fraction and E is the accepted squared swap energy per unit mass. -/
theorem accepted_swap_probability (s : Finset ι) (w α : ι → ℝ) (g g' : ι → ℂ)
    (good : ι → Prop) {X ε B E : ℝ} (hε : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ α i)
    (hgood : ∀ i ∈ s, good i → Real.exp (-X) ≤ α i)
    (hmass : 0 < ∑ i ∈ s, w i * ‖g i‖ ^ 2)
    (hbad : eventMass s w g (fun i ↦ ¬good i) ≤ B * (∑ i ∈ s, w i * ‖g i‖ ^ 2))
    (henergy : ∑ i ∈ s, w i * α i * ‖g' i - g i‖ ^ 2 ≤
      E * (∑ i ∈ s, w i * ‖g i‖ ^ 2)) :
    eventMass s w g (fun i ↦ ε * ‖g i‖ < ‖g' i - g i‖) /
        (∑ i ∈ s, w i * ‖g i‖ ^ 2) ≤ B + E * Real.exp X / ε ^ 2 := by
  apply (div_le_iff₀ hmass).2
  refine (accepted_swap_mass_bound s w α g g' good hε hw ha hgood hbad henergy).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

open MeasureTheory

/-- The same charge integrates against an arbitrary measure, including a
continuous Wilson law. Neither the measure nor the tilted norm must already
be normalized. -/
theorem accepted_swap_integral [MeasurableSpace ι] (μ : Measure ι) (α : ι → ℝ)
    (g g' : ι → ℂ) (bad : Set ι) {X ε : ℝ} (hε : 0 < ε)
    (hα : ∀ i, 0 ≤ α i) (hgood : ∀ i, i ∉ bad → Real.exp (-X) ≤ α i)
    (hb : MeasurableSet bad) (hf : MeasurableSet {i | ε * ‖g i‖ < ‖g' i - g i‖})
    (hint : Integrable (fun i ↦ ‖g i‖ ^ 2) μ)
    (hcost : Integrable (fun i ↦ α i * ‖g' i - g i‖ ^ 2) μ) :
    (∫ i in {i | ε * ‖g i‖ < ‖g' i - g i‖}, ‖g i‖ ^ 2 ∂μ) ≤
      (∫ i in bad, ‖g i‖ ^ 2 ∂μ) +
        (∫ i, α i * ‖g' i - g i‖ ^ 2 ∂μ) / (Real.exp (-X) * ε ^ 2) := by
  let fail := {i | ε * ‖g i‖ < ‖g' i - g i‖}
  let amp := fun i ↦ ‖g i‖ ^ 2
  let cost := fun i ↦ α i * ‖g' i - g i‖ ^ 2
  let rate := Real.exp (-X) * ε ^ 2
  change (∫ i in fail, amp i ∂μ) ≤ (∫ i in bad, amp i ∂μ) + (∫ i, cost i ∂μ) / rate
  rw [← integral_indicator hf, ← integral_indicator hb]
  calc
    _ ≤ ∫ i, bad.indicator amp i + cost i / rate ∂μ := by
      apply integral_mono (hint.indicator hf) ((hint.indicator hb).add (hcost.div_const _))
      intro i
      simpa [Set.indicator, fail, amp, cost, rate] using
        (accepted_swap_point (g := g i) (g' := g' i) (w := 1) hε zero_le_one (hα i) (hgood i))
    _ = _ := by rw [integral_add (hint.indicator hb) (hcost.div_const _), integral_div]

/-- Weighted Cauchy-Schwarz for real factors. -/
theorem weighted_cauchy (s : Finset ι) (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, w i * u i * v i ≤
      Real.sqrt (∑ i ∈ s, w i * (u i) ^ 2) * Real.sqrt (∑ i ∈ s, w i * (v i) ^ 2) := by
  calc
    _ = ∑ i ∈ s, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show Real.sqrt (w i) * u i * (Real.sqrt (w i) * v i) =
          (Real.sqrt (w i)) ^ 2 * u i * v i by ring, Real.sq_sqrt (hw i)]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ = _ := by simp only [mul_pow, Real.sq_sqrt (hw _)]

/-- The central density can be replaced by the product of the two endpoint
amplitudes, with explicit errors measured at the two endpoints. -/
theorem endpoint_product_error (s : Finset ι) (w : ι → ℝ) (l g r : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, w i * ‖star (l i) * r i - star (g i) * g i‖ ≤
      Real.sqrt (∑ i ∈ s, w i * ‖l i - g i‖ ^ 2) * Real.sqrt (∑ i ∈ s, w i * ‖r i‖ ^ 2) +
      Real.sqrt (∑ i ∈ s, w i * ‖g i‖ ^ 2) * Real.sqrt (∑ i ∈ s, w i * ‖r i - g i‖ ^ 2) := by
  calc
    _ ≤ ∑ i ∈ s, (w i * ‖l i - g i‖ * ‖r i‖ + w i * ‖g i‖ * ‖r i - g i‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hid : star (l i) * r i - star (g i) * g i =
          star (l i - g i) * r i + star (g i) * (r i - g i) := by rw [star_sub]; ring
      rw [hid]
      have h := mul_le_mul_of_nonneg_left
        (norm_add_le (star (l i - g i) * r i) (star (g i) * (r i - g i))) (hw i)
      simpa only [norm_mul, norm_star, mul_add, mul_assoc] using h
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (weighted_cauchy s w (fun i ↦ ‖l i - g i‖) (fun i ↦ ‖r i‖) hw)
      (weighted_cauchy s w (fun i ↦ ‖g i‖) (fun i ↦ ‖r i - g i‖) hw)

end YangMillsMassGap.WilsonLocalAxisSwapEnergy

#print axioms YangMillsMassGap.WilsonLocalAxisSwapEnergy.accepted_swap_mass_bound
#print axioms YangMillsMassGap.WilsonLocalAxisSwapEnergy.accepted_swap_probability
#print axioms YangMillsMassGap.WilsonLocalAxisSwapEnergy.accepted_swap_integral
#print axioms YangMillsMassGap.WilsonLocalAxisSwapEnergy.accepted_swap_point
#print axioms YangMillsMassGap.WilsonLocalAxisSwapEnergy.weighted_cauchy
#print axioms YangMillsMassGap.WilsonLocalAxisSwapEnergy.endpoint_product_error
