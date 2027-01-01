import Mathlib

namespace YangMillsMassGap.WilsonWorldlineShear

open MeasureTheory
open scoped InnerProductSpace

/-- The two senses of rotation by adjacent angles average to the
cosine of the angle difference times the original bond. -/
theorem twist_bond_average {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →ₗᵢ[ℝ] V) (x y : V) (t u : ℝ) :
    ⟪Real.cos t • x + Real.sin t • J x, Real.cos u • y + Real.sin u • J y⟫_ℝ +
    ⟪Real.cos t • x - Real.sin t • J x, Real.cos u • y - Real.sin u • J y⟫_ℝ =
      2 * Real.cos (t-u) * ⟪x,y⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, J.inner_map_map, Real.cos_sub]
  ring

/-- The scalar two-draw identity used after single-link integration by parts. -/
theorem replica_difference_covariance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f g : α → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, ∫ y, (f x - f y) * (g x - g y) ∂μ ∂μ) =
      2 * ((∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)) := by
  have inner (x : α) :
      (∫ y, (f x - f y) * (g x - g y) ∂μ) =
        f x * g x - f x * (∫ y, g y ∂μ) - (∫ y, f y ∂μ) * g x +
          (∫ y, f y * g y ∂μ) := by
    have heq (y : α) :
        (f x - f y) * (g x - g y) =
          f x * g x - f x * g y - f y * g x + f y * g y := by ring
    simp_rw [heq]
    have h₁ : Integrable (fun y => f x * g x - f x * g y) μ :=
      (integrable_const (f x * g x)).sub (hg.const_mul (f x))
    have h₂ : Integrable (fun y => f x * g x - f x * g y - f y * g x) μ :=
      h₁.sub (hf.mul_const (g x))
    rw [integral_add h₂ hfg, integral_sub h₁ (hf.mul_const (g x)),
        integral_sub (integrable_const (f x * g x)) (hg.const_mul (f x)),
        integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul]
    rw [integral_const_mul]
  simp_rw [inner]
  have h₁ : Integrable (fun x => f x * g x - f x * (∫ y, g y ∂μ)) μ :=
    hfg.sub (hf.mul_const _)
  have h₂ : Integrable (fun x => f x * g x - f x * (∫ y, g y ∂μ) -
      (∫ y, f y ∂μ) * g x) μ := h₁.sub (hg.const_mul _)
  rw [integral_add h₂ (integrable_const (∫ y, f y * g y ∂μ)),
      integral_sub h₁ (hg.const_mul (∫ y, f y ∂μ)),
      integral_sub hfg (hf.mul_const (∫ y, g y ∂μ)), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  ring

/-- The spectral multiplier bound for repeated random-scan projections. -/
theorem sweep_multiplier {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x^n ≤ n * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx1 (n := n)) (sub_nonneg.mpr hx1)
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [h, ih]

/-- A one-tick variance bound in a finite physical energy band. -/
theorem band_innovation_fraction {a Λ ρ v : ℝ} (hρ : ρ < 1)
    (hloss : (1 - ρ) * v ≤ 1 - Real.exp (-(a * Λ))) :
    v ≤ a * Λ / (1 - ρ) := by
  apply (le_div_iff₀ (sub_pos.mpr hρ)).mpr
  linarith [Real.add_one_le_exp (-(a * Λ))]

/-- Converting a logarithmic heat secant into a prepared variance bound. -/
theorem prepared_innovation_fraction {ρ v r L n : ℝ}
    (hρ : ρ < 1) (hn : 0 < n)
    (hloss : (1 - ρ) * v ≤ 1 - r) (hsec : Real.exp (-(L/n)) ≤ r) :
    v ≤ L / (n * (1 - ρ)) := by
  have h : (1 - ρ) * v ≤ L/n := by linarith [Real.add_one_le_exp (-(L/n))]
  have hh := (le_div_iff₀ hn).mp h
  apply (le_div_iff₀ (mul_pos hn (sub_pos.mpr hρ))).mpr
  linarith only [hh]

/-- A heat loss puts an explicit probability floor above a chosen energy. -/
theorem ultraviolet_weight_floor {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : α → ℝ) (hE : Measurable E)
    {s K δ : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (fun x => Real.exp (-(s * E x))) μ)
    (hheat : (∫ x, Real.exp (-(s * E x)) ∂μ) ≤ 1 - δ) :
    1 - Real.exp (s * K) * (1 - δ) ≤ μ.real {x | K < E x} := by
  let low := {x : α | E x ≤ K}
  have hm : MeasurableSet low := measurableSet_le hE measurable_const
  have hpt (x : α) :
      low.indicator (fun _ => Real.exp (-(s*K))) x ≤ Real.exp (-(s * E x)) := by
    by_cases hx : x ∈ low
    · rw [Set.indicator_of_mem hx]
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left hx hs)
    · rw [Set.indicator_of_notMem hx]
      exact (Real.exp_pos _).le
  have h :=
    (integral_mono ((integrable_const (Real.exp (-(s*K)))).indicator hm) hint hpt).trans hheat
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at h
  have hu := mul_le_mul_of_nonneg_right h (Real.exp_pos (s*K)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hu
  have hcompl : {x | K < E x} = lowᶜ := by
    ext x
    simp [low]
  rw [hcompl, measureReal_compl hm, probReal_univ]
  linarith only [hu]

end YangMillsMassGap.WilsonWorldlineShear

#print axioms YangMillsMassGap.WilsonWorldlineShear.twist_bond_average
#print axioms YangMillsMassGap.WilsonWorldlineShear.replica_difference_covariance
#print axioms YangMillsMassGap.WilsonWorldlineShear.sweep_multiplier
#print axioms YangMillsMassGap.WilsonWorldlineShear.band_innovation_fraction
#print axioms YangMillsMassGap.WilsonWorldlineShear.prepared_innovation_fraction
#print axioms YangMillsMassGap.WilsonWorldlineShear.ultraviolet_weight_floor
