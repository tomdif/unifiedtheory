import Mathlib

/-! Finite-filter estimates for the spherical translation test. The graph-norm
    density of the observed radial functions and the physical measure estimates
    are separate inputs. All integrals use the underlying spectral measure. -/

namespace WilsonSphericalGramMargin

open MeasureTheory Set Filter
open scoped BigOperators

/-- The even four-dimensional spherical translation multiplier. -/
noncomputable def sphericalWeight (R x : ℝ) : ℝ :=
  ∑' n : ℕ, (R^2*x^2/4)^n / (n.factorial : ℝ) / ((n+1).factorial : ℝ)

private theorem summableTerms {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun n : ℕ => z^n / (n.factorial : ℝ) / ((n+1).factorial : ℝ)) := by
  refine (Real.summable_pow_div_factorial z).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  apply div_le_self (by positivity)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Keeping the first two positive terms gives the exact quadratic coefficient. -/
theorem sphericalWeightLower (R x : ℝ) : 1 + (R^2/8)*x^2 ≤ sphericalWeight R x := by
  calc
    _ = ∑ n ∈ Finset.range 2, (R^2*x^2/4)^n / (n.factorial : ℝ) /
        ((n+1).factorial : ℝ) := by norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    _ ≤ _ := (summableTerms (z := R^2*x^2/4) (by positivity)).sum_le_tsum _
      (fun n _ => by positivity)

/-- A Gram margin on every finite complex synthesis extends in the graph norm.
    The two continuous maps are the ordinary and weighted L² inclusions. -/
theorem denseFiniteGram {ι E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (source : ι → E)
    (dense : DenseRange (Finsupp.linearCombination ℂ source))
    (base weighted : E →L[ℂ] H) (rate : ℝ) :
    (∀ c : ι →₀ ℂ, rate * ‖base (Finsupp.linearCombination ℂ source c)‖ ^ 2 ≤
      ‖weighted (Finsupp.linearCombination ℂ source c)‖ ^ 2) ↔
    ∀ x : E, rate * ‖base x‖ ^ 2 ≤ ‖weighted x‖ ^ 2 := by
  constructor
  · intro h x
    exact dense.induction_on (p := fun v => rate * ‖base v‖ ^ 2 ≤ ‖weighted v‖ ^ 2) x
      (isClosed_le (continuous_const.mul (base.continuous.norm.pow 2))
        (weighted.continuous.norm.pow 2)) h
  · intro h c
    exact h _

/-- The ℓ¹ coefficient cost bounds the pointwise magnitude of the actual sum. -/
theorem finiteFilterEnvelope {ι : Type*} (I : Finset ι) (c u : ι → ℂ) (U : ℝ)
    (hu : ∀ i ∈ I, ‖u i‖ ≤ U) :
    ‖∑ i ∈ I, c i * u i‖ ≤ (∑ i ∈ I, ‖c i‖) * U := by
  calc
    _ ≤ ∑ i ∈ I, ‖c i * u i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ‖c i‖ * U := Finset.sum_le_sum fun i hi => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hu i hi) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Finite coefficients of observed real radii meet the inverse-moment
    envelope with `B = ∑ ‖cᵢ‖` and `U = sphericalWeight R₀`. -/
theorem finiteSphericalEnvelope {ι : Type*} (I : Finset ι) (c : ι → ℂ) (R : ι → ℝ)
    (R₀ x : ℝ) (hR : ∀ i ∈ I, R i ∈ Icc 0 R₀) :
    ‖∑ i ∈ I, c i * (sphericalWeight (R i) x : ℂ)‖ ≤
      (∑ i ∈ I, ‖c i‖) * sphericalWeight R₀ x := by
  apply finiteFilterEnvelope
  intro i hi
  obtain ⟨h₁, h₂⟩ := hR i hi
  have hlower := sphericalWeightLower (R i) x
  have hnonneg : 0 ≤ sphericalWeight (R i) x := by
    linarith [mul_nonneg (by positivity : 0 ≤ (R i)^2/8) (sq_nonneg x)]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  unfold sphericalWeight
  apply (summableTerms (z := (R i)^2*x^2/4) (by positivity)).tsum_le_tsum _
    (summableTerms (z := R₀^2*x^2/4) (by positivity))
  intro n
  gcongr

variable {μ : Measure ℝ} {f : ℝ → ℂ} {U W : ℝ → ℝ}

/-- For a unit-normalized filter, an inverse-square envelope forces a second
    moment cost. The proof integrates the square behind the reciprocal-moment
    Cauchy–Schwarz inequality, and permits any measure on positive masses. -/
theorem inverseMomentFilterCost {B A : ℝ} (hB : 0 < B) (hA : 0 < A)
    (hpos : ∀ᵐ x ∂μ, 0 < x) (henv : ∀ᵐ x ∂μ, ‖f x‖ ≤ B * U x)
    (hn : Integrable (fun x => ‖f x‖ ^ 2) μ) (hnorm : (∫ x, ‖f x‖ ^ 2 ∂μ) = 1)
    (hm : Integrable (fun x => x ^ 2 * ‖f x‖ ^ 2) μ)
    (hi : Integrable (fun x => U x ^ 2 / x ^ 2) μ)
    (hbudget : (∫ x, U x ^ 2 / x ^ 2 ∂μ) ≤ A) :
    1 / (A * B ^ 2) ≤ ∫ x, x ^ 2 * ‖f x‖ ^ 2 ∂μ := by
  let a := A * B ^ 2
  have ha : 0 < a := mul_pos hA (sq_pos_of_pos hB)
  have hpoint : ∀ᵐ x ∂μ, (2 * a) * ‖f x‖ ^ 2 ≤
      a ^ 2 * (x ^ 2 * ‖f x‖ ^ 2) + B ^ 2 * (U x ^ 2 / x ^ 2) := by
    filter_upwards [hpos, henv] with x hx hbound
    have hsquare := pow_le_pow_left₀ (norm_nonneg (f x)) hbound 2
    have hyoung : 2 * a * x ^ 2 ≤ a ^ 2 * x ^ 4 + 1 := by
      nlinarith [sq_nonneg (a * x ^ 2 - 1)]
    have hmul := mul_le_mul_of_nonneg_right hyoung (sq_nonneg ‖f x‖)
    field_simp [ne_of_gt hx]
    nlinarith only [hsquare, hmul]
  have h := integral_mono_ae (hn.const_mul (2*a))
    ((hm.const_mul (a^2)).add (hi.const_mul (B^2))) hpoint
  change (∫ x, (2*a)*‖f x‖^2 ∂μ) ≤
    ∫ x, a^2*(x^2*‖f x‖^2) + B^2*(U x^2/x^2) ∂μ at h
  rw [integral_add (hm.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hnorm, mul_one] at h
  have hb := mul_le_mul_of_nonneg_left hbudget (sq_nonneg B)
  change 1 / a ≤ _
  apply (div_le_iff₀ ha).mpr
  apply (le_of_mul_le_mul_left (a := a) _ ha)
  nlinarith only [h, hb, show a = A * B^2 from rfl]

/-- Markov concentration expressed directly as mass of the normalized filter
    below the cutoff. No absolute continuity of the spectral law is needed. -/
theorem lowMassFilterConcentration {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hn : Integrable (fun x => ‖f x‖ ^ 2) μ) (hnorm : (∫ x, ‖f x‖ ^ 2 ∂μ) = 1)
    (hi : Integrable (fun x => W x * ‖f x‖ ^ 2) μ)
    (hquad : ∀ᵐ x ∂μ, α * x^2 ≤ W x) :
    1 - (∫ x, W x * ‖f x‖ ^ 2 ∂μ) / (α * r ^ 2) ≤
      ∫ x in Icc (-r) r, ‖f x‖ ^ 2 ∂μ := by
  let S := Icc (-r) r
  have hpos : 0 < α * r ^ 2 := mul_pos hα (sq_pos_of_pos hr)
  have hpoint : ∀ᵐ x ∂μ.restrict Sᶜ, (α*r^2)*‖f x‖^2 ≤ W x * ‖f x‖^2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl),
      ae_restrict_of_ae hquad] with x hx hw
    have hout : ¬ (-r ≤ x ∧ x ≤ r) := hx
    have hsq : r^2 ≤ x^2 := by
      rcases not_and_or.mp hout with h | h
      · calc
          r^2 ≤ (-x)^2 := pow_le_pow_left₀ hr.le (by linarith [lt_of_not_ge h]) 2
          _ = x^2 := by ring
      · exact pow_le_pow_left₀ hr.le (le_of_lt (lt_of_not_ge h)) 2
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsq hα.le).trans hw)
      (sq_nonneg _)
  have h := integral_mono_ae (hn.integrableOn.const_mul (α*r^2)) hi.integrableOn hpoint
  rw [integral_const_mul] at h
  have hnonneg : 0 ≤ᵐ[μ] fun x => W x * ‖f x‖^2 := by
    filter_upwards [hquad] with x hx
    exact mul_nonneg ((mul_nonneg hα.le (sq_nonneg x)).trans hx) (sq_nonneg _)
  have htail := h.trans (setIntegral_le_integral hi hnonneg)
  have hdiv : (∫ x in Sᶜ, ‖f x‖^2 ∂μ) ≤ (∫ x, W x * ‖f x‖^2 ∂μ)/(α*r^2) :=
    (le_div_iff₀ hpos).mpr (by rwa [mul_comm (∫ x in Sᶜ, ‖f x‖^2 ∂μ)])
  have hsplit := integral_add_compl (μ := μ) (s := S) measurableSet_Icc hn
  rw [hnorm] at hsplit
  change _ ≤ ∫ x in S, ‖f x‖^2 ∂μ
  linarith

/-- The actual spherical excess of a normalized filter with an envelope of
    inverse moment at most `A` is at least `ℓ²/(8 A B²)`. -/
theorem sphericalFilterCost {ℓ B A : ℝ} (hB : 0 < B) (hA : 0 < A)
    (hpos : ∀ᵐ x ∂μ, 0 < x) (henv : ∀ᵐ x ∂μ, ‖f x‖ ≤ B * U x)
    (hn : Integrable (fun x => ‖f x‖ ^ 2) μ) (hnorm : (∫ x, ‖f x‖ ^ 2 ∂μ) = 1)
    (hm : Integrable (fun x => x ^ 2 * ‖f x‖ ^ 2) μ)
    (hi : Integrable (fun x => U x ^ 2 / x ^ 2) μ)
    (hbudget : (∫ x, U x ^ 2 / x ^ 2 ∂μ) ≤ A)
    (hD : Integrable (fun x => (sphericalWeight ℓ x-1)*‖f x‖^2) μ) :
    ℓ^2 / (8*A*B^2) ≤ ∫ x, (sphericalWeight ℓ x-1)*‖f x‖^2 ∂μ := by
  have h := inverseMomentFilterCost hB hA hpos henv hn hnorm hm hi hbudget
  calc
    ℓ^2 / (8*A*B^2) = (ℓ^2/8) * (1/(A*B^2)) := by ring
    _ ≤ (ℓ^2/8) * ∫ x, x^2 * ‖f x‖^2 ∂μ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ∫ x, (ℓ^2/8)*(x^2*‖f x‖^2) ∂μ := (integral_const_mul ..).symm
    _ ≤ _ := integral_mono (hm.const_mul _) hD fun x => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [sphericalWeightLower ℓ x]) (sq_nonneg _)

/-- At least half the filtered mass lies within `4√d/ℓ` when the actual
    spherical excess is at most `d`. For positive mass support this is [0,4√d/ℓ]. -/
theorem halfMassAtSmallExcess {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d)
    (hn : Integrable (fun x => ‖f x‖ ^ 2) μ) (hnorm : (∫ x, ‖f x‖ ^ 2 ∂μ) = 1)
    (hi : Integrable (fun x => (sphericalWeight ℓ x-1)*‖f x‖^2) μ)
    (hsmall : (∫ x, (sphericalWeight ℓ x-1)*‖f x‖^2 ∂μ) ≤ d) :
    1/2 ≤ ∫ x in Icc (-(4*Real.sqrt d/ℓ)) (4*Real.sqrt d/ℓ), ‖f x‖^2 ∂μ := by
  have hquad : ∀ᵐ x ∂μ, (ℓ^2/8)*x^2 ≤ sphericalWeight ℓ x-1 :=
    ae_of_all _ fun x => by linarith [sphericalWeightLower ℓ x]
  have h := lowMassFilterConcentration (r := 4*Real.sqrt d/ℓ) (by positivity) (by positivity)
    hn hnorm hi hquad
  have heq : ℓ^2/8*(4*Real.sqrt d/ℓ)^2 = 2*d := by
    field_simp [ne_of_gt hℓ]
    nlinarith [Real.sq_sqrt hd.le]
  rw [heq] at h
  have hratio : (∫ x, (sphericalWeight ℓ x-1)*‖f x‖^2 ∂μ)/(2*d) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*d)).mpr
    linarith only [hsmall]
  linarith

/-- Angular weight at fixed energy for the transverse compact Maxwell shear. -/
noncomputable def angularWeight (u : ℝ) : ℝ :=
  (4/5)*u^6*(1-u^2)^2 + (8/35)*u^8*(1-u^2)

private theorem angularMoment (j : ℕ) :
    (∫ u in (0:ℝ)..1, u^j * angularWeight u) =
      (4/5)/((j:ℝ)+7) - (48/35)/((j:ℝ)+9) + (4/7)/((j:ℝ)+11) := by
  have hpoly : (fun u : ℝ => u^j * angularWeight u) =
      fun u => (4/5)*u^(j+6) - (48/35)*u^(j+8) + (4/7)*u^(j+10) := by
    funext u
    simp only [angularWeight, pow_add]
    ring
  rw [hpoly, intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp [intervalIntegral.integral_const_mul, integral_pow]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Both angular constants are computed from the integrals of the actual weight. -/
theorem compactShearAngularMoments :
    (∫ u in (0:ℝ)..1, angularWeight u) = 16/1155 ∧
    (∫ u in (0:ℝ)..1, u^2 * angularWeight u) = 368/45045 := by
  constructor
  · have h := angularMoment 0
    norm_num at h
    exact h
  · have h := angularMoment 2
    norm_num at h
    exact h

/-- The mean spatial fraction is `23/39`. Removing its contribution from the
    temporal second-order coefficient leaves `2/39` times the squared radius. -/
theorem compactShearAngularFraction (ℓ : ℝ) :
    let fraction := (∫ u in (0:ℝ)..1, u^2 * angularWeight u) /
        (∫ u in (0:ℝ)..1, angularWeight u)
    fraction = 23/39 ∧ (ℓ^2/8)*(1-fraction) = (2/39)*ℓ^2 := by
  dsimp only
  rw [compactShearAngularMoments.1, compactShearAngularMoments.2]
  constructor <;> ring

#print axioms denseFiniteGram
#print axioms sphericalWeightLower
#print axioms finiteFilterEnvelope
#print axioms finiteSphericalEnvelope
#print axioms inverseMomentFilterCost
#print axioms lowMassFilterConcentration
#print axioms sphericalFilterCost
#print axioms halfMassAtSmallExcess
#print axioms compactShearAngularMoments
#print axioms compactShearAngularFraction

end WilsonSphericalGramMargin
