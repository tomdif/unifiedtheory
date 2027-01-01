/- A global shape bound for the actual nonlinear one-link plaquette
response. The aligned value is a minimum, and misalignment costs an
explicit polynomial coefficient. This is a pointwise response bound,
not a variance bound or a physical spectral estimate. -/
import UnifiedTheory.Clay.YangMills.SU2NonlinearResponseRotation
import UnifiedTheory.Clay.YangMills.SU2PlaquetteResponseContraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2ResponseAlignment
noncomputable section
open SU2HaarTilt SU2InducedAction SU2CovarianceEllipticity SU2ConditionalInfluence
open scoped Quaternion RealInnerProductSpace

def slope (β : ℝ) : ℝ := 2*β*floorConstant/(1+12*β)^2

theorem slope_nonneg (β : ℝ) (hβ : 0 ≤ β) : 0 ≤ slope β :=
  div_nonneg (mul_nonneg (by positivity) floorConstant_pos.le) (sq_nonneg _)

/-- Integrating the proved covariance floor along a radial segment. -/
theorem radial_increment_lower (β : ℝ) (hβ : 0 ≤ β) (r s : ℝ)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 6) :
    slope β * (s-r) ≤ axisMean (2*β*s) - axisMean (2*β*r) := by
  let f := fun t : ℝ => tiltMean β (t • (1 : ℍ)) 1
  have hd (t : ℝ) : HasDerivAt f (2*β*covariance β (t • (1 : ℍ)) 1 1) t := by
    simpa only [f, zero_add] using mean_direction_hasDerivAt β 0 1 1 t
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hl (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 6)) : slope β ≤ deriv f t := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 6 :=
      (interior_subset : interior (Set.Icc (0 : ℝ) 6) ⊆ Set.Icc (0 : ℝ) 6) ht
    have hn : ‖t • (1 : ℍ)‖ ≤ 6 := by
      simpa only [norm_smul, Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg ht'.1] using ht'.2
    have hc := covariance_six_lower β (t • (1 : ℍ)) 1 hβ hn
    simp only [norm_one, one_pow, mul_one] at hc
    rw [(hd t).deriv]
    unfold slope
    apply (div_le_iff₀ (by positivity : 0 < (1+12*β)^2)).mpr
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*β by positivity)
    nlinarith
  have h := (convex_Icc (0 : ℝ) 6).mul_sub_le_image_sub_of_le_deriv
    hf.continuous.continuousOn hf.differentiableOn hl r ⟨hr, hrs.trans hs⟩
      s ⟨hr.trans hrs, hs⟩ hrs
  dsimp only [f] at h
  simpa only [radial_mean β r hr, radial_mean β s (hr.trans hrs)] using h

/-- Uniform over every six-staple vector and every unit target staple. -/
theorem mean_alignment_lower (β : ℝ) (hβ : 0 ≤ β) (A B : ℍ)
    (hA : ‖A‖ ≤ 6) (hB : ‖B‖ = 1) :
    slope β * (6-⟪A,B⟫) ≤ axisMean (12*β) - tiltMean β A B := by
  have h0 := radial_increment_lower β hβ 0 6 (by norm_num) (by norm_num) (by norm_num)
  have hz : axisMean 0 = 0 := by
    have h := radial_mean β 0 (by norm_num)
    simpa only [zero_smul, tiltMean_zero, mul_zero] using h.symm
  have h6 : 2*β*6 = 12*β := by ring
  simp only [mul_zero, hz, sub_zero, h6] at h0
  by_cases ha : A = 0
  · subst A
    simpa only [inner_zero_left, tiltMean_zero, sub_zero] using h0
  have hr : 0 < ‖A‖ := norm_pos_iff.mpr ha
  have hi : ⟪A,B⟫ ≤ ‖A‖ := by
    simpa only [hB, mul_one] using real_inner_le_norm A B
  have hratio : 0 ≤ 1-⟪A,B⟫/‖A‖ := sub_nonneg.mpr ((div_le_one hr).mpr hi)
  have hl := radial_increment_lower β hβ 0 ‖A‖ (by norm_num) hr.le hA
  have hu := radial_increment_lower β hβ ‖A‖ 6 hr.le hA (by norm_num)
  simp only [mul_zero, hz, sub_zero] at hl
  rw [h6] at hu
  have hp := mul_le_mul_of_nonneg_right hl hratio
  have he : slope β * ‖A‖ * (1-⟪A,B⟫/‖A‖) = slope β * (‖A‖-⟪A,B⟫) := by
    field_simp
  rw [he] at hp
  rw [tiltMean_rotational, mul_div_assoc]
  nlinarith

theorem response_alignment_lower (β : ℝ) (hβ : 0 ≤ β) (A B : ℍ)
    (hA : ‖A‖ ≤ 6) (hB : ‖B‖ = 1) :
    (β*Real.exp (-100)/(1+12*β)^2)*(6-⟪A,B⟫) ≤
      (2-2*tiltMean β A B) - (2-2*axisMean (12*β)) := by
  have h := mean_alignment_lower β hβ A B hA hB
  have he : 2*slope β = β*Real.exp (-100)/(1+12*β)^2 := by
    unfold slope floorConstant
    ring
  rw [← he]
  linarith

open RegulatedGauge PeriodicLattice4 WilsonUniformVariance WilsonSingleLinkStaples
open SingleLinkWilsonOscillation
open WilsonBlockNoiseKernel (basis)
variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

theorem basis_source_constant (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (r : Exterior n Q x μ) :
    exteriorSourceConstant n x μ r (basis n p) = 2 := by
  unfold exteriorSourceConstant sourceConstant
  simp only [WilsonBlockIntegration.source, basis, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [plaquetteTerm_replace n (exteriorConfig n x μ r) x μ 1 p hp]
  simp only [weightedStaple, basis, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', hp, if_true, OneMemClass.coe_one]
  ring

/-- The shape bound is attached to the original Wilson conditional source,
including its additive constant and the actual unit target staple. -/
theorem conditional_plaquette_alignment (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 ≤ β) (r : Exterior n Q x μ) :
    (β*Real.exp (-100)/(1+12*β)^2)*
      (6-⟪exteriorStaple n x μ r, exteriorWeightedStaple n x μ r (basis n p)⟫) ≤
      SU2WilsonConditionalSource.conditionalSource n x μ β (basis n p) r -
        (2-2*axisMean (12*β)) := by
  rw [SU2WilsonConditionalSource.conditionalSource_eq_tiltMean, basis_source_constant n x μ p hp r]
  exact response_alignment_lower β hβ _ _ (exteriorStaple_norm_le_six n x μ r)
    (SU2PlaquetteResponseContraction.basis_staple_norm n x μ p hp r)

/-- Sum of squared disagreements with the target plaquette's unit staple. -/
def alignmentEnergy (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (r : Exterior n Q x μ) : ℝ :=
  ∑ a ∈ affected n x μ,
    ‖(staple n Q (exteriorConfig n x μ r) x μ a : ℍ) -
      exteriorWeightedStaple n x μ r (basis n p)‖^2

omit [NeZero n] in
theorem alignment_energy_identity (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (r : Exterior n Q x μ) :
    alignmentEnergy n x μ p r =
      2*(6-⟪exteriorStaple n x μ r, exteriorWeightedStaple n x μ r (basis n p)⟫) := by
  have hB := SU2PlaquetteResponseContraction.basis_staple_norm n x μ p hp r
  unfold alignmentEnergy
  simp_rw [norm_sub_sq_real, CStarRing.norm_of_mem_unitary
    (staple n Q (exteriorConfig n x μ r) x μ _).property, hB, one_pow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    affected_card_eq_six, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner]
  simp only [exteriorStaple, stapleSum, weightedStaple, one_smul]
  norm_num
  ring

/-- A global polynomial penalty for actual staple misalignment. -/
theorem conditional_energy_lower (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 ≤ β) (r : Exterior n Q x μ) :
    (β*Real.exp (-100)/(2*(1+12*β)^2))*alignmentEnergy n x μ p r ≤
      SU2WilsonConditionalSource.conditionalSource n x μ β (basis n p) r -
        (2-2*axisMean (12*β)) := by
  rw [alignment_energy_identity n x μ p hp r]
  convert conditional_plaquette_alignment n x μ p hp β hβ r using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem conditional_minimum (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 ≤ β) (r : Exterior n Q x μ) :
    2-2*axisMean (12*β) ≤ SU2WilsonConditionalSource.conditionalSource n x μ β (basis n p) r := by
  have h := conditional_energy_lower n x μ p hp β hβ r
  have he : 0 ≤ alignmentEnergy n x μ p r := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ β*Real.exp (-100)/(2*(1+12*β)^2) := by positivity
  nlinarith [mul_nonneg hc he]

/-- At positive coupling, equality with the aligned minimum forces all six
actual exterior staples to equal the target staple. No genericity is assumed. -/
theorem minimum_forces_alignment (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) (β : ℝ) (hβ : 0 < β) (r : Exterior n Q x μ)
    (he : SU2WilsonConditionalSource.conditionalSource n x μ β (basis n p) r =
      2 - 2 * axisMean (12 * β)) :
    ∀ a ∈ affected n x μ, (staple n Q (exteriorConfig n x μ r) x μ a : ℍ) =
      exteriorWeightedStaple n x μ r (basis n p) := by
  have h := conditional_energy_lower n x μ p hp β hβ.le r
  rw [he, sub_self] at h
  have hc : 0 < β*Real.exp (-100)/(2*(1+12*β)^2) := by positivity
  have hEn : 0 ≤ alignmentEnergy n x μ p r := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : alignmentEnergy n x μ p r = 0 := by nlinarith
  unfold alignmentEnergy at hE
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg
    ‖(staple n Q (exteriorConfig n x μ r) x μ a : ℍ)-
      exteriorWeightedStaple n x μ r (basis n p)‖)).mp hE
  intro a ha
  have hz := hzero a ha
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg ((staple n Q (exteriorConfig n x μ r) x μ a : ℍ)-
    exteriorWeightedStaple n x μ r (basis n p))]

end
end UnifiedTheory.Clay.YangMills.SU2ResponseAlignment
