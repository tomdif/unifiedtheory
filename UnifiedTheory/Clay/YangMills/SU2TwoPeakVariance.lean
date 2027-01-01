/- A polynomial-grid variance floor from a local response witness near the
peak of an actual compact Gibbs density. All premises are quantitative and
are discharged for the Wilson two-link fiber in the application module. -/
import UnifiedTheory.Clay.YangMills.GibbsPeakPatch
import UnifiedTheory.Clay.YangMills.SU2ProductPatch

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.SU2TwoPeakVariance
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge SU2QuaternionEquivalence SU2ProductPatch

variable {I : Type*} [Fintype I]

def gridFloor (δ : ℝ) (K : ℕ) : ℝ := Real.exp (-97)*δ^2/(16*(2*(K : ℝ)+1)^16)

theorem gridFloor_pos (δ : ℝ) (hδ : 0 < δ) (K : ℕ) : 0 < gridFloor δ K := by
  unfold gridFloor
  positivity

omit [Fintype I] in
/-- An endpoint separated from any given center can be selected without
using a measure-preserving adaptive transformation. -/
theorem far_endpoint (A f : (I → UnitQuaternion) → ℝ) (u v : I → UnitQuaternion)
    (δ m : ℝ) (hsep : δ ≤ |f v - f u|) (hcost : |A v - A u| ≤ 96) :
    ∃ a, A a ≤ A u+96 ∧ δ/2 ≤ |f a-m| := by
  by_cases hu : δ/2 ≤ |f u-m|
  · exact ⟨u,by linarith,hu⟩
  · have ht := abs_sub_le (f v) m (f u)
    rw [abs_sub_comm m (f u)] at ht
    exact ⟨v,by have h := (abs_le.mp hcost).2; linarith,by linarith⟩

/-- The reference measure is the product Haar law on exactly two links. -/
theorem centered_lower (hI : Fintype.card I = 2)
    (A f : (I → UnitQuaternion) → ℝ) (hA : Continuous A) (hf : Continuous f)
    (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hAc : CoordinateBound A (12 * β)) (hfc : CoordinateBound f (4 * β))
    (hw : ∀ u, ∃ v, δ ≤ |f v - f u| ∧ |A v - A u| ≤ 96)
    (K : ℕ) (hK : 0 < K) (hscale : 256 * β ≤ δ * (K : ℝ)) (m : ℝ) :
    gridFloor δ K ≤ ∫ z, (f z-m)^2 ∂CompactGibbsContinuity.law
      (Measure.pi (fun _ : I => compactHaar UnitQuaternion)) A := by
  let μH := Measure.pi (fun _ : I => compactHaar UnitQuaternion)
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hA.continuousOn
  obtain ⟨v,hsep,hcost⟩ := hw u
  obtain ⟨a,ha,hfar⟩ := far_endpoint A f u v δ m hsep hcost
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hsmall : 64*β/(K : ℝ) ≤ δ/4 := (div_le_iff₀ hKr).mpr (by nlinarith)
  have hsmallA : 192*β/(K : ℝ) ≤ 1 := by
    have he : 192*β/(K : ℝ) = 3*(64*β/(K : ℝ)) := by ring
    rw [he]
    linarith
  have hAf (z : I → UnitQuaternion) (hz : z ∈ box a K) : |A z-A a| ≤ 1 := by
    have h := box_variation A (12 * β) (by positivity) hAc a z K hz
    rw [hI] at h
    have he : (12 * β)*(2 : ℝ)*(8/(K : ℝ)) = 192*β/(K : ℝ) := by ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    exact h.trans hsmallA
  have hff (z : I → UnitQuaternion) (hz : z ∈ box a K) : |f z-f a| ≤ δ/4 := by
    have h := box_variation f (4 * β) (by positivity) hfc a z K hz
    rw [hI] at h
    have he : (4 * β)*(2 : ℝ)*(8/(K : ℝ)) = 64*β/(K : ℝ) := by ring
    norm_num only [Nat.cast_ofNat] at h
    rw [he] at h
    exact h.trans hsmall
  have hc (z : I → UnitQuaternion) (hz : z ∈ box a K) : A z ≤ A u+97 := by
    have h := (abs_le.mp (hAf z hz)).2
    linarith
  have hd (z : I → UnitQuaternion) (hz : z ∈ box a K) : δ/4 ≤ |f z-m| := by
    have h := hff z hz
    have ht := abs_sub_le (f a) (f z) m
    rw [abs_sub_comm (f a) (f z)] at ht
    linarith
  have hl := GibbsPeakPatch.centered_lower μH A f hA hf u
    (fun z => hu (Set.mem_univ z)) (box a K) (box_measurable a K) m (δ/4) 97
    (by positivity) hc hd
  have hm := box_mass a K hK
  rw [hI] at hm
  norm_num only [Nat.reduceMul] at hm
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ Real.exp (-97)*(δ/4)^2 by positivity)
  have he : Real.exp (-97)*(δ/4)^2*(1/(2*(K : ℝ)+1)^16) = gridFloor δ K := by
    unfold gridFloor
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at hh
  exact hh.trans hl

theorem variance_lower (hI : Fintype.card I = 2)
    (A f : (I → UnitQuaternion) → ℝ) (hA : Continuous A) (hf : Continuous f)
    (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hAc : CoordinateBound A (12 * β)) (hfc : CoordinateBound f (4 * β))
    (hw : ∀ u, ∃ v, δ ≤ |f v - f u| ∧ |A v - A u| ≤ 96)
    (K : ℕ) (hK : 0 < K) (hscale : 256 * β ≤ δ * (K : ℝ)) :
    gridFloor δ K ≤ variance f (CompactGibbsContinuity.law
      (Measure.pi (fun _ : I => compactHaar UnitQuaternion)) A) := by
  rw [variance_eq_integral hf.measurable.aemeasurable]
  exact centered_lower hI A f hA hf β δ hβ hδ hδ1 hAc hfc hw K hK hscale _

end
end UnifiedTheory.Clay.YangMills.SU2TwoPeakVariance
