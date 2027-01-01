import Mathlib

/-! An integrated late-block innovation bounds the effective mass at
every earlier positive time. This applies to a positive log-convex
heat signal and an innovation bounded by its actual one-block loss. -/

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonLateBlockInnovation

variable {G : ℝ → ℝ} {u t h : ℝ}

private theorem late_loss_le (hG : ∀ s > 0, 0 < G s)
    (hc : ConvexOn ℝ (Set.Ioi 0) (fun s => Real.log (G s)))
    (hu : 0 < u) (ht : 0 < t) (hh : 0 < h) {s : ℝ} (hs : u + t ≤ s) :
    G s - G (s + h) ≤
      (h * ((Real.log (G u) - Real.log (G (u + t))) / t)) * G s := by
  have hspos : 0 < s := by linarith
  have hse : 0 < s + h := by linarith
  have hus : u < u + t := by linarith
  have hsh : s < s + h := by linarith
  have hslope :
      (Real.log (G (u+t)) - Real.log (G u)) / t ≤
        (Real.log (G (s+h)) - Real.log (G s)) / h := by
    rcases lt_or_eq_of_le hs with hlt | heq
    · have h₁ := hc.slope_mono_adjacent (show u ∈ Set.Ioi 0 from hu)
        (show s ∈ Set.Ioi 0 from hspos) hus hlt
      have h₂ := hc.slope_mono_adjacent (show u+t ∈ Set.Ioi 0 by exact add_pos hu ht)
        (show s+h ∈ Set.Ioi 0 from hse) hlt hsh
      simpa using h₁.trans h₂
    · subst s
      simpa using hc.slope_mono_adjacent (show u ∈ Set.Ioi 0 from hu)
        (show u+t+h ∈ Set.Ioi 0 from hse) hus hsh
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hG (s+h) hse) (hG s hspos))
  rw [Real.log_div (hG (s+h) hse).ne' (hG s hspos).ne'] at hlog
  have hrev : (Real.log (G s) - Real.log (G (s+h))) / h ≤
      (Real.log (G u) - Real.log (G (u+t))) / t := by
    simpa only [← neg_div, neg_sub] using neg_le_neg hslope
  have hrate := (div_le_iff₀ hh).mp hrev
  have hratio : 1 - G (s+h) / G s ≤
      h * ((Real.log (G u) - Real.log (G (u+t))) / t) := by linarith
  calc
    G s - G (s+h) = (1 - G (s+h) / G s) * G s := by
      field_simp [(hG s hspos).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (hG s hspos).le

/-- The integral may mix different late preparation times and does
not require uniform pointwise innovation at every such time. -/
theorem averaged_late_innovation_le (hG : ∀ s > 0, 0 < G s)
    (hc : ConvexOn ℝ (Set.Ioi 0) (fun s => Real.log (G s)))
    (hu : 0 < u) (ht : 0 < t) (hh : 0 < h)
    (μ : Measure ℝ) (J : ℝ → ℝ)
    (hlate : ∀ᵐ s ∂μ, u + t ≤ s)
    (hinnov : ∀ᵐ s ∂μ, J s ≤ G s - G (s+h))
    (hJ : Integrable J μ) (hGi : Integrable G μ) (hmass : 0 < ∫ s, G s ∂μ) :
    (∫ s, J s ∂μ) / (h * ∫ s, G s ∂μ) ≤
      (Real.log (G u) - Real.log (G (u+t))) / t := by
  let c := (Real.log (G u) - Real.log (G (u+t))) / t
  have hpoint : ∀ᵐ s ∂μ, J s ≤ (h*c) * G s := by
    filter_upwards [hlate, hinnov] with s hs hj
    exact hj.trans (late_loss_le hG hc hu ht hh hs)
  have hi := integral_mono_ae hJ (hGi.const_mul (h*c)) hpoint
  rw [integral_const_mul] at hi
  apply (div_le_iff₀ (mul_pos hh hmass)).mpr
  change (∫ s, J s ∂μ) ≤ c * (h * ∫ s, G s ∂μ)
  calc
    _ ≤ (h*c) * ∫ s, G s ∂μ := hi
    _ = _ := by ring

end UnifiedTheory.Clay.YangMills.WilsonLateBlockInnovation
