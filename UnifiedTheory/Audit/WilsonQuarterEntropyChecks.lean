/-
Strip interpolation and scalar deductions for the measured Wilson entropy.
The inputs about the trace, boundary norms and derivative are hypotheses.
-/
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Set Filter Complex.HadamardThreeLines
open scoped Topology

namespace UnifiedTheory.Audit.WilsonQuarterEntropyChecks

/-- The sign of the real boundary derivative at saturation. -/
theorem strip_contact (F : ℂ → ℂ) (d : ℝ)
    (hd : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1))
    (hl : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ 1)
    (hr : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ 1)
    (h0 : F 0 = 1)
    (ht : HasDerivWithinAt (fun t : ℝ => (F t).re) d (Ioi 0) 0) : d ≤ 0 := by
  have he := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioi 0 by simp)).mp ht
  apply le_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx hx'
  change 0 < x at hx
  change x < 1 at hx'
  have hz : (x : ℂ) ∈ verticalClosedStrip 0 1 := ⟨hx.le,hx'.le⟩
  have a := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hd hb hl hr
  have g : (F x).re ≤ 1 := (Complex.re_le_norm _).trans (by simpa using a)
  rw [slope_def_field]
  simp only [Complex.ofReal_zero, h0, Complex.one_re, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) hx.le

theorem upper_entropy (F : ℂ → ℂ) (S I : ℝ)
    (hd : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1))
    (hl : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ 1)
    (hr : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ 1)
    (h0 : F 0 = 1)
    (ht : HasDerivWithinAt (fun t : ℝ => (F t).re) (S/4-I/4) (Ioi 0) 0) :
    S ≤ I := by
  linarith [strip_contact F _ hd hb hl hr h0 ht]

theorem lower_entropy (F : ℂ → ℂ) (S I : ℝ)
    (hd : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1))
    (hl : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ 1)
    (hr : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ 1)
    (h0 : F 0 = 1)
    (ht : HasDerivWithinAt (fun t : ℝ => (F t).re) (I/2-S/2) (Ioi 0) 0) :
    I ≤ S := by
  linarith [strip_contact F _ hd hb hl hr h0 ht]

theorem earlier_power (F : ℂ → ℂ) (h M : ℝ) (hh : 0 < h)
    (hd : DiffContOnCl ℂ F (verticalStrip (-1) h))
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip (-1) h))
    (hl : ∀ z ∈ Complex.re ⁻¹' {-1}, ‖F z‖ ≤ 1)
    (hr : ∀ z ∈ Complex.re ⁻¹' {h}, ‖F z‖ ≤ M) :
    ‖F 0‖ ≤ M ^ ((1 : ℝ) / (1+h)) := by
  have hz : (0 : ℂ) ∈ verticalClosedStrip (-1) h :=
    ⟨by change (-1:ℝ) ≤ 0; norm_num,hh.le⟩
  have a := norm_le_interp_of_mem_verticalClosedStrip' (by linarith : (-1:ℝ) < h)
    hz hd hb hl hr
  simpa [sub_neg_eq_add,add_comm] using a

theorem density_sum (D I Y r S : ℝ) (h : (r/2-1)*S ≤ D-(r/2)*I)
    (g : D+Y ≤ r*I) : (r-2)*S+Y ≤ D := by nlinarith

theorem density_split (a b c d w x y z : ℝ) :
    (b+d-w-y)+(a+c-x-z) = (a-w)+(b-x)+(c-y)+(d-z) := by ring

theorem edge_large (a b c d l l' y : ℝ) (h : y < a)
    (hs : l+l'=a+b+c+d) :
    l>y/4 ∨ l'>y/4 ∨ b< -y/6 ∨ c< -y/6 ∨ d< -y/6 := by
  by_cases h₁ : l>y/4
  · exact Or.inl h₁
  by_cases h₂ : l'>y/4
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : b< -y/6
  · exact Or.inr (Or.inr (Or.inl h₃))
  by_cases h₄ : c< -y/6
  · exact Or.inr (Or.inr (Or.inr (Or.inl h₄)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

theorem clipped_tail (u v h e p a : ℝ)
    (h1 : 1-v ≤ h+e) (h2 : h ≤ 1-3*u/4) (h3 : v ≤ 2*p+3*a) :
    u ≤ 4/3*(2*p+3*a+e) := by linarith

theorem volume_cancel (P x a e d : ℝ)
    (hp : 0 < P) (h : P^3*x/4*a ≤ P^3*d+e) :
    x/4*a ≤ d+e/P^3 := by
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 3 hp.ne')]
  linarith

theorem renyi_identity (m h : ℝ) (hh : 0 < h) (hm : 1 ≤ m) :
    (1-(1+h)/(1+m*h))*(1+h) = ((1+h)/(1+m*h))*h*(m-1) := by
  have hn : 0 < 1+m*h := by nlinarith
  field_simp
  ring

theorem clock_orders :
    (2:ℝ)/(1+2*1)=2/3 ∧ (2:ℝ)/(1+3*1)=1/2 := by norm_num

theorem purity_test : (1.139:ℝ)*0.9369^2 < 1 := by norm_num

theorem binary_drift (x A u v : ℝ)
    (hx : 7.2 ≤ x) (ha : 0 < A) (hu : A ≤ u)
    (hv : -A*v ≤ u*(-x+7.175)) : x-7.175 ≤ v := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ x-7.175 by linarith)]

theorem amplification (x u : ℝ) (hu : u ≤ 70*x) (hn : 0 ≤ u) :
    4900*u^2 ≤ (4900*x)^2 := by
  nlinarith [mul_self_le_mul_self hn hu]

theorem rate_slack : (1:ℝ)/50 < 85/4000 ∧ 7.2-7.175 > (1:ℝ)/50 := by norm_num

end UnifiedTheory.Audit.WilsonQuarterEntropyChecks
