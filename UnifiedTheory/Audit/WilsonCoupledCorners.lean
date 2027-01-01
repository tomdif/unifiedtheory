/-
  Finite algebra from WILSON_COUPLED_CORNERS.md and WILSON_COMPACT_FRAME.md.
  These results assume the required spectral estimates.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonCoupledCorners
open Finset

def barrier (r x c : ℝ) : ℝ := r^2 + (x+r)^2 + c

theorem barrier_scale {x c r s : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hle : r ≤ s) :
    barrier r x c ≤ barrier s x c := by
  unfold barrier
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ x+r+s by linarith)]

theorem quadratic_jensen {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * f i)^2 ≤ ∑ i ∈ s, w i * (f i)^2 := by
  let m := ∑ i ∈ s, w i * f i
  have hn : 0 ≤ ∑ i ∈ s, w i * f i ^ 2 -
      (2*m) * (∑ i ∈ s, w i * f i) + (∑ i ∈ s, w i) * m^2 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    nlinarith [mul_nonneg (hw i hi) (sq_nonneg (f i-m))]
  rw [hs] at hn
  dsimp [m] at hn
  linarith

theorem barrier_mix {ι : Type*} (s : Finset ι) (w R X C : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    barrier (∑ i ∈ s, w i * R i) (∑ i ∈ s, w i * X i) (∑ i ∈ s, w i * C i)
    ≤ ∑ i ∈ s, w i * barrier (R i) (X i) (C i) := by
  have h := quadratic_jensen s w (fun i => X i + R i) hw hs
  simp only [mul_add, Finset.sum_add_distrib] at h
  unfold barrier
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [quadratic_jensen s w R hw hs]

theorem barrier_chord (l x u a b c : ℝ) :
    (u-x)*(barrier l b c-a*l)+(x-l)*(barrier u b c-a*u)
       -(u-l)*(barrier x b c-a*x) = 2*(u-l)*(u-x)*(x-l) := by
  unfold barrier
  ring

theorem barrier_closure {r l u a b c : ℝ}
    (hru : r ≤ u) (hr : a*r ≤ barrier r b c)
    (hl : barrier l b c ≤ a*l) (hu : barrier u b c < a*u) :
    r ≤ l := by
  by_contra! h
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hru) (sub_nonpos.mpr hl)
  have ht := mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr hu)
  have hp := mul_nonneg (sub_nonneg.mpr (h.le.trans hru)) (sub_nonneg.mpr hr)
  have hp' : 0 ≤ 2*(u-l)*(u-r)*(r-l) := by
    have ha := sub_nonneg.mpr hru
    have hb := sub_nonneg.mpr h.le
    have hc := sub_nonneg.mpr (h.le.trans hru)
    positivity
  linarith [barrier_chord l r u a b c]

theorem new_weights_total {ι : Type*} (s : Finset ι) (w R : ι → ℝ)
    (hs : ∑ i ∈ s, w i = 1) (hr : (∑ i ∈ s, w i * R i) < 1) :
    (∑ i ∈ s, w i * (1-R i) / (1-∑ j ∈ s, w j * R j)) = 1 := by
  rw [← Finset.sum_div]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs]
  exact div_self (ne_of_gt (sub_pos.mpr hr))

theorem new_weights_mean {ι : Type*} (s : Finset ι) (w R X : ι → ℝ)
    (hr : ∀ i ∈ s, R i < 1) (t : ℝ) :
    (∑ i ∈ s, (w i * (1-R i) / t) * (X i/(1-R i))) =
      (∑ i ∈ s, w i * X i) / t := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h := ne_of_gt (sub_pos.mpr (hr i hi))
  by_cases ht : t = 0
  · simp [ht]
  field_simp

theorem normalization_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.012) :
    1/(1-x) ≤ 1+1.013*x := by
  apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hu hx]

theorem response_slack : (0.125224 : ℝ) * (1+0.14315) < 0.14315 := by
  norm_num

theorem physical_scale {D N R g : ℝ} (hD : 0 < D) (hN : 0 < N) (hR : 0 < R)
    (ht : N / D ≤ R) (hg : 0.017/N ≤ g) :
    0.017/R ≤ D*g := by
  have h := (div_le_iff₀ hD).mp ht
  have hh := (div_le_iff₀ hN).mp hg
  have hpos : 0 ≤ g := by nlinarith
  apply (div_le_iff₀ hR).mpr
  nlinarith [mul_le_mul_of_nonneg_left h hpos]

end UnifiedTheory.Audit.WilsonCoupledCorners
