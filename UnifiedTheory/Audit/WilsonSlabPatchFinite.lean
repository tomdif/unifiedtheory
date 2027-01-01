/-
  Finite prediction, conditioning and periodic dissipation estimates.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSlabPatchFinite
open Finset
open scoped RealInnerProductSpace


section Prediction

variable {ι : Type*} [Fintype ι]

theorem weighted_square (p f g : ι → ℝ) (c : ℝ) :
    ∑ i, p i * (f i - c*g i)^2 =
      (∑ i, p i * (f i)^2) - (2*c)*(∑ i, p i * f i * g i) +
      c^2 * (∑ i, p i * (g i)^2) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem cell_variance (p f : ι → ℝ) (m : ℝ)
    (hm : (∑ i, p i) * m = ∑ i, p i*f i) :
    ∑ i, p i*(f i - m)^2 =
      (∑ i, p i * (f i)^2) - (∑ i, p i*f i)^2 / (∑ i, p i) := by
  have h := weighted_square p f (fun _ => 1) m
  simp only [mul_one, one_pow] at h
  rw [h, ← hm]
  field_simp
  ring

theorem risk_best (p f a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i * (f i - a i) * (b i - a i) = 0) :
    (∑ i, p i * (f i - a i)^2) ≤ (∑ i, p i * (f i - b i)^2) := by
  have e := weighted_square p (fun i => f i - a i) (fun i => b i-a i) 1
  simp only [one_mul, sub_sub_sub_cancel_right, h, mul_zero, sub_zero, one_pow] at e
  rw [e]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem change_law (p q f g : ι → ℝ) (c : ℝ)
    (hd : ∀ i, p i ≤ c*q i) :
    ∑ i, p i * (f i - g i)^2 ≤ c * ∑ i, q i * (f i-g i)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

theorem total_variation (p q r : ι → ℝ)
    (hl : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ 4)
    (he : ∑ i, p i = ∑ i, q i) :
    (∑ i, p i*r i) - (∑ i, q i*r i) ≤ 2 * ∑ i, |p i-q i| := by
  have h : ∑ i, (p i - q i) = 0 := by rw [sum_sub_distrib, he, sub_self]
  calc
    _ = ∑ i, (p i - q i)*(r i-2) := by
      rw [show (∑ i, (p i-q i)*(r i-2)) =
          (∑ i, (p i*r i - q i*r i)) - (∑ i, (p i-q i))*2 by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)]
      rw [h, zero_mul, sub_zero, sum_sub_distrib]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rcases le_total (q i) (p i) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hu i))]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (hl i)]

theorem pinned_reveal (p f g : ι → ℝ) (h : ∑ i, p i * (f i-g i) * g i = 0) :
    (∑ i, p i*f i*g i) = ∑ i, p i*(g i)^2 := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← h]
  exact sum_congr rfl (fun _ _ => by ring)

theorem diagonal_bound (p f : ι → ℝ) (v : ℝ)
    (hv : v ≤ ∑ i, p i * (f i)^2) (hp : ∀ i, 0 ≤ p i)
    (hf : ∀ i, |f i| ≤ 1) : v ≤ ∑ i, p i := by
  refine hv.trans (sum_le_sum fun i _ => ?_)
  obtain ⟨h1,h2⟩ := abs_le.mp (hf i)
  exact mul_le_of_le_one_right (hp i) (by nlinarith)

end Prediction

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weighted_residual (x y z : H) (b : ℝ)
    (h : ⟪x,y⟫ = ⟪x,z⟫) :
    2*b*⟪x,y⟫ - b^2 * ‖z‖^2 ≤ ‖x‖^2 := by
  have ha : (0:ℝ) ≤ ‖x - b • z‖^2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs] at ha
  rw [h]
  linarith

theorem translation_error (x y : H) :
    |⟪x,y⟫| ≤ (‖x‖^2+‖y‖^2)/2 :=
  (abs_real_inner_le_norm x y).trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

omit [InnerProductSpace ℝ H] in
theorem grid_rounding (x y : H) (d : ℝ) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ d) :
    ‖x‖^2-‖y‖^2 ≤ 2*d := by
  have hh : ‖x‖-‖y‖ ≤ d := (norm_sub_norm_le x y).trans h
  have hn : 0 ≤ d := (norm_nonneg _).trans h
  have hp : 0 ≤ ‖x‖+‖y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hh hp,
    mul_le_mul_of_nonneg_left (add_le_add hx hy) hn]

end Hilbert

theorem independent_extension (a b x y g e : ℝ)
    (h : g*a ≤ x+e) (hz : b ≤ y) (hb : 0 ≤ b) (hg : g ≤ 1) :
    g*(a+b) ≤ x+y+e := by nlinarith

theorem patch_transport (a b x y g e d c : ℝ)
    (ha : a ≤ b+d) (hb : g*b ≤ x+e) (hx : x ≤ y+c*d)
    (hg : 0 ≤ g) :
    g*a ≤ y+e+(g+c)*d := by
  nlinarith [mul_le_mul_of_nonneg_left ha hg]

theorem b_choice (g S m : ℝ) (hg : 0 < g) (hm : 0 < m) :
    2*(g*S/m)*S - (g*S/m)^2*m/g = g*S^2/m := by
  field_simp
  ring

theorem periodic_rate (B g r e x a b c : ℝ)
    (hl : g*B*e-r ≤ x) (hu : x ≤ a + (b+c)*e)
    (hc : 2*c ≤ g*B-b) (he : 0 ≤ e) :
    (g*B-b)*e/2-r ≤ a := by
  nlinarith [mul_le_mul_of_nonneg_right hc he]

theorem seam_bound (r d x y a : ℝ) (hr : |x| ≤ r) (hs : |y| ≤ r)
    (ha : 0 ≤ a) (hd : d=(1-a)*x+a*y) :
    |d-x| ≤ 2*a*r := by
  rw [hd, show (1-a)*x+a*y-x = a*(y-x) by ring,
    abs_mul, abs_of_nonneg ha]
  have h : |y-x| ≤ r+r := (abs_sub _ _).trans (add_le_add hs hr)
  nlinarith [mul_le_mul_of_nonneg_left h ha]

theorem prefix_cover :
    (1:ℝ)/8+1/100+1/2 < 3/4+2/100 ∧
    2*((3:ℝ)/4+2/100)+1/100 < 2 ∧
    (1:ℝ)/2+16/1000 < 5/8 := by norm_num

theorem slab_cost (c p r u t : ℝ)
    (h : p ≤ c*u) (h' : u ≤ r+t) (hc : 0 ≤ c) :
    p ≤ c*r+c*t := by nlinarith [mul_le_mul_of_nonneg_left h' hc]

end UnifiedTheory.Audit.WilsonSlabPatchFinite
