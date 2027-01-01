/-
  Skew phases, weighted triangle deficits and the constants in a reflection cost.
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
namespace UnifiedTheory.Audit.WilsonSkewTriangle
open Finset
open scoped RealInnerProductSpace


section Triangle
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem three_sides (x y z : H) :
    ‖x+y+z‖^2 = ‖x‖^2+‖y‖^2+‖z‖^2+
       2*(⟪x,y⟫+⟪y,z⟫+⟪z,x⟫) := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm x z]
  ring

theorem cyclic_deficit (x y z : H) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    3/2 ≤ (1+⟪x,y⟫)+(1+⟪y,z⟫)+(1+⟪z,x⟫) := by
  have xa : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  have ya : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  have za : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  nlinarith only [three_sides x y z, sq_nonneg ‖x+y+z‖, xa, ya, za]

theorem one_side (x y : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    0 ≤ 1+⟪x,y⟫ := by
  have xa : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  have ya : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  nlinarith only [norm_add_sq_real x y, sq_nonneg ‖x+y‖, xa, ya]

theorem weighted_triangle (x y z : H) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (a b c w : ℝ)
    (hw : 0 ≤ w) (ha : w ≤ a) (hb : w ≤ b) (hc : w ≤ c) :
    3/2*w ≤ a*(1+⟪x,y⟫)+b*(1+⟪y,z⟫)+c*(1+⟪z,x⟫) := by
  linarith only [mul_le_mul_of_nonneg_left (cyclic_deficit x y z hx hy hz) hw,
    mul_le_mul_of_nonneg_right ha (one_side x y hx hy),
    mul_le_mul_of_nonneg_right hb (one_side y z hy hz),
    mul_le_mul_of_nonneg_right hc (one_side z x hz hx)]

theorem kraus_pair (x y : H) :
    2*⟪x,y⟫ ≤ ‖x‖^2+‖y‖^2 := by
  linarith only [norm_sub_sq_real x y, sq_nonneg ‖x-y‖]

theorem radial_decrease (u v : H) (a : ℝ)
    (h : ‖u‖ ≤ a*‖v‖) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ‖u-a • v‖^2 ≤ ‖u-v‖^2 := by
  have h1 : ⟪u,v⟫ ≤ a*‖v‖^2 :=
    calc ⟪u,v⟫
      _ ≤ ‖u‖*‖v‖ := real_inner_le_norm u v
      _ ≤ a*‖v‖*‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg v)
      _ = a*‖v‖^2 := by ring
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb),
    sq_nonneg ((1-a)*‖v‖)]

end Triangle

theorem paired_defect (B C R : ℝ)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (h : R ≤ B+C) (hr : 0 ≤ R) :
    R^2 ≤ 2*(B^2+C^2) := by
  nlinarith [sq_nonneg (B-C)]

theorem gap_ray (q Δ e : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 < Δ)
    (h : Δ*(1-q^2) ≤ e) :
    Δ*(2-2*q) ≤ 2*e := by
  nlinarith only [h, mul_nonneg hd.le (mul_nonneg hq (sub_nonneg.mpr hq'))]

theorem constant_cost : (1-1/Real.sqrt 2)^2 ≥ (8:ℝ)/100 := by
  have h : (100:ℝ)/71 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have h1 : 1/Real.sqrt 2 ≤ 71/100 := by
    rw [div_le_iff₀ (show 0 < Real.sqrt 2 by linarith)]
    linarith
  nlinarith

theorem reflection_cost (B C e Δ κ : ℝ) (hd : 0 < Δ) (hk : 0 ≤ κ)
    (h : (1-1/Real.sqrt 2)^2*κ ≤ (B+C)^2)
    (hb : Δ*B^2 ≤ 2*e) (hc : Δ*C^2 ≤ 2*e) :
    κ*Δ/100 ≤ e := by
  have h1 : 8/100*κ ≤ 2*(B^2+C^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right constant_cost hk, h, sq_nonneg (B-C)]
  linarith only [hb, hc, mul_le_mul_of_nonneg_left h1 hd.le]

theorem ground_weight {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ)
    (hm : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, (f i)^3 ≤ M*∑ i ∈ s, (f i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    nlinarith only [mul_le_mul_of_nonneg_right (hm i hi) (sq_nonneg (f i))]

theorem powers_low (n : ℝ) :
    (n+1/2)^2 ≥ n*(n+1) := by nlinarith

theorem powers_high (n : ℝ) (hn : 0 ≤ n) :
    (n+1/2)^2*(n+2) ≤ (n+1)^3 := by nlinarith

theorem harmonic_error (a b : ℝ) (ha : 0 ≤ a-b) (hb : 0 ≤ b) :
    (a-b)^2 ≤ a^2-b^2 := by nlinarith

theorem odd_threshold (g κ δ : ℝ) (h : 600*δ ≤ κ*g) :
    6*δ ≤ κ*g/100 := by linarith

end UnifiedTheory.Audit.WilsonSkewTriangle

