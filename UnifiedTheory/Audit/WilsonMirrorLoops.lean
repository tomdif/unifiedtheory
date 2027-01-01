/-
Finite spectral inequalities for WILSON_MIRROR_LOOPS.
The orbit argument, transfer representation and asymptotics are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonMirrorLoops

open Finset

def mirror (x y : ℝ) : ℝ := x*y*(x-y)^2*(x+y)

theorem orientation_pair (x y : ℝ) :
    x*y^4+y*x^4-x^2*y^3-y^2*x^3=mirror x y := by
  unfold mirror
  ring

theorem mirror_symm (x y : ℝ) : mirror x y = mirror y x := by
  unfold mirror
  ring

theorem mirror_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mirror x y := by
  unfold mirror
  positivity

theorem mirror_nonzero (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < mirror x y := by
  have h : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  unfold mirror
  exact mul_pos (mul_pos (mul_pos hx hy) h) (add_pos hx hy)

theorem mirror_vacuum (x : ℝ) :
    mirror 1 x=x*(1-x)^2*(1+x) := by unfold mirror; ring

theorem strip_bound (x y : ℝ) (hx : 0 ≤ y) (hy : y ≤ x) :
    (x-y)^2*(x+y) ≤ x^3 := by
  have h : 0 ≤ x := hx.trans hy
  have t : 0 ≤ y*(x^2+y*(x-y)) := by
    have : 0 ≤ x-y := sub_nonneg.mpr hy
    positivity
  linarith only [t]

theorem mirror_small (x y : ℝ) (hy : 0 ≤ y) (hle : y ≤ x) (hx : x ≤ 1) :
    mirror x y ≤ y*x^3 := by
  have x0 := hy.trans hle
  calc
    mirror x y = (x*y)*((x-y)^2*(x+y)) := by unfold mirror; ring
    _ ≤ (x*y)*x^3 := mul_le_mul_of_nonneg_left (strip_bound x y hy hle) (mul_nonneg x0 hy)
    _ ≤ y*x^3 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hy hx) (by positivity)

theorem mirror_min (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ux : x ≤ 1) (uy : y ≤ 1) :
    mirror x y ≤ min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,mirror_symm]
    exact (mirror_small y x hx h uy).trans
      (mul_le_of_le_one_right hx (pow_le_one₀ hy uy))
  · rw [min_eq_right h]
    exact (mirror_small x y hy h ux).trans
      (mul_le_of_le_one_right hy (pow_le_one₀ hx ux))

theorem mirror_tail (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ r) (uy : y ≤ r) (h : r ≤ 1) :
    mirror x y ≤ x*r^3 := by
  rcases le_total x y with e | e
  · rw [mirror_symm]
    exact (mirror_small y x hx e (uy.trans h)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy uy 3) hx)
  · exact (mirror_small x y hy e (ux.trans h)).trans
      (mul_le_mul e (pow_le_pow_left₀ hx ux 3) (by positivity) hx)

theorem mirror_lower (x : ℝ) (hx : 0 ≤ x) (ux : x ≤ 1/2) :
    x/4 ≤ mirror 1 x := by
  rw [mirror_vacuum]
  have A : 1/4 ≤ (1-x)^2 := by nlinarith [sq_nonneg (x-1/2)]
  have B : 1/4 ≤ (1-x)^2*(1+x) := A.trans
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  linarith only [mul_le_mul_of_nonneg_left B hx]

theorem general_pair (x y : ℝ) (k : ℕ) :
    x*y^(k+2)+y*x^(k+2)-x^2*y^(k+1)-y^2*x^(k+1) =
       x*y*(x-y)*(x^k-y^k) := by
  rw [pow_add,pow_add,pow_add,pow_add]
  ring

theorem general_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ x*y*(x-y)*(x^k-y^k) := by
  rw [mul_assoc]
  apply mul_nonneg (mul_nonneg hx hy)
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (pow_le_pow_left₀ hx h k))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h k))

theorem general_upper (x y : ℝ) (hy : 0 ≤ y) (h : y ≤ x) (k : ℕ) :
    x*y*(x-y)*(x^k-y^k) ≤ y*x^(k+2) := by
  have hx := hy.trans h
  calc
    _ ≤ x*y*x*x^k := mul_le_mul
      (mul_le_mul_of_nonneg_left (sub_le_self _ hy) (mul_nonneg hx hy))
      (sub_le_self _ (pow_nonneg hy k)) (sub_nonneg.mpr (pow_le_pow_left₀ hy h k))
      (by positivity)
    _ = _ := by rw [pow_add]; ring

variable {ι : Type*}

theorem row_upper (s : Finset ι) (x : ℝ) (a y : ι → ℝ)
    (hx : 0 ≤ x) (ux : x ≤ 1)
    (hy : ∀ i ∈ s, 0 ≤ y i) (uy : ∀ i ∈ s, y i ≤ 1)
    (ha : ∑ i ∈ s, (a i)^2 ≤ 1) :
    (∑ i ∈ s, (a i)^2*mirror x (y i)) ≤ x := by
  calc
    _ ≤ ∑ i ∈ s, (a i)^2*x := by
      refine sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_left
        ((mirror_min x (y i) hx (hy i hi) ux (uy i hi)).trans (min_le_left _ _)) (sq_nonneg _)
    _ ≤ x := by rw [← sum_mul]; exact mul_le_of_le_one_left hx ha

theorem row_tail (s : Finset ι) (x r : ℝ) (a y : ι → ℝ)
    (hx : 0 ≤ x) (ux : x ≤ r) (hr : r ≤ 1)
    (hy : ∀ i ∈ s, 0 ≤ y i) (uy : ∀ i ∈ s, y i ≤ r)
    (ha : ∑ i ∈ s, (a i)^2 ≤ 1) :
    (∑ i ∈ s, (a i)^2*mirror x (y i)) ≤ x*r^3 := by
  calc
    _ ≤ ∑ i ∈ s, (a i)^2*(x*r^3) := by
      refine sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (mirror_tail x (y i) r hx (hy i hi) ux (uy i hi) hr) (sq_nonneg _)
    _ ≤ x*r^3 := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (mul_nonneg hx (pow_nonneg (hx.trans ux) _)) ha

theorem local_leak :
    (9/20 : ℝ)^4*(7/20) > 1/10000 ∧ (9/20 : ℝ)^11*(7/20) < 1/10000 := by
  constructor <;> norm_num

end UnifiedTheory.Audit.WilsonMirrorLoops
