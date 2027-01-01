/-
Algebra used in the quadrant, projected-event and Jacobi arguments.
The analytic core, subspace projection, gauge averaging, and the
Denisov-Rakhmanov and Remling theorems are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonLocalHankel

theorem reflected_turn (t x c s : ℝ) :
    (c*(-t) + s*x, -s*(-t)+c*x) = (-(c*t-s*x),s*t+c*x) := by
  apply Prod.ext <;> dsimp <;> ring

theorem translated_turn (d R c s : ℝ) (h : c^2+s^2=1) :
    c*(c*d-s*R)-s*(-s*d-c*R)=d ∧
    s*(c*d-s*R)+c*(-s*d-c*R) = -R := by
  constructor
  · nlinarith only [congrArg (fun a : ℝ => a*d) h]
  · nlinarith only [congrArg (fun a : ℝ => a*R) h]

theorem ordered_shift (u v t w : ℝ) (h : u < v) (ht : 0 < t) (hw : 0 ≤ w) :
    t*u+w*u < t*v+w*v := by
  linarith [mul_lt_mul_of_pos_left h ht, mul_le_mul_of_nonneg_left h.le hw]

theorem cutoff_error (n r b y z : ℝ) (hn : 0 ≤ n) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : z^2 ≤ n^2*r^2+2*n^2*b^2) (hy : n*r+2*n*b ≤ y) :
    z ≤ y := by
  have a : 0 ≤ n*r+2*n*b := by positivity
  have c : z^2 ≤ (n*r+2*n*b)^2 := by
    nlinarith only [h, show 0 ≤ n^2*r*b by positivity, show 0 ≤ n^2*b^2 by positivity]
  have k : z ≤ n*r+2*n*b := by
    apply le_of_not_gt
    intro u
    nlinarith
  exact k.trans hy

theorem field_lower (a b d e : ℝ) (ha : 4*d ≤ a) (hb : a ≤ b+e)
    (he : e ≤ 2*d) : 2*d ≤ b := by linarith

theorem private_density (a b d R : ℝ) (hd : 0 ≤ d) (hr : 0 < R)
    (hb : 2*d ≤ b) (h : 2*R*a = b) : (d/R)^2 ≤ a^2 := by
  have q : d/R ≤ a := by
    apply (div_le_iff₀ hr).mpr
    nlinarith
  exact pow_le_pow_left₀ (div_nonneg hd hr.le) q 2

theorem sum_dominates {ι : Type*} (s : Finset ι) (w y : ι → ℝ)
    (i : ι) (hi : i ∈ s) (hw : ∀ j ∈ s, 0 ≤ w j) (hy : ∀ j ∈ s, 0 ≤ y j) :
    w i*y i ≤ ∑ j ∈ s, w j*y j := by
  exact single_le_sum (f := fun j => w j*y j) (fun j hj => mul_nonneg (hw j hj) (hy j hj)) hi

theorem quarter_image (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 4*x*(1-x) ∧ 4*x*(1-x) ≤ 1 := by
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr hx')
  · nlinarith [sq_nonneg (2*x-1)]

theorem half_interval (x y : ℝ) (h : x < y) (hy : y ≤ 1/2) :
    4*x*(1-x) < 4*y*(1-y) := by
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 1-x-y from by linarith)]

theorem monic_ratio (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (c/b)/(b/a) = a*c/(b*b) := by
  field_simp

theorem jacobi_weight (a q x y : ℝ) :
    (a*x^2+q*y^2+2*x*y) - (a*x^2+q*y^2-2*x*y)=4*x*y := by ring

theorem alternating_sum (diag tail norm : ℝ) (hl : 0 ≤ diag-2*tail)
    (hh : diag+2*tail ≤ norm) : 4*tail ≤ norm := by linarith

theorem bond_bound (a r t : ℝ) (ht : 0 < 1-t^2)
    (h : 4*a + 2*r*t/(1-t^2) ≤ 2/(1-t^2)) :
    4*a*(1-t^2) ≤ 2*(1-r*t) := by
  rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ ht] at h
  linarith

theorem optimized_bond (a r t s : ℝ) (ht : 0 < 1-t^2)
    (h : 4*a*(1-t^2) ≤ 2*(1-r*t))
    (hs : r*t = 1-s) (hts : (1+s)*t^2=1-s) :
    4*a ≤ 1+s := by
  apply le_of_mul_le_mul_right _ ht
  nlinarith only [h, hs, hts]

theorem overshoot (d s r : ℝ) (hd : 0 ≤ d) (h : d ≤ s) (hs : s^2 = 1-r^2) :
    r^2 ≤ 1-d^2 := by
  nlinarith

theorem eighth (a r : ℝ) (ha : 4*a ≥ r) (hk : a ≤ 1/8) :
    r ≤ 1/2 := by linarith

theorem capped_image (r x : ℝ) (hx : 0 ≤ x) (hr : x ≤ r) (h : r ≤ 1/2) :
    0 ≤ x*(1-x) ∧ x*(1-x) ≤ r*(1-r) := by
  constructor
  · exact mul_nonneg hx (by linarith)
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1-x-r from by linarith)]

end UnifiedTheory.Audit.WilsonLocalHankel
