/-
  Identities and scalar inequalities used with the two reflected spectra.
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
namespace UnifiedTheory.Audit.WilsonClockConeBounds
open Finset
open scoped RealInnerProductSpace


theorem slit_conversion (q c r : ℝ) (hq : 0 < q)
    (h : 4*q*r ≤ 1+2*q*c+q^2) :
    2*r ≤ (q+1/q)/2+c := by
  field_simp
  nlinarith

theorem chord_conversion (q c : ℝ)
    (h : 4*q ≤ 1+2*q*c+q^2) :
    q*(2-2*c) ≤ (1-q)^2 := by
  linarith

theorem complex_cost (q c s : ℝ) (h : c^2+s^2=1) :
    (1-q*c)^2+(q*s)^2=(1-q)^2+q*(2-2*c) := by
  nlinarith [congrArg (fun x : ℝ => q^2 * x) h]

theorem cone_radius (q c s : ℝ) (h : c^2+s^2=1)
    (hcone : q*(2-2*c) ≤ (1-q)^2) :
    (1-q*c)^2+(q*s)^2 ≤ 2*(1-q)^2 := by
  rw [complex_cost q c s h]
  linarith

theorem one_coordinate_step (m r u y : ℝ) (hr : 1 ≤ r)
    (hs : r^2 = 1+2*m) (h : u+r-1 ≤ y) :
    u+m-m^2/2 ≤ y := by
  have hrm : r-1 ≤ m := by nlinarith [sq_nonneg (r-1)]
  have hsquare : (r-1)^2 ≤ m^2 := by
    nlinarith [mul_nonneg (show 0 ≤ m-(r-1) by linarith)
      (show 0 ≤ m+(r-1) by linarith)]
  nlinarith

theorem inverse_coordinate_step (m z : ℝ)
    (hs : (1+z)^2=1+2*m) : m=z+z^2/2 := by
  linarith

theorem increasing_order (u v h a b : ℝ) (huv : u ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : a^2=1+2*(h+u)) (h2 : b^2=1+2*(h+v)) :
    u+(b-1) ≤ v+(a-1) := by
  by_contra! hlt
  have hdiff : 0 < b-a := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr (show 2 ≤ b+a by linarith only [ha,hb])) hdiff.le]

theorem two_steps_loss (u v w a b : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hau : a ≤ u+v) (hal : u+v-u^2/2 ≤ a)
    (hb : a+w-a^2/2 ≤ b) :
    u+v+w-(u+v+w)^2 ≤ b := by
  have h1 : a^2 ≤ (u+v+w)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ u+v+w-a by linarith)
      (show 0 ≤ u+v+w+a by linarith)]
  have h2 : u^2 ≤ (u+v+w)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ v+w by linarith)
      (show 0 ≤ 2*u+v+w by linarith)]
  linarith

theorem lower_edge_comparison (m M r : ℝ) (hm : 0 ≤ m)
    (hr : 1 ≤ r) (hs : r^2=1+M) (h : r-1 ≤ m) :
    M ≤ 2*m+m^2 := by
  nlinarith [mul_nonneg (show 0 ≤ m+1-r by linarith)
    (show 0 ≤ m+1+r by linarith)]

theorem well_real (t : ℝ) (ht : 0 ≤ t) : 4*t/(1+t)^2 ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1-t)]

theorem well_boundary (t : ℝ) : 4*t/(1+t^2) ≤ 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1-t)]

theorem well_high (t : ℝ) (ht : 64 ≤ t) : 4*t/(1+t)^2 ≤ 1/16 := by
  have ht' : 0 < t := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ht'.le (sub_nonneg.mpr ht)]

theorem well_product (s : ℝ) (hs : 3/20 ≤ s) :
    1/(1+s)^3 < 2/3 := by
  have hs' : 0 < s := by linarith
  have hh : (1+3/20 : ℝ)^3 ≤ (1+s)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem well_chord_gain (a b : ℝ)
    (h : 49/50*b ≤ a) (ha : a ≤ 11/200) : b ≤ 1/16 := by
  linarith

theorem well_gap (q r l : ℝ) (hq : q ≤ 1) (hl : 0 < l)
    (h : r^2 ≤ 2*(1-q)^2) (hw : l/64 ≤ r) :
    l/128 ≤ 1-q := by
  by_contra! hlt
  have h1 : (1-q)^2 ≤ (l/128)^2 :=
    pow_le_pow_left₀ (by linarith) hlt.le 2
  have h2 : (l/64)^2 ≤ r^2 :=
    pow_le_pow_left₀ (by positivity) hw 2
  nlinarith [sq_pos_of_pos hl]

theorem double_phase (y q : ℝ) (hq : 0 ≤ q)
    (h1 : y ≤ (1-q)/32) (h2 : q ≤ 1) : 2*y ≤ (1-q^2)/16 := by
  nlinarith [mul_nonneg hq (sub_nonneg.mpr h2)]

end UnifiedTheory.Audit.WilsonClockConeBounds

