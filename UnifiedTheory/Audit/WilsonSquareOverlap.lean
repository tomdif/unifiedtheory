/-
  Algebra and finite averaging for WILSON_SQUARE_OVERLAP.md.
  No asymptotic, transfer, patch, or Yang-Mills theorem is formalized here.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSquareOverlap
open Real Finset

theorem conditional_pair {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (a b : ℝ) :
    ∑ i ∈ s, w i*((1+a*x i)*(1+b*y i)) =
      1+a*(∑ i ∈ s, w i*x i)+b*(∑ i ∈ s, w i*y i)+
        a*b*(∑ i ∈ s, w i*(x i*y i)) := by
  have h (i : ι) : w i*((1+a*x i)*(1+b*y i)) =
      w i+a*(w i*x i)+b*(w i*y i)+a*b*(w i*(x i*y i)) := by ring
  simp_rw [h, sum_add_distrib, ←mul_sum, hw]

theorem two_cells {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p x : ι → ℝ) (q y : κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, p i*q j*(x i*y j) =
    (∑ i ∈ s, p i*x i)*(∑ j ∈ t, q j*y j) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem shared_bit (a b : ℝ) :
    ((1+a)*(1+b)+(1-a)*(1-b))/2 = 1+a*b := by ring

theorem conditional_centers {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (m : ℝ) :
    ∑ i ∈ s, p i*(x i-m) = (∑ i ∈ s, p i*x i)-m := by
  simp_rw [mul_sub, sum_sub_distrib, ←sum_mul, hp, one_mul]

theorem centered_cross {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hz : ∑ i ∈ s, p i*x i = 0) (a : ℝ) :
    ∑ i ∈ s, p i*(x i*a) = 0 := by
  simp_rw [←mul_assoc, ←sum_mul, hz, zero_mul]

theorem random_sign_second (a b : ℝ) :
    ((a+b)^2+(a-b)^2)/2 = a^2+b^2 := by ring

theorem random_sign_fourth (a b : ℝ) :
    ((a+b)^4+(a-b)^4)/2 = a^4 + 6*a^2*b^2 + b^4 := by ring

theorem random_sign_tail {v z p : ℝ} (hv : 0 < v) (hz : v/2 ≤ z)
    (h : z^2 ≤ p*(3*v^2)) : 1/12 ≤ p := by
  have hh : (v/2)^2 ≤ z^2 := pow_le_pow_left₀ (by positivity) hz 2
  apply le_of_mul_le_mul_right _ (show 0 < v^2 by positivity)
  linarith only [hh,h]

theorem common_center {p q r : ℝ} (hp : 0 ≤ p) (hq : 3/4 ≤ q)
    (hr : p*q ≤ r) : p ≤ 4*r/3 := by
  linarith only [mul_le_mul_of_nonneg_left hq hp,hr]

theorem residual_line {m D bnd : ℝ} (hm : 0 < m) (h : D ≤ m*bnd) :
    D/m^2 ≤ bnd/m := by
  field_simp
  linarith

theorem strip_fraction {a : ℝ} (ha : 1 ≤ a) :
    a^3/a^32 ≤ 1/(a^8)^3 := by
  have hp : 0 < a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul, ←pow_add, one_mul]
  exact pow_le_pow_right₀ ha (by decide)

theorem total_square_cost {V b : ℝ} (hb : 0 < b) (K L t s : ℝ) :
    K * (t*s^4/b^2)^2 * (L*V/b^3) =
      K*t^2*L*V*s^8/b^7 := by
  field_simp

theorem seventh_scale {v b : ℝ} (hv : 0 < v) (hb : 0 < b) (j : ℝ) :
    (v^8)*(j/(v^8))^8/(b^8)^7 = (j/(v^7*b^7))^8 := by
  field_simp

end UnifiedTheory.Audit.WilsonSquareOverlap
