/-
  Appell covariance split and bounds in the signed thermal frequency calculation.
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
namespace UnifiedTheory.Audit.WilsonAppellFaceChecks
open Finset
open scoped RealInnerProductSpace


theorem centered_quadratic (x y a b : ℝ) :
    (x-a)*(y-b)=x*y-a*y-b*x+a*b := by ring

theorem lower_to_upper (m B u v x : ℝ)
    (hm : 0 ≤ m) (hb : 0 ≤ B) (hu : u ≤ m*B*x) (hv : x ≤ v) :
    u ≤ m*B*v := le_trans hu (mul_le_mul_of_nonneg_left hv (by positivity))

theorem covariance_sandwich (a x t c : ℝ) (h : a = x+t)
    (ht : 0 ≤ t) (hu : t ≤ 2*c^2) : x ≤ a ∧ a ≤ x+2*c^2 := by
  constructor <;> linarith

theorem reflection_pair (w x y : ℝ) (hw : 0 ≤ w) (hx : x ≤ 1) (hy : y=w*x) :
    w+y ≤ 2*w := by nlinarith [mul_le_mul_of_nonneg_left hx hw]

theorem geometric_product (z c : ℝ) :
    (1-z)^2+2*z*(1-c) = 1-2*z*c+z^2 := by ring

theorem kernel_positive (z c t : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1)
    (hc : c ≤ 1) (ht : t ≤ 1) :
    0 ≤ (1-t)*(1-z^2)/((1-z)^2+2*z*(1-c)) := by
  have h₁ : 0 ≤ 1-t := by linarith
  have h₂ : 0 ≤ 1-z^2 := by nlinarith
  have h₃ : 0 ≤ 1-c := by linarith
  positivity

theorem kernel_floor (x y v t : ℝ)
    (hv : 0 < v) (h : v*t ≤ x*y) :
    t ≤ x*y/v := (le_div_iff₀ hv).mpr (by linarith)

theorem contact_cost (A B C n : ℝ) (ha : A ≤ 2*n) (hb : B ≤ 2*n) (hc : C ≤ 4*n) :
    A+B+C ≤ 8*n := by linarith

theorem even_bound (power K w : ℝ) (h : |power-K| ≤ w) :
    K ≤ power+w := by linarith [(abs_le.mp h).1]

theorem odd_bound (power K w : ℝ) (hp : 0 ≤ power) (h : |power+K| ≤ w) :
    K ≤ w := by linarith [(abs_le.mp h).2]

theorem join_band (P v e o K L s t c : ℝ)
    (hc : 0 < c) (hp : P ≤ 2*(e+o)) (he : c*e ≤ 2*K)
    (ho : c*o ≤ 2*L) (hk : K ≤ s+t) (hl : L ≤ v-t) :
    P ≤ 4*(s+v)/c := by
  apply (le_div_iff₀ hc).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp hc.le]

theorem array_count {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (w : ℝ) (hw : (s.card : ℝ) ≤ w+1) :
    (∑ i ∈ s, a i)^2 ≤ (w+1)*∑ i ∈ s, (a i)^2 :=
  le_trans sq_sum_le_card_mul_sum_sq (mul_le_mul_of_nonneg_right hw
    (sum_nonneg fun i _ => sq_nonneg (a i)))

end UnifiedTheory.Audit.WilsonAppellFaceChecks
