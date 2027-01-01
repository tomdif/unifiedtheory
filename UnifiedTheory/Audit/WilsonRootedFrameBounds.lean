/-
  Frame averaging, two different Green ranges and the retained charge.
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
namespace UnifiedTheory.Audit.WilsonRootedFrameBounds
open Finset
open scoped RealInnerProductSpace


theorem visit_squares {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (h C : ℝ) (hh : 0 ≤ h)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hu : ∀ i ∈ S, p i ≤ h)
    (ht : ∑ i ∈ S, p i ≤ C) :
    ∑ i ∈ S, (p i)^2 ≤ h*C := by
  calc
    _ ≤ ∑ i ∈ S, h * p i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hu i hi) (hp i hi)
    _ = _ := (Finset.mul_sum S p h).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hh

theorem visit_decay (C r : ℝ) (hr : 0 < r) :
    (C / r^3)*(C*r) = (C/r)^2 := by
  field_simp

theorem reciprocal_telescope (r : ℝ) :
    1/r = 2/r - 2/(2*r) := by
  by_cases h : r = 0
  · simp [h]
  · field_simp
    ring

theorem common_target (a b w x : ℝ) :
    (a*w) - x*(b*w) = (a-x*b)*w := by ring

theorem step_summation (p p' o o' : ℝ) :
    o*(p'-p) = o'*p' - o*p - (o'-o)*p' := by ring

theorem spatial_cost (g A d : ℝ) (hd : 0 < d) :
    d^4*(g*A/d^4)*(g*A) = g^2*A^2 := by
  field_simp

theorem shell_cost (g A d : ℝ) (hd : 0 < d) :
    d*(g*A/d^2+g^2*A^2) = g*A/d + g^2*A^2*d := by
  field_simp

theorem two_radius_split (u p s t H C J F B x : ℝ)
    (h : u-p = x+t*H) (hb : B=(t-s)*C*F) :
    u = x+s*J+B+p+s*(H-J)+(t-s)*(H-C*F) := by
  rw [hb]
  nlinarith only [h]

theorem four_costs (r : ℝ) (hr : 0 < r) :
    let g := 1/r^3
    let s := r
    let t := r^2
    g/s = 1/r^4 ∧ g^2*s^2 = 1/r^4 ∧ g^2*t = 1/r^4 ∧ g/r = 1/r^4 := by
  dsimp
  constructor
  · field_simp
  constructor
  · field_simp
  constructor <;> field_simp

theorem largest_gain (s t gain : ℝ)
    (h₁ : gain ≤ 1/2+s) (h₂ : gain ≤ 1-2*s)
    (h₃ : gain ≤ 1-t) (h₄ : gain ≤ 1/2+t/2) :
    gain ≤ 2/3 ∧ (gain = 2/3 → s = 1/6 ∧ t = 1/3) := by
  constructor
  · linarith
  · intro he
    constructor <;> linarith

theorem frame_cost_exponent (e : ℝ) :
    -1/2+e+1/3-(-2/3+4*e) = 1/2-3*e := by ring

theorem positive_slack (v e : ℝ) (hmin : 1/2 < v) (hv : v < 2/3) (he : e = (2/3-v)/100) :
    0 < e ∧ v-2/3+4*e+e/2 < -e ∧ -1/2+e+2/6+e/2 < -e := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem radial_norm (L U G pi2 : ℝ) (hU : 0 < U)
    (hL : 0 < L) (h : (8*U)^2 ≤ 8*U*G*(2*pi2/L)) :
    4*L*U ≤ G*pi2 := by
  rw [← mul_div_assoc, le_div_iff₀ hL] at h
  apply le_of_mul_le_mul_left _ hU
  nlinarith only [h]

theorem charge_cost (p G W d L : ℝ)
    (hd : 0 ≤ d) (h : 4*L*p ≤ G*d) (hw : G ≤ 6*W) :
    2*L*p ≤ 3*W*d := by
  linarith [mul_le_mul_of_nonneg_right hw hd]

theorem adding_intervals (p v a : ℝ) :
    4*(1/2-a)+2*(v-1/2)*p=2+(2*v-1)*p-4*a := by ring

theorem selected_limit (u : ℝ) :
    (2+(2*(2/3:ℝ)-1)*1)*u/3=7*u/9 := by ring

end UnifiedTheory.Audit.WilsonRootedFrameBounds
