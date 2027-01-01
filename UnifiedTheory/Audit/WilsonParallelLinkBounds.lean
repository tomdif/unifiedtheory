/-
  Finite inequalities used for the conditional gap on parallel Wilson links.
  The integral estimates and the limit of the conditional operators are analytic.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonParallelLinkBounds
open Finset

theorem chord_radius (s u v : ℝ) :
    1-((1-s)*u+s*v)^2 =
      (1-s)*(1-u^2)+s*(1-v^2)+s*(1-s)*(u-v)^2 := by ring

theorem speed_numerator (z w l : ℝ) :
    4*w*z*l+(z-w*l)^2 = (z+w*l)^2 := by ring

theorem mixed_speed (a r t : ℝ) (ht : 0 < t)
    (ha : 0 ≤ a) (h₁ : a*t ≤ 1) (h₂ : 4*a*t^2 ≤ r^2) :
    4*a^2*t^3 ≤ r^2 := by
  calc
    _ = (a*t)*(4*a*t^2) := by ring
    _ ≤ 1*r^2 := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
    _ = _ := one_mul _

theorem correlation_cost (r k : ℝ) (hk : 0 ≤ k)
    (h : r^2 ≤ k*(1-r^2)) : 1 ≤ 2*(1+k)*(1-r) := by
  linarith [mul_nonneg (show 0 ≤ 1+k by linarith) (sq_nonneg (1-r))]

theorem linear_trial (r u v : ℝ) (hr : 0 ≤ r)
    (hu : u ≤ 1-r^2) (hv : v ≤ 1-r^2) :
    (u+v)/(2+2*r) ≤ 1-r := by
  rw [div_le_iff₀ (by positivity : 0 < 2+2*r)]
  linarith

theorem small_field_chord (x t r : ℝ) (h : r^2 = 1+t^2+2*t*x) :
    r-(1+t*x) = t^2/2-(r-1)^2/2 := by linarith

theorem large_field_chord (x t r : ℝ) (h : r^2 = 1+t^2+2*t*x) :
    2*t*(r-(t+x)) = 1-(r-t)^2 := by linarith

theorem joint_loss (l a x y : ℝ) :
    (l*x^2+a*y^2-2*x*y)/2 =
     ((l-1)*x^2+(a-1)*y^2+(x-y)^2)/2 := by ring

theorem reciprocal_envelope (p s : ℝ) (hp : 0 ≤ p) (hs : p ≤ s) (hs' : s < 3) :
    1/(10-2*p) ≤ 1/10 + p/(10*(5-s)) := by
  have h₁ : 0 < 10-2*p := by linarith
  have h₂ : 0 < 5-s := by linarith
  field_simp
  linarith [mul_nonneg hp (sub_nonneg.mpr hs)]

theorem six_leaf_bound (s : ℝ) (hs : s < 3) :
    4*(6/10+s/(10*(5-s))) < 6-s := by
  have h : 0 < 5-s := by linarith
  field_simp
  nlinarith [mul_pos (show 0 < 3-s by linarith) (show 0 < 6-s by linarith)]

theorem stationary_exclusion (x l a : ℝ)
    (hx : 0 ≤ x) (hl : a < l) (h : l*x ≤ a*x) : x = 0 := by
  by_contra hn
  exact (not_lt.mpr h) (mul_lt_mul_of_pos_right hl (lt_of_le_of_ne hx (Ne.symm hn)))

theorem total_price (p t a b : ℝ) (h₁ : a ≤ t) (h₂ : b ≤ t)
    (hs : (5-a)+(5-b)+(5-t) ≤ p) : 5-p/3 ≤ t := by linarith

theorem price_ratio (p s : ℝ) (hs : s ≤ 3) (hp : s ≤ p) (hp' : p ≤ 12) :
    2*s*(5-s/3) ≤ 2*p*(5-p/3) := by
  linarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 15-p-s by linarith)]

theorem limiting_moments :
    (2:ℝ)*3*(5-3/3)/(6-2) = 6 ∧ (2:ℝ)*3*(5-3/3)/(3-2) = 24 := by norm_num

theorem equator_identity (s x y : ℝ) (hs : s^2 = 2) (hy : y^2 = 1+x) :
    (s+x/s-s*y)*s = (y-1)^2 := by
  have h : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  rw [sub_mul, add_mul, div_mul_cancel₀ _ h]
  nlinarith [congrArg (fun x : ℝ => x*y) hs]

theorem barrier_constant (s : ℝ) (hs : s^2 = 2) (hp : 0 < s) :
    3/25 < 1/(s*(1+s)^2) := by
  rw [lt_div_iff₀ (by positivity : 0 < s*(1+s)^2)]
  have hu : s < 13/9 := by nlinarith
  linarith [show s^3 = 2*s by nlinarith [congrArg (fun x : ℝ => x*s) hs]]

theorem equator_price (a b c : ℝ) (h : a^2+b^2+c^2 = 1) :
    (3/25)*a^2+(3/25)*b^2+(3/25)*c^2 = 3/25 := by linarith

theorem sign_variance (p q : ℝ) :
    4*p*q ≤ 4*min p q*(p+q) := by
  cases min_choice p q with
  | inl h => rw [h]; nlinarith [sq_nonneg p]
  | inr h => rw [h]; nlinarith [sq_nonneg q]

end UnifiedTheory.Audit.WilsonParallelLinkBounds
