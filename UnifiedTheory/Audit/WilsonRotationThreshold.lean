import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Scalar steps of Wilson rotation-density and single-energy tests.
There are no assumptions asserting spectral regularity in this file, nor
any claim to prove the analytical rotation argument or its Wilson input.
-/

namespace UnifiedTheory.Audit.WilsonRotationThreshold

theorem divergence_numerator (r s : ℝ) :
    3 * (r^2+s^2) - 2*r^2 = (r^2+s^2)+2*s^2 := by ring

theorem division_cost (r s h : ℝ) (hd : h*(r^2+s^2)=1) :
    r^2*h^2 ≤ h := by
  have he := congrArg (fun v : ℝ => v*h) hd
  dsimp at he
  linarith [sq_nonneg (s*h)]

theorem divergence_remainder (r s h : ℝ) (hd : h*(r^2+s^2)=1) :
    3*h-2*r^2*h^2 = h+2*s^2*h^2 := by
  have he := congrArg (fun v : ℝ => v*h) hd
  dsimp at he
  linarith

theorem regulator_estimate (x y : ℝ) (h : x^2 ≤ 2*x*y) : x^2 ≤ 4*y^2 := by
  linarith [sq_nonneg (x-2*y)]

theorem regulator_finite (x y s : ℝ) (hx : x ≤ s)
    (hn : 0 ≤ x) (hy : 0 ≤ y) (h : s^2 ≤ 4*x*y) : x ≤ 4*y := by
  rcases eq_or_lt_of_le hn with he | hp
  · linarith
  · apply le_of_mul_le_mul_left _ hp
    linarith [mul_self_le_mul_self hn hx]

theorem sharp_tail (b v m x y : ℝ)
    (h : b*v+m+x^2 ≤ 2*x*y) : b*v+m+(x-y)^2 ≤ y^2 := by
  linarith

theorem tail_trace (b v m x y : ℝ)
    (hm : 0 ≤ m) (h : b*v+m+x^2 ≤ 2*x*y) :
    b*v ≤ y^2 := by
  linarith [sharp_tail b v m x y h, sq_nonneg (x-y)]

theorem sharp_radial (t m : ℝ) :
    (2*t-2)*m + m + (1-t)^2*m = t^2*m := by ring

theorem density_difference (a b d m k : ℝ) (hm : 0 ≤ m)
    (h : (a-b)^2 ≤ d^2) (hd : m*d^2 ≤ k) :
    m*(a-b)^2 ≤ k :=
  (mul_le_mul_of_nonneg_left h hm).trans hd

theorem shell_bound (a b s w e v : ℝ) (he : 0 ≤ e)
    (ha : a ≤ s*e) (hb : b ≤ s*v)
    (hn : 0 ≤ b) (hs : 0 ≤ s) (hw : w^2 ≤ a*b) :
    w^2 ≤ s^2*(e*v) := by
  have h₁ := mul_le_mul_of_nonneg_right ha hn
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg hs he)
  linarith

theorem zero_mixed (x y : ℝ) (h : x^2 ≤ 0*y) : x=0 := by
  by_contra he
  linarith [sq_pos_of_ne_zero he]

theorem twice_rotated (a b c : ℝ) (hc : 0 ≤ c)
    (h : a ≤ c*b) (k : b ≤ c*a) : a ≤ c^2*a := by
  linarith [mul_le_mul_of_nonneg_left k hc]

theorem compact_endpoint (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : c < 1) (h : a ≤ c*b) (k : b ≤ c*a) : a=0 := by
  have he : 0 < 1-c^2 := by
    linarith [mul_pos (sub_pos.mpr hd) (show 0 < 1+c by linarith)]
  by_contra hh
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hh)
  linarith [twice_rotated a b c hc h k, mul_pos he hp]

theorem weighted_endpoint (a b u v c d : ℝ)
    (hc : 0 ≤ c) (h : a ≤ c*b+u) (k : b ≤ d*a+v) :
    (1-c*d)*a ≤ u+c*v := by
  linarith [mul_le_mul_of_nonneg_left k hc]

theorem binomial_center (x : ℝ) : 4*x*(1-x) = 1-(2*x-1)^2 := by ring

theorem binomial_range (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ 4*x*(1-x) ∧ 4*x*(1-x) ≤ 1 := by
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hx) (sub_nonneg.mpr hu)
  · rw [binomial_center]
    linarith [sq_nonneg (2*x-1)]

theorem binomial_symmetry (x : ℝ) :
    (4*x*(1-x))^2 = (4*x-4*x^2)^2 := by ring

theorem binomial_tail (x d : ℝ) (hx : d^2 ≤ (x-1/2)^2) :
    4*x*(1-x) ≤ 1-4*d^2 := by linarith

theorem resolvent_weight (x a : ℝ) (h : a*(2*x-1)^2=1) :
    a = 1 + a*(4*x*(1-x)) := by linarith

theorem mixed_cutoff (p x a b c : ℝ) (h : a+b*x+c*x^2=p) :
    p-(a+b/2+c/4) = (x-1/2)*(b+c*(x+1/2)) := by linarith

end UnifiedTheory.Audit.WilsonRotationThreshold
