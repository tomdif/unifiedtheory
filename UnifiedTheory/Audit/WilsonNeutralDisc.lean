/-
Scalar steps in WILSON_NEUTRAL_DISC.md and WILSON_INTEGER_DISC.md.
This file leaves the transfer representations, complex analytic estimates,
real power estimates and volume propagation to the mathematical proofs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonNeutralDisc

theorem sample_derivative (f d u v : ℝ) (hu : 0 < u)
    (h₁ : 0 ≤ f + d*u + v) (h₂ : 0 ≤ f - d*u + v) :
    |d| ≤ (f+v)/u := by
  rw [abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ hu]
    linarith
  · rw [le_div_iff₀ hu]
    linarith

theorem anchor_decay (σ c D v E w : ℝ)
    (hc : c ≤ σ + E) (hd : |D| ≤ w)
    (h : w*|v| + 8*v^2 + E ≤ σ/524288) :
    c + D*v + 8*v^2 ≤ σ*(1+1/524288) := by
  have k : D*v ≤ w*|v| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  linarith

theorem grid_cost (R n t : ℝ) (hn : 1 ≤ |n|)
    (ht : |t| ≤ 1/2) (h : R ≤ 1) :
    |t| * R ≤ |t-n| := by
  have s : |n| ≤ |t| + |t-n| := by
    have k' := abs_sub t (t-n)
    rw [sub_sub_cancel] at k'
    exact k'
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg t)]

theorem radius_ratio (b r : ℝ) (hb : 0 ≤ b)
    (hr : b < r/8) : b/(r-b) ≤ 1/7 := by
  rw [div_le_iff₀ (show 0 < r-b by linarith)]
  linarith

theorem half_plane_image (x y m : ℝ) :
    (m+1) * ((m+1) * ((m+x)*x + y^2))
      - (m+1)^2*(x^2+y^2) = (m+1)^2 * m*x := by ring

theorem mass_budget (t d d' η u v w P : ℝ)
    (hd : t-d' ≤ u) (hd' : d'-d ≤ v)
    (hl : d - w - η ≤ P) :
    t - (u+v+w+η) ≤ P := by linarith

theorem disc_loss :
    (1:ℝ)/2^22 + 1/2^20 + 1/2^20 + 1/2^156 + 4*2^135/2^156 <
      5/2^20 := by norm_num

theorem log_cost (x y : ℝ) (hx : x ≤ 7/10)
    (hy : y ≤ 1/2^19) :
    1601*x/(2*2^34)+5/2^20*(227*x)+y/2 < 8/10000 := by linarith

theorem pair_to_tail {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (c v d J : ℝ) (hd : 0 < d) (hv : 0 ≤ v)
    (hx : ∀ i, 0 ≤ x i) (h₁ : d^2 ≤ c)
    (h₂ : ∀ i, c * (x i)^2 ≤ v^2)
    (hj : ∑ i, x i ≤ J) :
    ∑ i, (x i)^2 ≤ J*v/d := by
  have each : ∀ i, d*x i ≤ v := by
    intro i
    have a := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x i))
    by_contra! failed
    linarith [h₂ i, mul_pos (sub_pos.mpr failed)
      (show 0 < d*x i + v by linarith)]
  rw [le_div_iff₀ hd, sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hj hv)
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    linarith [mul_le_mul_of_nonneg_left (each i) (hx i)]

theorem rounded_deficit (p p' z x y c H a u e : ℝ)
    (hp : p ≤ p') (hp' : p' - c ≤ H)
    (hc : c ≤ x + u) (hx : x-y ≤ 3*a*e/8)
    (hz : z ≤ 4*p) (hu : 8*u ≤ a*e) :
    z - 4*y ≤ 4*H + 2*a*e := by linarith

theorem rank_variance (x y z : ℝ) :
    (3-x-y-z)^2/12 ≤ 1+x^2+y^2+z^2-(1+x+y+z)^2/4 := by
  linarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

theorem tail_deficit (a w d g t f : ℝ) (ha : 1 ≤ a)
    (hd : g*t ≤ d) (ht : 0 ≤ g*t)
    (h : a*(a-1)*d^2/24 - a*w*t^2 ≤ f) :
    (a*(a-1)*g^2/24-a*w)*t^2 ≤ f := by
  have x : (g*t)^2 ≤ d^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left x
    (show 0 ≤ a*(a-1) from mul_nonneg (by linarith) (by linarith))]

theorem tail_step (c E h t : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (h₁ : c*t^2 ≤ E) (h₂ : E < c*h^2) : t < h := by
  have k : t^2 < h^2 := lt_of_mul_lt_mul_left (h₁.trans_lt h₂) hc.le
  nlinarith

theorem numeric_steps (t : ℝ)
    (h₁ : 1396283/10^8*t^2 ≤ 71070871292532/10^20)
    (h₂ : t ≤ 8/1000 → 1493165/10^8*t^2 ≤ 8524977583/10^20)
    (h₃ : t ≤ 8/10^5 → 1283748/10^8*t^2 ≤ 19979069/10^20)
    (h₄ : t ≤ 4/10^6 → 857274/10^8*t^2 ≤ 1185482/10^20)
    (h₅ : t ≤ 12/10^7 → 668256/10^8*t^2 ≤ 423763/10^20) :
    t < 85/10^8 := by
  have a : t < 8/1000 := tail_step _ _ _ _ (by norm_num) (by norm_num) h₁ (by norm_num)
  have b : t < 8/10^5 := tail_step _ _ _ _ (by norm_num) (by norm_num) (h₂ a.le) (by norm_num)
  have c : t < 4/10^6 := tail_step _ _ _ _ (by norm_num) (by norm_num) (h₃ b.le) (by norm_num)
  have d : t < 12/10^7 := tail_step _ _ _ _ (by norm_num) (by norm_num) (h₄ c.le) (by norm_num)
  exact tail_step _ _ _ _ (by norm_num) (by norm_num) (h₅ d.le) (by norm_num)

theorem star_order (p u v w : ℝ)
    (h₁ : p-u-v+w ≤ p+u-v-w) (h₂ : p-3*u+3*v-w ≤ p-u-v+w)
    (h₃ : 0 ≤ p-3*u+3*v-w) :
    w ≤ u ∧ v ≤ u ∧ 2*u-p ≤ v := by
  constructor
  · linarith
  constructor <;> linarith

theorem magnetic_branch (p u v w z t e : ℝ) (hp : p ≤ 1+e/4)
    (h₁ : 0 ≤ p-u-v+w) (h₂ : 0 ≤ p-3*u+3*v-w)
    (h₃ : 3-t ≤ 2*u+v) (h₄ : z ≤ p+7*(p+u-v-w)) (he : 0 ≤ e) :
    z-1 ≤ 7*t+8*e := by linarith

theorem ordinary_branch (p u v w t e : ℝ) (hp : p ≤ 1+e/4)
    (hw : w ≤ u) (hv : v ≤ u) (hu : u ≤ (1+e/3)*t)
    (ht : t ≤ 1) (he : 0 ≤ e) :
    p+3*u+3*v+w-1 ≤ 7*t+8*e := by
  linarith [mul_le_mul_of_nonneg_right ht he]

theorem final_margin (z t e : ℝ) (ht : t < 85/10^8) (he : e ≤ 1/10^10)
    (hz : z-1 ≤ 7*t+8*e) : z-1 < 6/10^6 := by linarith

theorem purity_margin (h : ℝ) (hh : 0 ≤ h) (hu : h ≤ 495/10^5) :
    99/100 < 1/(1+h)^2 := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem rate_margin (n L : ℝ) (hn : 0 < n) (hL : 0 < L)
    (hu : n ≤ 911*L/1000) : (86/100)/L < (785/1000)/n := by
  rw [div_lt_div_iff₀ hL hn]
  linarith

end UnifiedTheory.Audit.WilsonNeutralDisc
