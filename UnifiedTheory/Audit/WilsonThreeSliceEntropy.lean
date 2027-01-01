/-
  Finite accounting for the three-slice information argument.
  Conditional information identities and Wilson inputs are in
  WILSON_THREE_SLICE_ENTROPY.md and WILSON_THREE_SLICE_LOOPS.md.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonThreeSliceEntropy
open Finset

theorem score_forms (a b d l k : ℝ) :
    a+k*b-(l+k)*d = a-l*d-k*(d-b) := by ring

theorem defect_ceiling {a d r m l k : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ 1) (hk : 1-l ≤ k)
    (had : a ≤ d) (hr : 0 ≤ r) (hm : a-r ≤ m) :
    a-l*d-k*r ≤ (1-l)*m := by
  linarith [mul_le_mul_of_nonneg_left had hl, mul_le_mul_of_nonneg_right hk hr,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu)]

theorem single_boundary {a b c : ℝ}
    (ha : a ≤ c) (hb : b ≤ c) : a + b ≤ 2*c := by linarith

theorem pair_charge {l t k a b c r u v : ℝ}
    (ho : a ≤ l*(a+b)+u) (he : b ≤ t*(b+c)+k*r+v) :
    (1-l-t)*(a+b) ≤ t*(c-a)+k*r+(u+v) := by
  linarith

theorem ordered_sum (m : ℕ) (a b r : ℕ → ℝ) (l t k u v : ℝ)
    (ho : ∀ i < m, a i ≤ l*(a i+b i)+u)
    (he : ∀ i < m, b i ≤ t*(b i+a (i+1))+k*r i+v) :
    (1-l-t)*(∑ i ∈ range m, (a i+b i)) ≤
      t*(a m-a 0)+k*(∑ i ∈ range m, r i)+(m:ℝ)*(u+v) := by
  have h := sum_le_sum (s := range m) (fun i hi =>
    pair_charge (ho i (mem_range.mp hi)) (he i (mem_range.mp hi)))
  simp only [sum_add_distrib, ← mul_sum, sum_range_sub, sum_const, card_range,
    nsmul_eq_mul] at h
  simpa only [sum_add_distrib, mul_add] using h

theorem close_ring {l t k x y u a b h r e : ℝ}
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hs : l+t < 1) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hb : b ≤ h) (hh : 0 ≤ h)
    (hx : x ≤ h+u+b) (hr : r ≤ x-y)
    (hc : (1-l-t)*u ≤ t*(b-a)+k*r+e) :
    (1-l-t)*x ≤ k*(x-y)+2*h+e := by
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-l-t by linarith)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-l by linarith)
  linarith [mul_le_mul_of_nonneg_left hr hk, mul_nonneg ht ha,
    mul_nonneg hl hh, mul_nonneg ht hh]

theorem half_step {x y l t k q err : ℝ}
    (hk : 0 < k) (hq : k*(1-q)=1-l-t)
    (hc : (1-l-t)*x ≤ k*(x-y)+k*err) : y ≤ q*x+err := by
  apply le_of_mul_le_mul_left _ hk
  linarith [congrArg (fun z : ℝ => z*x) hq]

theorem rate_range {l t k : ℝ} (hl : 0 < l) (hs : l+t < 1)
    (hk : 1-t ≤ k) :
    0 < 1-(1-l-t)/k ∧ 1-(1-l-t)/k < 1 := by
  have hp : 0 < k := by linarith
  have h1 : (1-l-t)/k < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have h2 : 0 < (1-l-t)/k := div_pos (by linarith) hp
  constructor <;> linarith

theorem all_half_steps (x : ℕ → ℝ) {q b h : ℝ}
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hx : x 0 ≤ b)
    (step : ∀ i, x (i+1) ≤ q*x i+(1-q)*h) (m : ℕ) :
    x m ≤ q^m*b+h := by
  induction m with
  | zero => rw [pow_zero, one_mul]; linarith
  | succ i ih =>
    rw [pow_succ]
    linarith [step i, mul_le_mul_of_nonneg_left ih hq]

theorem adding_one_input {x y a k : ℝ} (hk : 1 ≤ k)
    (hy : 0 ≤ y) (h : x-y ≤ a) : x-k*y ≤ a := by
  linarith [mul_le_mul_of_nonneg_right hk hy]

theorem adding_other_input {x y a k l : ℝ} (hl : 0 ≤ l)
    (hk : 0 ≤ k) (hy : 0 ≤ y) (h : x-y ≤ a) :
    k*x-(k+l)*y ≤ k*a := by
  linarith [mul_le_mul_of_nonneg_left h hk, mul_nonneg hl hy]

theorem forgetting_condition {a b d l k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    -(a+k*b-(l+k)*d) ≤ (l+k)*d := by
  linarith [mul_nonneg hk hb]

theorem three_replacements {a b d l k : ℝ}
    (h : a ≤ b+d+k*d+(l+k)*d) :
    a ≤ b+(1+l+2*k)*d := by linarith

theorem convex_increment {j m x y r : ℝ}
    (hm : 0 < m) (h : m*x ≤ j*y) (hr : y ≤ r) (hj : 0 ≤ j) :
    x ≤ j*r/m := by
  apply (le_div_iff₀ hm).mpr
  linarith [mul_le_mul_of_nonneg_left hr hj]

theorem gaussian_threshold {w k l : ℝ} (h : l+k > 0)
    (hd : (1-(1/(l+k)))*(1-k/(l+k)) ≥ k*w/(l+k)^2) :
    k*w ≤ l*(l+k-1) := by
  have hn : l+k ≠ 0 := ne_of_gt h
  field_simp at hd
  linarith

theorem gaussian_input {w : ℝ} (hw : w < 1/2) :
    (1/(2*(1-2*w)))*w = (1/2:ℝ)*(1/2+1/(2*(1-2*w))-1) := by
  have h : 0 < 1-2*w := by linarith
  field_simp
  ring

theorem gaussian_rate (w : ℝ) :
    1-(1-w-1/2)*(2*(1-2*w)) = 4*w*(1-w) := by ring

theorem gaussian_clock (t : ℝ) :
    4*(t^2/(1+t^2))*(1-t^2/(1+t^2)) = (2*t/(1+t^2))^2 := by
  have h : 0 < 1+t^2 := by positivity
  field_simp
  ring

end UnifiedTheory.Audit.WilsonThreeSliceEntropy
