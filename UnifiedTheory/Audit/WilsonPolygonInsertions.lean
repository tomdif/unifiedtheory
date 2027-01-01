/-
Scalar checks for WILSON_POLYGON_INSERTIONS.
The geometric incidence argument and integer recurrence are supplied separately.
-/
import UnifiedTheory.Audit.WilsonChordWalks
import Mathlib.Tactic.IntervalCases

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonPolygonInsertions

theorem corners {n₂ n₃ T P C k t : ℕ} (h : 2*t ≤ 2*k)
    (ht : n₂+2*n₃ = T+P) (hc : 2*P+n₃ ≤ 2*C) :
    2*(n₂+t)+5*n₃ ≤ 2*(T+C+k) := by omega

theorem power_step {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    x^m - 1 ≤ m * x^m * (x-1) := by
  have h : 0 ≤ x := by linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    have le : x^m ≤ x^(m+1) := pow_le_pow_right₀ hx (by omega)
    have hs : (m:ℝ) * x^m * (x-1) ≤ m * x^(m+1) * (x-1) := by
      gcongr
      all_goals linarith
    have hb := mul_le_mul_of_nonneg_right le (show 0 ≤ x-1 by linarith)
    have hr : x^(m+1)-1 = x^m-1 + x^m*(x-1) := by rw [pow_succ]; ring
    linarith

theorem secant {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : m ≤ n) :
    n * (x^m - 1) ≤ m * (x^n - 1) := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have le : x^m ≤ x^n := pow_le_pow_right₀ hx hmn
    have hs : (m:ℝ) * x^m * (x-1) ≤ m * x^n * (x-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (by linarith)
    push_cast
    rw [pow_succ]
    linarith [power_step hx m]

theorem secant_sum {ι : Type*} (S : Finset ι) (c : ι → ℕ)
    (w : ι → ℝ) {x : ℝ} {n : ℕ} (hx : 1 ≤ x)
    (hc : ∀ i ∈ S, c i ≤ n) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (n:ℝ) * ((∑ i ∈ S, w i * x^(c i)) - ∑ i ∈ S, w i) ≤
      (∑ i ∈ S, w i * c i) * (x^n - 1) := by
  rw [← sum_sub_distrib, mul_sum, sum_mul]
  refine sum_le_sum ?_
  intro i hi
  have ht := mul_le_mul_of_nonneg_left (secant hx (hc i hi)) (hw i hi)
  linarith

theorem insertion {a b c d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    (hm : d*(a-b) ≤ c*q) {p r : ℝ} (hp : b ≤ p) (hr : c ≤ r) :
    a ≤ p + r * q / d := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  nlinarith

theorem incidence : 4*648 = 2592 ∧ 216*6 = 1296 := by decide

theorem root (k : ℕ) (hk : k ≤ 6) :
    (6-(k:ℝ))*1.122^k ≤ 6 := by
  interval_cases k <;> norm_num

theorem tail_cap (x : ℝ) (hl : x < 1) :
    x^2 / 2 + x/2 * (x^2/(2-x)) = x^2/(2-x) := by
  have hd : 0 < 2-x := by linarith
  field_simp
  ring

theorem sum_neutral :
    3993655609+2002994766+1837432294+
    627058+22604261+10083472+100438525 < 7968000000 := by decide

theorem sum_flux :
    217872930+702073230+193106268+
    627058+22604261+10083472+236947577 < 1384000000 := by decide

theorem sum_all :
    3993655609+2002994766+1837432294+
    217872930+702073230+193106268+
    627058+22604261+10083472+236947577 < 9220000000 := by decide

theorem slope :
    (2:ℝ)*(0.003045/3+0.003694)+0.000454+0.05/1.67219 < 0.14998 := by norm_num

theorem budget :
    (0.004811:ℝ)*0.191773+0.000477*0.039705+(0.14998-0.000477)*0.009019+
    0.014935*0.04667+(0.14998-0.014935)*0.005960+
    0.028394*0.012044+(0.14998-0.028394)*0.002065+
    0.14998*(0.00146+0.003352+0.007614+0.007968+(0.03070+0.000876)/1.67219)+
    3*(0.003045/3)^2+2*(0.003045/3)*0.003694+0.003694^2 < 0.01030 := by norm_num

end UnifiedTheory.Audit.WilsonPolygonInsertions
