/-
  The neighbor update estimate, dual bound on a finite sequence of updates,
  and scalar inequalities for coding exterior information.
  Hilbert space identities, Wilson estimates and ordered limits are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonTailChecks

theorem projection_residual (v w k r e : ℝ)
    (hv : 0 < v) (hw : 0 ≤ w) (hu : w ≤ v) (he : 0 ≤ e)
    (hC : w^2 ≤ v*k) (hA : w ≤ r^2*v+e) :
    w-k ≤ r^2*(v-w)+e := by
  apply le_of_mul_le_mul_left _ hv
  have ha := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hu)
  nlinarith [mul_nonneg he hw]

theorem norm_triangle (r s d z : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : z^2 ≤ r^2*s^2 + d^2) :
    z ≤ r*s+d := by
  have h1 : 0 ≤ r*s+d := by positivity
  have h2 : z^2 ≤ (r*s+d)^2 := by nlinarith [mul_nonneg (mul_nonneg hr hs) hd]
  nlinarith

theorem transport (s a b r d w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hr : 0 < r) (hd : 0 ≤ d)
    (h : s^2 ≤ s*b + w*a) (hp : w^2 ≤ r^2*s^2+d^2) :
    s ≤ b+r*a+d/r := by
  have t := norm_triangle r s d w hr.le hs hd hp
  have hdr : 0 ≤ d/r := by positivity
  by_cases h1 : s ≤ r*a
  · linarith
  have h2 : 0 < s := by nlinarith
  have h3 : d*a ≤ s*(d/r) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h1) hd]
  apply le_of_mul_le_mul_left _ h2
  nlinarith [mul_le_mul_of_nonneg_right t ha]

theorem negative_mixed (x y t r e : ℝ) (hy : 0 ≤ y)
    (h : t ≤ y+r*x+e) :
    -(r*x+e)*y ≤ y^2-y*t := by nlinarith [mul_le_mul_of_nonneg_left h hy]

theorem path_row (m r : ℝ) (hm : 2 ≤ m) (hr : 0 < r) (h : r < 1/2) :
    0 ≤ (1-1/m)+2*(r/m) ∧ (1-1/m)+2*(r/m) < 1 := by
  have hm' : 0 < m := by linarith
  constructor <;> field_simp <;> linarith

theorem dual_step (w w' cost err m : ℝ) (hm : 0 < m)
    (h : m*w' ≤ m*w-cost+err) :
    cost/m ≤ w-w'+err/m := by
  field_simp
  linarith

theorem dual_sum (w cost err : ℕ → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, m*w (i+1) ≤ m*w i-cost i+err i) (T : ℕ) :
    (∑ i ∈ range T, cost i/m) ≤ w 0 + ∑ i ∈ range T, err i/m := by
  have hh : ∀ n, (∑ i ∈ range n, cost i/m) ≤
      w 0 - w n + ∑ i ∈ range n, err i/m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith [dual_step (w n) (w (n+1)) (cost n) (err n) m hm (h n)]
  linarith [hh T, hw T]

theorem line_off_origin (r rho : ℝ) (h : r = rho*(1+r^2)) (n : ℕ) :
    r^(n+1) = rho*(r^n+r^(n+2)) := by
  have he := congrArg (fun x : ℝ => r^n*x) h
  dsimp only at he
  rw [pow_succ, pow_add]
  linarith

theorem line_origin (r rho : ℝ) (h : r = rho*(1+r^2)) :
    (1-2*rho*r)^2 = 1-4*rho^2 := by
  nlinarith [congrArg (fun x : ℝ => rho*x) h]

theorem sharp_binary (t : ℝ) (h : 0 < t) (hu : t < 1) :
    0 < t/(1+t^2) ∧ t/(1+t^2) < 1/2 ∧ t = t/(1+t^2)*(1+t^2) := by
  have hs : 0 < 1+t^2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  · field_simp

theorem price_at_two_fifths : (1:ℝ)/2 = (2/5)*(1+((1:ℝ)/2)^2) ∧
    1-((2:ℝ)/5)^2=21/25 := by norm_num

theorem fibonacci_cuts (a b : ℕ) (h : a < b) :
    a < b ∧ a+b-a = b ∧ a+b-b = a := by
  exact ⟨h, Nat.add_sub_cancel_left a b, Nat.add_sub_cancel a b⟩

theorem binary_cost (p f : ℝ) :
    p*(1-p) ≤ p*(1-f)^2+(1-p)*f^2 := by
  nlinarith [sq_nonneg (p-f)]

theorem separated_exponent : (4:ℝ) < 5*(31/32:ℝ)^4 := by norm_num

theorem score_absorption (x t C : ℝ) :
    C*t*x ≤ x^2/4+C^2*t^2 := by nlinarith [sq_nonneg (x-2*C*t)]

theorem prediction_cost (I v a C M k : ℝ) (ha : 0 < a)
    (hv : 0 ≤ v) (hc : C*a ≤ 1/4)
    (h : a*v ≤ I+C*a^2*v+a*(v/4+C^2*k^2*M)) :
    v ≤ 2*I/a + 2*C^2*k^2*M := by
  apply le_of_mul_le_mul_left _ ha
  have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg ha.le hv)
  rw [mul_add, mul_div_cancel₀ _ ha.ne']
  linarith

theorem cell_balance (D r : ℝ) (hd : 0 < D) (p : ℕ)
    (hr : r = D^(2*p+4)) : D^4/r = 1/D^(2*p) := by
  rw [hr,pow_add]
  field_simp

end UnifiedTheory.Audit.WilsonTailChecks

