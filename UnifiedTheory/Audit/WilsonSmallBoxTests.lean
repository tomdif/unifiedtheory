/-
  Logarithmic costs, exponents retained through a chain of windows, and
  their limiting consequence. Inputs from the sampled field are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSmallBoxTests

open Filter Real
open scoped Topology

theorem exponent_slack (t : ℝ) (ht : 1 ≤ t) :
    (t⁻¹ / (1+t⁻¹))^2 ≥ 1/(4*t^2) := by
  have h : 0 < t := by linarith
  have hx : 1/(2*t) ≤ t⁻¹/(1+t⁻¹) := by
    field_simp
    linarith
  have hp : 0 < 1/(2*t) := by positivity
  rw [show 4*t^2 = (2*t)^2 by ring, ← one_pow 2, ← div_pow]
  nlinarith

theorem step_slack (b : ℝ) (hb : 2 ≤ b) :
    (1/(b^202 : ℝ))/2 ≥ 1/b^204 := by
  have hp : 0 < b := by linarith
  rw [show (204 : ℕ) = 202+2 from rfl, pow_add]
  field_simp
  nlinarith

theorem one_change (U V c : ℝ) (h : |U - c| ≤ 2)
    (k : |V - c| ≤ 2) :
    |U - V| ≤ 2*(|U-c|/2)+2*(|V-c|/2) ∧ |U-c|/2 ≤ 1 ∧ |V-c|/2 ≤ 1 := by
  refine ⟨?_, by linarith, by linarith⟩
  linarith [abs_sub_le U c V, abs_sub_comm c V]

theorem finite_cost (y c a : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i ≤ 1) (h : ∀ i, y i ≤ c i + a i * y (i+1)) (n : ℕ) :
    y 0 ≤ (∑ i ∈ Finset.range n, c i) + (∏ i ∈ Finset.range n, a i) * y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h0 : 0 ≤ ∏ i ∈ Finset.range n, a i :=
      Finset.prod_nonneg fun i _ => ha i
    have h1 : (∏ i ∈ Finset.range n, a i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => ha i) (fun i _ => ha' i)
    linarith [mul_le_mul_of_nonneg_left (h n) h0,
      mul_le_mul_of_nonneg_right h1 (hc n)]

theorem retained (a x : ℕ → ℝ) (b : ℝ)
    (h : ∀ i, Real.exp (b*(x i - x (i+1))) ≤ a i) (n : ℕ) :
    Real.exp (b*(x 0 - x n)) ≤ ∏ i ∈ Finset.range n, a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, show b*(x 0 - x (n+1)) =
      b*(x 0 - x n)+b*(x n - x (n+1)) by ring, Real.exp_add]
    exact mul_le_mul ih (h n) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ih)

theorem log_ratio_step (x y t : ℝ) (h : x + 1000*t ≤ y) :
    Real.exp ((204/1000)*(x-y)) ≤ Real.exp (-204*t) :=
  Real.exp_le_exp.mpr (by linarith)

theorem final_discount (u q x y a b c : ℝ)
    (h0 : 0 ≤ x) (h1 : 0 ≤ b) (hc : 0 ≤ c)
    (hq : Real.exp (b*(x-y)) ≤ q)
    (hu : u ≤ -c*Real.exp (a*y)) :
    q*u ≤ -c*Real.exp ((a-b)*y) := by
  have hp : 0 ≤ q := (Real.exp_pos _).le.trans hq
  have hs : Real.exp (-b*y) ≤ q :=
    (Real.exp_le_exp.mpr (by nlinarith : -b*y ≤ b*(x-y))).trans hq
  calc
    _ ≤ q*(-c*Real.exp (a*y)) := mul_le_mul_of_nonneg_left hu hp
    _ ≤ Real.exp (-b*y)*(-c*Real.exp (a*y)) :=
      mul_le_mul_of_nonpos_right hs (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.exp_pos _).le)
    _ = _ := by
      rw [show (a-b)*y = -b*y+a*y by ring, Real.exp_add]
      ring

theorem retained_power : 0 < (1/2:ℝ)-204/1000 ∧ (1/2:ℝ)-204/1000 = 37/125 :=
  by norm_num

theorem vanish (D C c a k : ℝ) (ha : 0 < a) (hc : 0 < c) (hD : 0 ≤ D)
    (h : ∀ᶠ x : ℝ in atTop, D ≤ Real.exp (C*x^k-c*Real.exp (a*x))) : D = 0 := by
  by_contra hne
  have hp := lt_of_le_of_ne hD (Ne.symm hne)
  have hl : Tendsto (fun x : ℝ => Real.log D * Real.exp (-a*x)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).const_mul
      (Real.log D)
  have hr : Tendsto (fun x : ℝ => C*(x^k * Real.exp (-a*x))-c) atTop (𝓝 (-c)) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k a ha).const_mul C).sub_const c
  have hle : (0:ℝ) ≤ -c := by
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [h] with x hx
    have hh := mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hp).mpr hx)
      (Real.exp_pos (-a*x)).le
    have he : Real.exp (a*x)*Real.exp (-a*x) = 1 := by
      rw [← Real.exp_add, show a*x+ -a*x = 0 by ring, Real.exp_zero]
    linarith [congrArg (fun t : ℝ => t*c) he]
  linarith

end UnifiedTheory.Audit.WilsonSmallBoxTests
