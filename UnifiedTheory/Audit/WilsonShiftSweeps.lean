/-
  Finite algebra in WILSON_SHIFT_SWEEPS.md.
  No analytic Poincare estimate or positive physical rate is assumed to be verified here.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShiftSweeps
open Finset

theorem midpoint_clock (x s : ℝ) (h : 2*s=1+x) :
    4*s*(1-s)=1-x^2 := by
  rw [show s=(1+x)/2 by linarith]
  ring

theorem clock_cost {b s t : ℝ} (hs : 0 < s) (ht : s < 1)
    (h : 4*s*(1-s)*(1+t^2)=1) :
    b/(2*s*(1-s))=2*b+2*b*t^2 := by
  have h1 : 0 < 2*s*(1-s) := mul_pos (by positivity) (sub_pos.mpr ht)
  apply (div_eq_iff h1.ne').mpr
  linarith [congrArg (fun z : ℝ => z*b) h]

theorem profile_bound {a x : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    (a-x)^2 ≤ a^2-a*x := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr ha)]

theorem normal_pair {v m w : ℝ}
    (h : w=v+m) (k g : ℝ) (h₁ : v ≤ k*g) (h₂ : 2*m ≤ 30*k*g) :
    w ≤ 16*k*g := by
  linarith

theorem sum_cost {ι : Type*} (s : Finset ι) {v e : ι → ℝ} {k : ℝ}
    (h : ∀ i ∈ s, v i ≤ k*e i) :
    ∑ i ∈ s, v i ≤ k*∑ i ∈ s, e i := by
  rw [mul_sum]
  exact sum_le_sum h

theorem normalized_cost {v e k b x : ℝ} (hb : 0 < b) (hk : 0 < k) (hx : 0 < x)
    (h : v ≤ k*e) : (v/x)/(b*k) ≤ e/(b*x) := by
  field_simp
  linarith

theorem interval_to_log {x y a w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : a*w ≤ Real.log (x/y)) :
    a*w ≤ Real.log x-Real.log y := by
  rwa [Real.log_div hx.ne' hy.ne'] at h

theorem accumulate (n : ℕ) (v e : ℕ → ℝ) {k : ℝ}
    (h : ∀ i < n, k*e i ≤ v i-v (i+1)) :
    k*∑ i ∈ range n, e i ≤ v 0-v n := by
  rw [mul_sum, ← sum_range_sub' v n]
  exact sum_le_sum fun i hi => h i (mem_range.mp hi)

theorem bounded_dissipation {k v e t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (h : k*e ≤ v) : e/t ≤ v/(k*t) := by
  field_simp
  linarith

theorem correlation_cost {c t a : ℝ}
    (h : Real.exp (-(t*a)) ≤ c) :
    -Real.log c ≤ t*a := by
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hh
  linarith

theorem correlation_linear {c : ℝ} (hc : 0 < c) : 1-c ≤ -Real.log c := by
  linarith [Real.log_le_sub_one_of_pos hc]

theorem correlation_rate {x t e k n : ℝ} (ht : 0 < t)
    (hk : 0 ≤ k) (hn : 0 < n) (c : ℝ)
    (he : k*n*e ≤ x) (hc : -Real.log c ≤ t*e) :
    k*n*(-Real.log c)/t ≤ x := by
  apply (div_le_iff₀ ht).mpr
  linarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hk hn.le),
            mul_le_mul_of_nonneg_right he ht.le]

theorem survival_clock {k n p d b r : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hb : 0 < b) (hr : 0 < r)
    (h : n=p*d/2-1) :
    (k*b*n)/(r*d*b*p) = k/r*(1/2-1/(p*d)) := by
  rw [h]
  field_simp

theorem selective_sum {ι : Type*} (s : Finset ι) {a v : ι → ℝ}
    (hv : ∀ i ∈ s, 0 ≤ v i) (ha : ∀ i ∈ s, a i ≤ 1) :
    ∑ i ∈ s, a i*v i ≤ ∑ i ∈ s, v i := by
  apply sum_le_sum
  intro i hi
  exact mul_le_of_le_one_left (hv i hi) (ha i hi)

end UnifiedTheory.Audit.WilsonShiftSweeps
