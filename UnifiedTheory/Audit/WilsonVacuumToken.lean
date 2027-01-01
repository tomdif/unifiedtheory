/-
Finite steps in WILSON_VACUUM_TOKEN.md and WILSON_PRESCRIBED_BAND.md.
Real analyticity, the Wilson step and the transfer estimates are external hypotheses.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonVacuumToken

theorem gamma_margin : (8 / 7 : ℝ)^3 < (1 + 1 / 4)^2 := by norm_num

theorem trial_radius {h b r u : ℝ} (h0 : 0 < h) (hb : h/2 ≤ b)
    (hr : r ≤ 1/256) (hu : |u| ≤ 16*h*r) :
    |u|/b ≤ 1/8 := by
  rw [div_le_iff₀ (show 0 < b by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hr h0.le]

theorem token_real {V m j u v x y : ℝ} (hm : 0 ≤ m)
    (hj : 0 ≤ j) (hm' : m ≤ 4*V) (hj' : j ≤ 4*V)
    (hu : u ≤ 15/4) (hw : v ≤ 3/2) (hx : x ≤ 32^2) (hy : y ≤ 64)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    m*(u*x + v*y) + 3/2*j*(x+y) ≤ 22272*V := by
  have ha : u*x + v*y ≤ 3936 := by
    nlinarith [mul_le_mul_of_nonneg_right hu hx', mul_le_mul_of_nonneg_right hw hy']
  have hb : x+y ≤ 1088 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left ha hm, mul_le_mul_of_nonneg_left hb hj]

theorem telescope_flat {n : ℕ} (v k g : ℕ → ℝ)
    (step : ∀ i < n, v i = v (i+1) + k i - g i) :
    v 0 = v n + ∑ i ∈ range n, (k i - g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => step i (by omega)), step n (by omega)]
    ring

theorem three_pressures {a b c x y z e t : ℝ}
    (ha : a ≤ x) (hb : y - e ≤ b) (hc : c ≤ z)
    (ht : x+z-2*y ≤ t) :
    a+c-2*b ≤ t+2*e := by linarith

theorem paired_moment {V h A r u : ℝ}
    (hV : 0 < V) (hh : 0 < h) (hr : 1 + h^2*V*u ≤ r)
    (ha : r ≤ A) : u ≤ (A-1) / (h^2*V) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem short_slab {ι : Type*} (s : Finset ι) (f : ι → ℝ) {m u : ℝ}
    (hu : ∑ i ∈ s, f i ^ 2 ≤ m * u) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ)*m*u := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hu (by positivity))

end UnifiedTheory.Audit.WilsonVacuumToken
