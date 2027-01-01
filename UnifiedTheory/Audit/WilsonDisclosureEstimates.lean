/-
  Scalar checks for exact coupling, a local information estimate and transfer of a patch inequality.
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
namespace UnifiedTheory.Audit.WilsonDisclosureEstimates
open Finset
open scoped RealInnerProductSpace

theorem meet_missing (d m t : ℝ) (h : 1-m ≤ t) (ht : t ≤ d+d) :
    1-m ≤ 2*d := by linarith

theorem balanced_lower (r s a b c d : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hm : r-s ≤ d)
    (h1 : s^2 ≤ a) (h2 : a-b ≤ d) (h3 : b-c ≤ 2*d) :
    r^2 - 5*d ≤ c := by
  have h : (r-s)*(r+s) ≤ 2*d := by
    calc
      _ ≤ d*(r+s) := mul_le_mul_of_nonneg_right hm (by linarith)
      _ ≤ 2*d := by nlinarith [mul_le_mul_of_nonneg_left (show r+s ≤ 2 by linarith) hd]
  nlinarith

theorem residual_drops (r t u d j : ℝ) (hj : 1 ≤ j)
    (hl : r^2 - 5*d ≤ t) (hd : d ≤ 1/(100*(j+1)^2)) (hu : u = r - t) :
    u ≤ r - r^2 + 1/(20*j^2) := by
  have hp : 0 < j := by linarith
  have hk : 5*d ≤ 1/(20*j^2) := by
    calc
      _ ≤ 5*(1/(100*(j+1)^2)) := by linarith
      _ = 1/(20*(j+1)^2) := by field_simp; ring
      _ ≤ 1/(20*j^2) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

theorem early_step (j r u : ℝ) (hj : 1 ≤ j) (ht : j ≤ 3)
    (hu : u ≤ r - r^2 + 1/(20*j^2)) : u ≤ 2/(j+1) := by
  have hp : 0 < j := by linarith
  have h : 1/(20*j^2) ≤ 1/20 := by
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hv : (1:ℝ)/2 ≤ 2/(j+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  nlinarith [sq_nonneg (r-1/2)]

theorem late_step (j r u : ℝ) (hj : 4 ≤ j) (hr : r ≤ 2/j)
    (hu : u ≤ r - r^2 + 1/(20*j^2)) : u ≤ 2/(j+1) := by
  have hp : 0 < j := by linarith
  have hhalf : 2/j ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith
  calc
    u ≤ 2/j - (2/j)^2 + 1/(20*j^2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1-2/j-r by linarith)]
    _ ≤ 2/(j+1) := by
      field_simp
      nlinarith

theorem residual_bound (r : ℕ → ℝ) (h : r 1 ≤ 1)
    (step : ∀ j : ℕ, 1 ≤ j → r (j+1) ≤ r j - (r j)^2 + 1/(20*(j:ℝ)^2)) :
    ∀ n : ℕ, 1 ≤ n → r n ≤ 2/(n:ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num; linarith
  | succ j hj ih =>
    push_cast
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    by_cases h3 : j ≤ 3
    · exact early_step j (r j) (r (j+1)) hj' (by exact_mod_cast h3) (step j hj)
    · have h4 : 4 ≤ j := Nat.le_of_lt_succ (Nat.succ_lt_succ (lt_of_not_ge h3))
      exact late_step j (r j) (r (j+1)) (by exact_mod_cast h4) ih (step j hj)

theorem charge_of_selected (p k j t : ℝ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (ht : t ≤ p) : t ≤ j*(j+1)*k*(p/(j*(j+1)*k)) := by
  have hpj : 0 < j := by linarith
  have hpk : 0 < k := by linarith
  rw [mul_div_cancel₀ _ (by positivity)]
  exact ht

theorem telescope_cost (a : ℕ → ℝ) (c : ℝ) (base : a 0 = 0)
    (step : ∀ n, a (n+1) ≤ a n + c) (j : ℕ) : a j ≤ j*c := by
  induction j with
  | zero => simp [base]
  | succ n ih =>
    push_cast
    nlinarith [step n]

theorem lift_cutoff (a b t : ℝ) (ht : 1 - a ≤ b) (hv : b < 1) (hu : t ≤ b) :
    0 < a ∧ t + (1-a) ≤ 2*b := by constructor <;> linarith

theorem site_retained : (51:ℝ)/100 < 65/100 - 15*(5/1000) := by norm_num

theorem copied_log (n k v c s x : ℝ) (hn : 0 < n) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hv : v ≤ 8*n)
    (h : n*x ≤ k*c*v + n*s) :
    x ≤ 8*k*c+s := by
  have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg hk hc)
  apply le_of_mul_le_mul_left _ hn
  nlinarith

theorem patch_loss (z e c f : ℝ) (h : z ≤ c*f)
    (he : f ≤ e) (hc : 0 ≤ c) : z ≤ c*e :=
  le_trans h (mul_le_mul_of_nonneg_left he hc)

theorem propagation_threshold : (62463:ℝ)/1000000 < 1/16 := by norm_num

theorem box_fit : (32+1/2:ℝ)*4+4 < 272/2 := by norm_num

theorem local_erosion : (1:ℝ)/2 + 16*(5/10000) < 60/100 := by norm_num

theorem zero_mass_ceiling :
    (16:ℝ)*(8/132)^2/(1-10/(12*8^2)) < 3/50 := by norm_num

theorem small_mass_ceiling :
    (16:ℝ)*(40/130^2+(7/200)^2)/(4*(98/10)/(62/10)^2*(1-10/(12*62^2))) < 3/50 := by
  norm_num

theorem linear_deficit (e : ℝ) (he : 1/4358 ≤ e) (hu : e ≤ 3/50) :
    (1/4358:ℝ)/400 ≤ e*(1/16-e) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 1/16-e by linarith)]

theorem bounded_witness :
    let s : ℝ := 1/2^16
    1/10^16 < s^2*(1-s^2)/4358/400 - 2^40*15*s^6/36 := by
  norm_num

end UnifiedTheory.Audit.WilsonDisclosureEstimates
