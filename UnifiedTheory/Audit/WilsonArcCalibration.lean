/-
Finite inferences in WILSON_ARC_CALIBRATION.md and WILSON_FILTER_CALIBRATION.md.
The Wilson estimates, conditional kernels and spectral passage are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonArcCalibration

theorem separated_projection (c u v f g r s : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : |c| ≤ u*v) (h₂ : u ≤ r*f) (h₃ : v ≤ s*g) :
    |c| ≤ r*s*(f*g) := by
  have a := mul_le_mul h₂ h₃ hv (hu.trans h₂)
  linarith

theorem powers (h : ℕ → ℝ) (D N : ℕ) (hd : h D ≤ 1/2)
    (h₀ : h 0 ≤ 1) (hn : ∀ i, 0 ≤ h i)
    (hcomp : ∀ i, i+D ≤ N → h (i+D) ≤ h i * h D)
    (k : ℕ) (hk : k*D ≤ N) : h (k*D) ≤ (1/2:ℝ)^k := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [Nat.succ_mul] at hk ⊢
    rw [pow_succ]
    exact (hcomp _ hk).trans (mul_le_mul (ih ((Nat.le_add_right _ _).trans hk))
      hd (hn _) (by positivity))

theorem path_cost (r : ℝ) (n : ℕ) (hr : 0 ≤ r)
    (a : ℝ) (ha : a ≤ r) :
    a*r^n ≤ r^(n+1) := by
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hr _)

theorem oscillation (a b s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (h₁ : b ≤ s*a) (h₂ : t^2*a ≤ s*b) : t ≤ s := by
  have h : t^2 ≤ s^2 := by
    apply le_of_mul_le_mul_right _ ha
    linarith [mul_le_mul_of_nonneg_left h₁ hs]
  nlinarith

theorem high_signal (c A R D v q : ℝ)
    (hr : 0 < R) (hv : c ≤ v)
    (h : 2*A*D ≤ c*R) (hq : v - A*D/(2*R) ≤ q) :
    3*v/4 ≤ q := by
  have k : A*D/(2*R) ≤ c/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem short_exclusion (mass z u v t : ℝ)
    (hu : 0 ≤ u) (hz : mass ≤ u*z)
    (h : z ≤ 2*v*t) : mass ≤ 2*v*(t*u) := by
  linarith [mul_le_mul_of_nonneg_left h hu]

theorem score (c v t : ℝ) (h : |c| ≤ t*(6*v)*(6*v)) :
    c ≤ 36*v^2*t := by linarith [le_abs_self c]

theorem response (A n V b r : ℝ) (ha : 0 ≤ A)
    (h : A ≤ 6*n*V*b*r) :
    A^2 ≤ 36*n^2*V^2*b^2*r^2 := by
  have k := mul_le_mul h h ha (ha.trans h)
  linarith

theorem cosine_margin (x y : ℝ)
    (hy : 1-x/8 ≤ y) : 1-x/4 ≤ y^2 := by
  nlinarith [sq_nonneg (1-y)]

theorem transfer_margin (D n x t : ℝ) (hd : 0 < D) (hn : 0 < n)
    (h : t*n + 301*D/100 ≤ D*x) :
    t/D ≤ (x-301/100)/n := by
  rw [div_le_div_iff₀ hd hn]
  linarith

theorem filter_window (x a : ℝ)
    (h : x*(1-x) ≤ a*(1-a)) :
    x ≤ a ∨ 1-a ≤ x := by
  by_contra! e
  linarith [mul_pos (sub_pos.mpr e.1) (sub_pos.mpr e.2)]

theorem no_skipping (a x y : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1/4)
    (hx : 1-a ≤ x) (hy : 1-a ≤ y) : a < x*y := by
  have k := mul_le_mul hx hy (show 0 ≤ 1-a by linarith) (show 0 ≤ x by linarith)
  nlinarith

theorem all_indices (x a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1/4)
    (h : ∀ k : ℕ, 1 ≤ k → x^k*(1-x^k) ≤ a*(1-a)) (hx : a < x) :
    ∀ k : ℕ, 1-a ≤ x^k := by
  have e := (filter_window (x^1) a (h 1 le_rfl)).resolve_left
    (by simpa using not_le.mpr hx)
  rw [pow_one] at e
  intro k
  induction k with
  | zero => simp [ha]
  | succ k ih =>
    apply (filter_window _ a (h (k+1) (Nat.succ_pos _))).resolve_left
    rw [pow_succ]
    exact not_le.mpr (no_skipping a _ _ ha hu ih e)

theorem signal_mass (η e m p : ℝ) (hp : p ≤ 1)
    (hη : 0 ≤ η) (h : η-e ≤ m/4 + η*p/2) :
    2*η - 4*e ≤ m := by linarith [mul_le_mul_of_nonneg_left hp hη]

theorem filter_high (y : ℝ) : y*(1-y) ≤ 1/4 := by
  linarith [sq_nonneg (2*y-1)]

theorem filter_low (y η : ℝ) (h : y ≤ η/2) : y*(1-y) ≤ η/2 := by
  nlinarith [sq_nonneg y]

theorem filter_right (y η : ℝ) (h : 1-η/2 ≤ y) : y*(1-y) ≤ η/2 := by
  nlinarith [sq_nonneg (1-y)]

theorem penalty_excess (m η v p ε ζ : ℝ)
    (hη : 0 ≤ η) (hp : ζ ≤ p) (hv : v+p = 1) (h : η-ε ≤ m) :
    η*ζ-ε ≤ m-η*v := by
  linarith [mul_le_mul_of_nonneg_left hp hη, congrArg (fun x => η*x) hv]

theorem endpoint_loss (c A R D q : ℝ) (hr : 0 < R)
    (h : 2*A*D ≤ c*R) (hq : c/2-A*D/(2*R) ≤ q) : c/4 ≤ q := by
  have k : A*D/(2*R) ≤ c/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem secant (q c M K : ℝ) (hc : 0 < c) (hm : 0 < M)
    (hk : 1 < K) (h : K ≤ 4*M) (hv : c/4 ≤ (K-1)*q) :
    c/(16*M) < q := by
  rw [div_lt_iff₀ (by positivity)]
  have hq : 0 < q := by nlinarith
  nlinarith

end UnifiedTheory.Audit.WilsonArcCalibration
