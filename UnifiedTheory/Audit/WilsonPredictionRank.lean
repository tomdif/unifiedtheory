/-
Finite real algebra for WILSON_DIAGONAL_FREQUENCY and WILSON_HANKEL_CAPACITY.
No infinite-dimensional spectral claims or field construction are imported.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonPredictionRank


theorem trace_test {ι κ : Type*} (s : Finset ι) (a : Finset κ) (v : ι → κ → ℝ)
    (f : κ → ℝ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (∑ j ∈ a, f j * v i j)^2) ≤
    (∑ j ∈ a, (f j)^2) * ∑ i ∈ s, w i * ∑ j ∈ a, (v i j)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm (∑ j ∈ a, (f j)^2) (w i)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq a f (v i)) (hw i hi)

theorem trace_density (x y p : ℝ) (hp : 0 < p) :
    (x*y)^2 = (p*x^2)*(y^2/p) := by
  rw [mul_pow]
  field_simp

theorem disk_weight (b h : ℝ) (hb : 0 ≤ b) (hh : h ≤ 1/2) :
    2*h*b ≤ b := by nlinarith

theorem dyadic_control (x y m : ℝ) (h : m*x ≤ 2*y) (hx : 0 ≤ x) :
    m*x ≤ x+2*y := by linarith

theorem trace_rescale (m q a D C : ℝ) (hq : 0 < q)
    (hd : D / q^2 ≤ C*m) (h : m*q ≤ 2*a) (hc : 0 ≤ C) :
    D/q ≤ 2*C*a := by
  apply (div_le_iff₀ hq).mpr
  have hh : D ≤ C*m*q^2 := (div_le_iff₀ (by positivity : 0 < q^2)).mp hd
  nlinarith only [hh, mul_le_mul_of_nonneg_left h (mul_nonneg hc hq.le)]

theorem difference (x u : ℝ) :
    u - 2*(u*x) + u*x*x = u*(1-x)^2 := by ring

theorem trace_cancellation (x : ℝ) (h : x < 1) (hl : 0 ≤ x) :
    (1-x)/(1-x^2) = 1/(1+x) := by
  rw [show (1:ℝ)-x^2 = (1-x)*(1+x) by ring]
  have a : 0 < 1-x := by linarith
  have b : 0 < 1+x := by linarith
  field_simp

theorem cauchy_pair (x y : ℝ) :
    (1-x*y)^2-(1-x^2)*(1-y^2)=(x-y)^2 := by ring

theorem distance_upper (x y r : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hr : y ≤ r)
    (hr' : r < 1) : (y-x)/(1-x*y) ≤ r := by
  have h1 : 0 < 1-x*y := by
    have hxy := mul_le_of_le_one_right hx (show y ≤ 1 by linarith)
    linarith
  apply (div_le_iff₀ h1).mpr
  have h2 : r*y ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ y by linarith)]
  nlinarith only [hr, mul_le_mul_of_nonneg_left h2 hx]

theorem energy_contraction (a s t : ℝ) (hst : s ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1-t)*(1-a^2*s) ≤ (1-s)*(1-a^2*t) := by
  have h : a^2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hst)]

theorem determinant_lower (a b e p n : ℝ) (ha : a ≤ b*p+e) (he : e ≤ a/2)
    (hb : b ≤ n) (hp : 0 ≤ p) :
    a ≤ 2*n*p := by nlinarith

theorem rate_slope (a r s : ℝ) :
    a*(r+s)^2 - a*r^2 = s*(2*a*r+a*s) := by ring

theorem trace_loss (r γ n m : ℝ) (h : γ*n < m*r) :
    2*γ*n < 2*m*r := by linarith

theorem gap_lower (L α c : ℝ) (hl : 0 < L) (h : α ≤ 2*(c/(2*L))) :
    α*L ≤ c := by
  have hp : 0 < 2*L := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hp] at h
  linarith

theorem moment_error (a b c d e : ℝ) (hu : a-c ≤ e) (hv : d-b ≤ e) :
    (a-b)-(c-d) ≤ 2*e := by linarith

end UnifiedTheory.Audit.WilsonPredictionRank

