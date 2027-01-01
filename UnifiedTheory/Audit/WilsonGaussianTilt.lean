/-
Selected finite comparisons used in WILSON_GAUSSIAN_TILT.md.
The Gaussian integration, entropy interpolation and Wilson application
are justified separately in the accompanying proof.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Finset
noncomputable section
namespace UnifiedTheory.Audit.WilsonGaussianTilt

theorem pin_remainder (s c : ℝ) :
    (1 - c^3 + s^3) - (1 - c^3) = s^3 := by ring

theorem four_vertex (u r : ℝ) :
    (u / 8)^4 * (6 * r^6) = 6*r^6*u^4/4096 := by ring

theorem degree_three (x y z : ℝ) (h : 0 < x) (h' : x < 1)
    (hy : y=x) (hz : z=x^3) : z < y := by
  have h2 : x^2 < 1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h2 h]

theorem mixed_taylor (x a : ℝ) :
    a^2*(1/(2*a))*(2*x/a)^2/2 = x^2/a := by
  by_cases h : a = 0
  · simp [h]
  · field_simp

theorem fourth_taylor (x a : ℝ) :
    a^2*(2*x/a)^4/24 = 2*x^4/(3*a^2) := by
  by_cases h : a = 0
  · simp [h]
  · field_simp
    ring

/-- Schur estimate with nonnegative path incidence matrix. -/
theorem incidence {ι : Type*} [Fintype ι] (J : ι → ι → ℝ)
    (u : ι → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (hp : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, ∑ j, J i j ≤ A) :
    (∑ i, (∑ j, J i j*u j)^2) ≤ A^2 * ∑ j, u j^2 := by
  calc
    _ ≤ ∑ i, A * ∑ j, J i j*u j^2 := by
      refine sum_le_sum (fun i _ => ?_)
      have hn : ∀ j ∈ (univ : Finset ι), 0 ≤ J i j*u j^2 :=
        fun j _ => mul_nonneg (hp i j) (sq_nonneg _)
      have h : (∑ j, J i j*u j)^2 ≤ (∑ j, J i j) * ∑ j, J i j*u j^2 :=
        sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun j _ => hp i j) hn
          (fun j _ => by ring)
      exact h.trans (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg hn))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq A, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha
      rw [mul_sum]
      refine sum_le_sum (fun j _ => ?_)
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact le_trans (le_of_eq (sum_congr rfl fun i _ => hs i j)) (hr j)

theorem fourth_moment_clip (r R : ℝ) (h : 0 ≤ r) (hr : r ≤ R) :
    r^4 ≤ R^2*r^2 ∧ r^6 ≤ R^2*r^4 := by
  have h2 : r^2 ≤ R^2 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  · nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ r^4)]

theorem tilted_moments (H0 H2 H4 t a : ℝ) (ha : 0 ≤ a) (ht : t < 1)
    (h2 : H2 ≤ 3*a*H0+t*H2)
    (h4 : H4 ≤ 5*a*H2+t*H4) :
    H4 ≤ 15*a^2*H0/(1-t)^2 := by
  rw [le_div_iff₀ (by have := sub_pos.mpr ht; positivity)]
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5*a),
    mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr ht.le)]

theorem integrated_loss (r : ℝ) (hr : r < 1) :
    1+r/(1-r) = 1/(1-r) := by
  have h := sub_pos.mpr hr
  field_simp
  ring

theorem jacobian (r : ℝ) (h : 0 ≤ r) (hr : r ≤ 1) :
    2*(r^2/6)/(1-r^2/6) ≤ r^2 := by
  have h2 : r^2 ≤ 1 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]

theorem entropy_derivative (d q t a : ℝ)
    (ht : 0 < t) (h : t*d-q ≤ t^2*a/2) :
    (t*d-q)/t^2 ≤ a/2 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem weighted_paths (l u : ℝ) :
    (2/3)*(l/4)^4*u^4 = (l/6)*(l/4)^3*u^4 := by ring

theorem constants :
    6*(5:ℝ)/4 = 15/2 ∧
    60*((5:ℝ)/4)*(22/100)^2 = 363/100 ∧
    30*((461:ℝ)/100)*(15/2)^2*(22/100)^2 = 37652175/100000 := by
  norm_num

end UnifiedTheory.Audit.WilsonGaussianTilt

