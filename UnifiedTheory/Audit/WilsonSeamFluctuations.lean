/-
  Finite steps for WILSON_SEAM_FLUCTUATIONS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSeamFluctuations
open Real Finset


theorem deletion_fraction {d x : ℝ} (hd : 1 ≤ d)
    (h : d*x ≤ 1/64) : 4*x/(1-16*d*x) ≤ 1/(4*d) := by
  have hd' : 0 < 4*d := by linarith
  have hh : 0 < 1-16*d*x := by linarith only [h]
  rw [div_le_div_iff₀ hh hd']
  linarith only [h]

theorem deleted_product {d : ℕ} (hd : 0 < d) :
    (3:ℝ)/4 ≤ (1-1/(4*(d:ℝ)))^d := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : 0 < (d:ℝ) := by linarith
  have hh : -2 ≤ -(1/(4*(d:ℝ))) := by
    have : (1:ℝ)/(4*(d:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hb := one_add_mul_le_pow hh d
  rw [sub_eq_add_neg]
  have he : (1:ℝ) + (d:ℝ)*(-(1/(4*(d:ℝ)))) = 3/4 := by
    field_simp
    ring
  linarith only [he,hb]

theorem root_square {d N u : ℝ} (hd : 0 < d) :
    N/d*(d*u)^3 = N*d^2*u^3 := by field_simp

theorem pair_bound {t u x y b h : ℝ} (hx : |x-b| ≤ h)
    (hy : |y-b| ≤ h) :
    |(t^2*x+u^2*y)/2-(t^2+u^2)*b/2| ≤ (t^2+u^2)*h/2 := by
  rw [abs_le] at hx hy ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 (sq_nonneg t),
                    mul_le_mul_of_nonneg_left hy.1 (sq_nonneg u)]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg t),
                    mul_le_mul_of_nonneg_left hy.2 (sq_nonneg u)]

theorem omitted_tuple_tail {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    {e C : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, |a i| ≤ C)
    (hC : 0 ≤ C) (he : ∑ i ∈ s, w i ≤ e) :
    |∑ i ∈ s, w i*a i| ≤ e*C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ s, w i*C) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (ha i hi) (hw i hi)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right he hC

theorem upper_tilt {η t V : ℝ} (h : 0 < η) :
    (((1+η)*t)^2*V/2)/(1+η) - t^2*V/2 = η*(t^2*V/2) := by
  have : 0 < 1+η := by positivity
  field_simp
  ring

theorem lower_tilt {η t V : ℝ} (h : 0 < η) :
    t^2*V/2 - (1+η)*((t/(1+η))^2*V/2) = η/(1+η)*(t^2*V/2) := by
  have : 0 < 1+η := by positivity
  field_simp
  ring

theorem signed_budget {a b c L e : ℝ} (ha : |a-2*L| ≤ e) (hb : |b-L| ≤ e)
    (hc : |c-L| ≤ e) : |a-b-c| ≤ 3*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem truncation_exponents : 2*(1/80:ℚ) < 26/1000 ∧ (26:ℚ)/1000 < 27/1000 := by
  norm_num

theorem local_growth : (-3:ℚ)/2+6*0.190+3/80 = -0.3225 := by norm_num

theorem quadratic_margin : (2:ℚ)/80-0.040 < -0.001 ∧
    (2:ℚ)/80-0.052/2 = -0.001 := by norm_num

theorem restoration_margin : (2:ℚ)/80-0.026 = -0.001 ∧
    (2:ℚ)/80-0.052+0.026 = -0.001 := by norm_num

end UnifiedTheory.Audit.WilsonSeamFluctuations
