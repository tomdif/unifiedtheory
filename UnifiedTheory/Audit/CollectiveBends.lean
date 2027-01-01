/-
Algebraic inputs to the Fourier calculation and the linked time scale.
Analytic series, integral and summation steps are in the accompanying note.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.CollectiveBends
open Filter Topology

def fifth (j : ℝ) := (j+1)*(j+2)*(j+3)*(j+4)/24

theorem mode_zero (j : ℝ) :
    ((j+1)*(j+2)/2)^2=fifth j + 4*fifth (j-1) + fifth (j-2) := by
  unfold fifth
  ring

theorem mode_one (j : ℝ) :
    (j+1)^2*(j+2)*(j+3)/6=fifth j + 3*fifth (j-1) := by
  unfold fifth
  ring

theorem exact_constants :
    (1+4*(1/2)+(1/2)^2)/(1-1/2)^5=(104:ℝ) ∧
    (1+3*(1/2))/(1-1/2)^5/104=(10:ℝ)/13 ∧
    1/(1-1/2)^5/104=(4:ℝ)/13 ∧
    (32:ℝ)/104=4/13 := by norm_num

/-- Step in the central binomial bound for the high modes. -/
theorem binomial_step {j a : ℝ} (hj : 0 ≤ j) (ha : a^2 ≤ 1/(j+1)) :
    (a*((2*j+1)/(2*j+2)))^2 ≤ 1/(j+2) := by
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  field_simp
  nlinarith

theorem moment_bound {j : ℝ} (hj : 0 ≤ j) :
    1/(j+1) ≤ 2/(2*j+1) ∧ 1/(j+1) = 2/(2*j+2) := by
  constructor <;> field_simp
  linarith

theorem quartic_tail {a : ℝ} {m : ℕ} (hm : 4 ≤ m) (ha : 0 ≤ a)
    (hu : a ≤ 1) : a^m ≤ a^4 :=
  pow_le_pow_of_le_one ha hu hm

def bias (N : ℕ) : ℝ := (10/13:ℝ)^(2*N)
def step (g : ℝ) (N : ℕ) : ℝ := 2*g^2*(10/13:ℝ)^(8*N)

theorem bias_fourth (N : ℕ) : bias N ^ 4 = (10/13:ℝ)^(8*N) := by
  unfold bias
  rw [← pow_mul, show 2*N*4=8*N by ring]

theorem magnetic_rate {g : ℝ} (hg : 0 < g) (N : ℕ) :
    2*bias N ^ 4/step g N = 1/g^2 := by
  rw [bias_fourth]
  unfold step
  field_simp

theorem relative_tail (N : ℕ) :
    (4/13:ℝ)^(2*N)/bias N=(2/5:ℝ)^(2*N) := by
  unfold bias
  rw [← div_pow]
  norm_num

theorem bias_limit : Tendsto bias atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (10/13:ℝ)^2 by norm_num) (by norm_num)
  unfold bias
  simpa only [pow_mul] using (show Tendsto (fun n : ℕ => ((10/13:ℝ)^2)^n) atTop (𝓝 0) from h)

theorem clock_limit (g : ℝ) : Tendsto (step g) atTop (𝓝 0) := by
  have h := (bias_limit.pow 4).const_mul (2*g^2)
  unfold step
  simpa only [bias_fourth, zero_pow (by decide : 4 ≠ 0), mul_zero] using h

end UnifiedTheory.Audit.CollectiveBends
