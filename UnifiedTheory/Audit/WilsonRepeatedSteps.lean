/-
  Finite steps for WILSON_REPEATED_STEPS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRepeatedSteps
open Real Finset


theorem signed_derivative {k S x y a b : ℝ} (hk : 0 < k)
    (ha : a = 6*S*x) (hb : b = 6*k*S*y) :
    a - b/k = 6*S*(x-y) := by
  rw [ha,hb]
  field_simp

theorem endpoint_comparison {a b c d e : ℝ} (hc : 0 ≤ c) (h : c ≤ d)
    (ha : |a-b| ≤ e) : |(a-c)-b| ≤ e+d := by
  rw [abs_le] at ha ⊢
  constructor <;> linarith

theorem per_repeat_error {A B k E : ℝ} (hk : 0 < k)
    (h : 0 ≤ B) (hh : B ≤ A) (he : E = A-B/k) :
    0 ≤ A-E ∧ A-E ≤ A/k := by
  have e : A-E = B/k := by rw [he]; ring
  rw [e]
  exact ⟨by positivity, div_le_div_of_nonneg_right hh hk.le⟩

theorem normalized_power {x y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hx : 0 ≤ x)
    (hy : x ≤ y) : x^k ≤ x*y^(k-1) := by
  calc
    x^k = x*x^(k-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) hx

theorem trace_fourth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^4+y^4 ≤ (x+y)^4 := by
  have h : 0 ≤ 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 := by positivity
  linarith only [h]

theorem purity_tail {x y : ℝ} (hx : 1/2 ≤ x) (hy : x < y) :
    x^2+(1-x)^2 < y^2+(1-y)^2 ∧ x^4+(1-x)^4 < y^4+(1-y)^4 := by
  have h : 0 < (y-x)*(y+x-1) := mul_pos (by linarith) (by linarith)
  have p : 0 < 2*((y-1/2)^2+(x-1/2)^2)+3 := by positivity
  constructor
  · linarith only [h]
  · linarith only [mul_pos h p]

theorem shifted_power {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (1/(1+u))^k + (1-1/(1+u))^k = (1+u^k)/(1+u)^k := by
  have e : 1-1/(1+u) = u/(1+u) := by field_simp; ring
  rw [e, div_pow, div_pow, one_pow, add_div]

theorem top_half {x P p : ℝ} (hp : 1/2 < p) (hP : p ≤ P) (hx : P ≤ x) :
    1/2 < x := by linarith

theorem norm_square {x y h : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hh : |x-y| ≤ h) :
    |x^2-y^2| ≤ 2*h := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx' hy')]
  exact mul_le_mul (by linarith) hh (abs_nonneg _) (by norm_num)

theorem norm_product {r x e : ℝ} (he : 0 ≤ e) (hx : x ≤ 1)
    (h1 : 0 ≤ x) (h2 : 1-r ≤ e) : x-r*x ≤ e := by
  by_cases hr : r ≤ 1
  · nlinarith
  · nlinarith

def lo (q : ℚ) := q-q^2/2+q^3/3-q^4/4+q^5/5-q^6/6
def hi (q : ℚ) := q-q^2/2+q^3/3

theorem fourth_allowances :
    48*(2903/1500000:ℚ)+8/1000000 <
        lo (97382/1000000) - hi ((97382/1000000)^4)/4 ∧
    48*(2898/1500000:ℚ)+3/1000000 <
        lo (972/10000) - hi ((972/10000)^4)/4 := by norm_num [lo,hi]

theorem second_allowances :
    48*(18376/10000000:ℚ)+3/1000000 <
        lo (97382/1000000) - hi ((97382/1000000)^2)/2 ∧
    48*(18345/10000000:ℚ)+3/1000000 <
        lo (972/10000) - hi ((972/10000)^2)/2 := by norm_num [lo,hi]

theorem comparison_half :
    (1:ℚ)/2 < 1/(1+97382/1000000)^4 ∧
    (1:ℚ)/2 < 1/(1+972/10000)^4 := by norm_num

end UnifiedTheory.Audit.WilsonRepeatedSteps
