/-
Finite calculations for WILSON_COUNT_BANDS.md and WILSON_THRESHOLD_INSERTION.md.
Inputs from transfer theory,
the comparisons of measures and the asymptotic estimates remain analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonCountBands

/-- The constant, linear and quadratic terms in Newton's formula for 1/(a + x). -/
theorem resolvent_error {a x u v w : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    1 / (a + x) - (1 / (a + u) - (x - u) / ((a + u) * (a + v)) +
      (x - u) * (x - v) / ((a + u) * (a + v) * (a + w))) =
      (u - x) * (v - x) * (w - x) / ((a + x) * (a + u) * (a + v) * (a + w)) := by
  have h1 : 0 < a + x := by positivity
  have h2 : 0 < a + u := by positivity
  have h3 : 0 < a + v := by positivity
  have h4 : 0 < a + w := by positivity
  field_simp
  ring

theorem resolvent_ratio {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : s ≤ t) :
    (a + t) / (a + s) ≤ t / s := by
  rw [div_le_div_iff₀ (by positivity : 0 < a + s) hs]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr ht)]

theorem interpolation_budget {s t c A B C D e : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (herr : A - B ≤ c * (t / s) * (C - D)) (hb : B ≤ e) (hd : C - D ≤ e) :
    A ≤ e + c * (t / s) * e := by
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ c * (t / s) by positivity)]

theorem common_term {x y z k e : ℝ} (hx : |x - k| ≤ e) (hy : |y - k| ≤ e)
    (hz : |z - k| ≤ e) : x - 2 * y + z ≤ 4 * e := by
  linarith [(abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hz).2]

theorem three_gaps {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) :
    (∑ i ∈ s, w i * a i) - 2 * (∑ i ∈ s, w i * a i * b i) +
        (∑ i ∈ s, w i * a i * (b i)^2) =
      ∑ i ∈ s, w i * (a i * (1 - b i)^2) := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem signed_test {a b c t : ℝ} (hc : 0 ≤ c) (ha : c ≤ a)
    (ht : 0 ≤ t) (hb : b ≤ 1 - t ∨ 1 + t ≤ b) :
    c * t^2 ≤ a * (1 - b)^2 := by
  apply mul_le_mul ha _ (sq_nonneg t) (hc.trans ha)
  rcases hb with h | h
  · nlinarith [mul_nonneg (show 0 ≤ 1 - b - t by linarith) (show 0 ≤ 1 - b + t by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ b - 1 - t by linarith) (show 0 ≤ b - 1 + t by linarith)]

theorem excluded_mass {ι : Type*} {s band : Finset ι} (hsub : band ⊆ s)
    {w g : ι → ℝ} {c : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hb : ∀ i ∈ band, c ≤ g i) :
    (∑ i ∈ band, w i) * c ≤ ∑ i ∈ s, w i * g i := by
  rw [sum_mul]
  apply le_trans (b := ∑ i ∈ band, w i * g i)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hw i (hsub hi))
  · exact sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => mul_nonneg (hw i hi) (hg i hi)

theorem band_powers :
    (4 / 8 - 80 * (1 / 8 - 1 / 9) : ℚ) = -11 / 18 ∧
    (4 / 8 - 1 : ℚ) = -1 / 2 ∧
    (4 / 9 : ℚ) < 1 / 2 ∧ (6 / 9 / 29 : ℚ) = 2 / 87 ∧
    (2 * (3 + 1 / 8) - 4 : ℚ) = 9 / 4 := by norm_num

/- The two-source calculation in WILSON_THRESHOLD_INSERTION.md §§9–10.
   The sampled-law estimates, the gas representation and the support bounds
   enter as hypotheses. The marker coefficients can be complex. -/
section Mixed
variable {K : Type*} [NormedField K]

theorem relative_marker {g h : K} {e : ℝ} (hg : ‖g - 1‖ ≤ 1 / 2)
    (hh : ‖h‖ ≤ e) : ‖h / g‖ ≤ 2 * e := by
  have hs' := norm_sub_norm_le (1 : K) g
  rw [norm_one, norm_sub_rev] at hs'
  have hg' : 1 / 2 ≤ ‖g‖ := by linarith
  have he := (norm_nonneg h).trans hh
  rw [norm_div, div_le_iff₀ (show 0 < ‖g‖ by linarith)]
  nlinarith [mul_nonneg he (show 0 ≤ ‖g‖ - 1 / 2 by linarith)]

theorem mixed_coefficient {u v h g₁ g₂ g₁₂ : K} {T r s z : ℝ}
    (hu : ‖u‖ ≤ T) (hv : ‖v‖ ≤ T) (hh : ‖h‖ ≤ r)
    (h₁ : ‖g₁‖ ≤ s) (h₂ : ‖g₂‖ ≤ s) (h₁₂ : ‖g₁₂‖ ≤ z) :
    ‖u * v + h + u * g₂ + v * g₁ + g₁₂‖ ≤ T ^ 2 + r + 2 * T * s + z := by
  have ht := (norm_nonneg u).trans hu
  have huv : ‖u * v‖ ≤ T * T := by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) ht
  have huf : ‖u * g₂‖ ≤ T * s := by
    rw [norm_mul]
    exact mul_le_mul hu h₂ (norm_nonneg _) ht
  have hvf : ‖v * g₁‖ ≤ T * s := by
    rw [norm_mul]
    exact mul_le_mul hv h₁ (norm_nonneg _) ht
  have hadd {a b : K} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a + b‖ ≤ x + y :=
    (norm_add_le a b).trans (add_le_add ha hb)
  apply (hadd (hadd (hadd (hadd huv hh) huf) hvf) h₁₂).trans
  exact le_of_eq (by ring)

theorem exceptional_fields {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (v : ι → K) (bad : ι → ℝ) {C p : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw₁ : ∑ i ∈ s, w i = 1) (hp : ∑ i ∈ s, w i * bad i ≤ p)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ C + 9 * bad i) :
    ∑ i ∈ s, w i * ‖v i‖ ≤ C + 9 * p := by
  calc
    _ ≤ ∑ i ∈ s, w i * (C + 9 * bad i) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)
    _ = (∑ i ∈ s, w i) * C + 9 * ∑ i ∈ s, w i * bad i := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by rw [hw₁]; linarith

end Mixed

theorem row_powers :
    (1 / 100 : ℚ) < 1 / 29 - 4 / 200 ∧
    (1 / 100 : ℚ) < (25 / 4 - 4) / 200 ∧
    (1 / 100 : ℚ) < 4 / 200 ∧
    (1 / 58 - 4 / 300 : ℚ) = 17 / 4350 ∧
    ((25 / 4 - 4) / 300 : ℚ) = 3 / 400 := by norm_num

end UnifiedTheory.Audit.WilsonCountBands
