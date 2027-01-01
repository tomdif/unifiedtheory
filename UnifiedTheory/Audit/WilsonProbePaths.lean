/-
  Finite steps in WILSON_PROBE_PATHS.md.  The probability filtration and
  the Wilson and continuum applications are not formalized here.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonProbePaths
open Finset Real

/-- c is the covariance, V the variance and m the prediction. -/
theorem reciprocal {c m V : ℝ} (hv : 0 < V) (hc : c^2 ≤ V*(1-m^2)) :
    0 < 1-c^2/(V*(4-m^2)) ∧
    1/(1-c^2/(V*(4-m^2))) ≤ 1+c^2/(3*V) := by
  let x := V*(4-m^2)
  have h : 3*V ≤ x-c^2 := by unfold x; linarith
  have hp : 0 < x := by linarith [sq_nonneg c]
  have hd : 0 < x-c^2 := by linarith
  change 0 < 1-c^2/x ∧ 1/(1-c^2/x) ≤ 1+c^2/(3*V)
  rw [show 1-c^2/x = (x-c^2)/x by field_simp]
  constructor
  · exact div_pos hd hp
  · rw [one_div,inv_div]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg c)]

theorem square_step {u w : ℝ} (hu : 0 < u) (z : ℝ) :
    2*z*w-z^2/u ≤ w^2*u := by
  have hs := sq_nonneg (w*u-z)
  rw [sub_le_iff_le_add]
  rw [← sub_le_iff_le_add',le_div_iff₀ hu]
  nlinarith only [hs]

/-- Weighted Cauchy by using a common scalar test and optimizing it. -/
theorem design_cauchy {ι : Type*} (s : Finset ι) (u w : ι → ℝ)
    (hu : ∀ i ∈ s, 0 < u i)
    {B : ℝ} (hb : 0 < B) (h : ∑ i ∈ s, 1/u i ≤ B) :
    (∑ i ∈ s, w i)^2 ≤ B*(∑ i ∈ s, w i^2*u i) := by
  let z := (∑ i ∈ s, w i)/B
  have hi : ∀ i ∈ s, 2*z*w i - z^2*(1/u i) ≤ w i^2*u i := by
    intro i hi
    rw [← mul_div_assoc (z^2) (1:ℝ) (u i),mul_one]
    exact square_step (hu i hi) z
  have hs := Finset.sum_le_sum hi
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg z)
  have hz : z*B = ∑ i ∈ s, w i := div_mul_cancel₀ _ hb.ne'
  have hc : z*(∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i^2*u i := by
    nlinarith only [hs,hh,congrArg (fun x : ℝ => z*x) hz]
  unfold z at hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hb] at hc
  rw [sq, mul_comm B]
  exact hc

theorem one_step {p V d L M : ℝ} (hd : 0 < d) (hv : 0 < V)
    (h : (d*p)^2 ≤ (d+L/(3*V)) * (d*M/V)) :
    p^2*V ≤ (1+L/(3*d*V))*M := by
  field_simp at h ⊢
  nlinarith only [h]

theorem discarded {p v : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hv : v ≤ 1) :
    p^2*v ≤ p := by
  calc
    _ ≤ p^2*1 := mul_le_mul_of_nonneg_left hv (sq_nonneg p)
    _ ≤ p := by nlinarith

theorem mix {A B X Y p : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 < X) (hy : 0 ≤ Y) (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : p^2*X^2 ≤ (1+(A+B/X)^2)*Y) :
    p^2*X^2 ≤ (1+A^2)*Y + 2*A*p*X*B+B^2 := by
  by_cases H : p^2*X^2 ≤ Y
  · nlinarith only [H,mul_nonneg (sq_nonneg A) hy,sq_nonneg B,
      show 0 ≤ A*p*X*B by positivity]
  have hc : 0 ≤ 2*A*(B/X)+(B/X)^2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge H) hc
  have h2 : (2*A*(B/X)+(B/X)^2)*(p^2*X^2) =
         2*A*X*B*p^2 + p^2*B^2 := by field_simp
  rw [h2] at h1
  have h3 : p^2 ≤ p := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ A*X*B by positivity)
  have h5 := mul_le_mul_of_nonneg_right (h3.trans hu) (sq_nonneg B)
  nlinarith only [h,h1,h4,h5]

theorem multiplier (q a W : ℝ) :
    q^2*a*W = (q*(1+a)-q)*q*W := by ring

/-- Length in the running multiplier variable for an individual time. -/
theorem crossing {q r z : ℝ} (h : q ≤ z) (k : z < r) :
    ¬ q > z ∧ r > z ∧ 0 < r-q := by exact ⟨not_lt.mpr h,k,by linarith⟩

theorem local_budget {R T E P : ℝ} (ht : 0 ≤ T)
    (h : E ≤ P+T) : E + (4/3)*(R-T) ≤ (4/3)*R + P := by linarith

theorem stop_square {F X : ℝ} (hf : 0 ≤ F) (hx : 0 ≤ X)
    (h : F ≤ X+2*Real.sqrt (F*X)) : F ≤ 6*X := by
  have e := Real.sq_sqrt (mul_nonneg hf hx)
  by_contra! k
  have a : 0 < F-X := by linarith
  have b : (F-X)^2 ≤ (2*Real.sqrt (F*X))^2 :=
    pow_le_pow_left₀ a.le (by linarith) 2
  nlinarith only [e,b,mul_pos (sub_pos.mpr k) (show 0 < F by linarith),sq_nonneg X]

theorem final_constant {R E : ℝ} (he : 0 ≤ E) :
    6*((4/3)*R+E) ≤ 8*(R+E) := by linarith

theorem miss_log {s : ℝ} (hk : s < 1) :
    Real.log (1-s) ≤ -s := by
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hk)]

end UnifiedTheory.Audit.WilsonProbePaths
