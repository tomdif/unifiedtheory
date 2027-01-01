/-
Local algebra in WILSON_EXTERIOR_MOMENTS.md and WILSON_QUADRATIC_VISITS.md.
The Wilson integrals, graph representation and executable enclosures are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonQuadraticVisits

def meanBound (x : ℝ) := x * (x + 48)^2 / (144 * (x + 16)^2)

def slope (x : ℝ) := (x + 48) * (x^2 + 768) / (144 * (x + 16)^3)

theorem rational_form {s : ℝ} (hs : 0 ≤ s) :
    s / (4 + s / (6 + s / 8))^2 = meanBound s := by
  unfold meanBound
  field_simp
  ring

/-- Global tangent majorization without a second derivative assumption. -/
theorem tangent_identity {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    meanBound x + slope x * (z - x) - meanBound z =
      1024 * (x-z)^2 * (x+2*z+48) / (9*(x+16)^3*(z+16)^2) := by
  unfold meanBound slope
  field_simp
  ring

theorem tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    meanBound z ≤ meanBound x + slope x * (z-x) := by
  apply sub_nonneg.mp
  rw [tangent_identity hx hz]
  positivity

theorem field_jensen {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (h1 : ∑ i ∈ s, w i = 1) {x : ℝ} (hx : 0 ≤ x)
    (h : ∑ i ∈ s, w i * z i ≤ x) :
    ∑ i ∈ s, w i * meanBound (z i) ≤ meanBound x := by
  calc
    _ ≤ ∑ i ∈ s, w i * (meanBound x + slope x * (z i - x)) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (tangent hx (hz i hi)) (hw i hi)
    _ = (∑ i ∈ s, w i) * meanBound x +
        slope x * ((∑ i ∈ s, w i * z i) - (∑ i ∈ s, w i) * x) := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ meanBound x := by
      have hs : 0 ≤ slope x := by unfold slope; positivity
      rw [h1, one_mul, one_mul]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h))

/-- The sign needed for the adjoint ratio on the interval up to 16. -/
theorem adjoint_sign {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 16) :
    0 < 153600 - x^3 - 96*x^2 - 5760*x := by
  have a : 0 ≤ (16-x)*(x^2+112*x+7552) :=
    mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  linarith

theorem fourth_sign {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 16) :
    0 ≤ (x-48)*(x-16)*(x+48)^3 := by
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by positivity)

theorem restored_character {d u a e q : ℝ} (hd : 0 < d) (ha : a ≤ e)
    (h : u + e ≤ q * d) : 1 + (u + a) / d ≤ 1 + q := by
  exact add_le_add_right ((div_le_iff₀ hd).mpr (by linarith)) _

section Counting
variable {ι : Type*} [DecidableEq ι]

def score (s : Finset ι) (a : ℝ) (x : ι → ℝ) (q : ι → ι → ℝ) :=
  a + (∑ i ∈ s, x i) + (∑ i ∈ s, ∑ j ∈ s.erase i, q i j) / 2

/-- On a hit, the cross terms with the hit site can store a row majorant. -/
theorem hit_correction (s : Finset ι) {u a b : ℝ} (x y d : ι → ℝ)
    (q r : ι → ι → ℝ)
    (h : ∀ i ∈ s, (∑ j ∈ s.erase i, (u * q i j - r i j)) ≤ d i) :
    u * score s a x q ≤ score s b y r + (u*a-b) +
      ∑ i ∈ s, (u*x i - y i + d i/2) := by
  have h' := sum_le_sum h
  simp only [sum_sub_distrib, ← mul_sum] at h'
  unfold score
  have hd : (∑ i ∈ s, d i / 2) = (∑ i ∈ s, d i) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hd]
  linarith

/-- Moving a row offset into the linear part is exact for every fixed size. -/
theorem offset_sum (s : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, (d i + d j)) =
      2 * ((s.card : ℝ) - 1) * ∑ i ∈ s, d i := by
  calc
    _ = ∑ i ∈ s, ((s.card : ℝ)*d i + (∑ j ∈ s, d j) - (d i + d i)) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_erase_eq_sub hi, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring

theorem recenter (s : Finset ι) (a t : ℝ) (x d : ι → ℝ) (q : ι → ι → ℝ) :
    score s (a + s.card*t) (fun i => x i + ((s.card:ℝ)-1)*d i - t)
      (fun i j => q i j - (d i+d j)) = score s a x q := by
  unfold score
  simp only [sum_sub_distrib]
  rw [offset_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

theorem round_up (s : Finset ι) {a b : ℝ} {x y : ι → ℝ} {q r : ι → ι → ℝ}
    (ha : a ≤ b) (hx : ∀ i ∈ s, x i ≤ y i)
    (hq : ∀ i ∈ s, ∀ j ∈ s.erase i, q i j ≤ r i j) :
    score s a x q ≤ score s b y r :=
  add_le_add (add_le_add ha (sum_le_sum hx))
    (div_le_div_of_nonneg_right (sum_le_sum fun i hi => sum_le_sum (hq i hi)) (by norm_num))

theorem switch_on_hit (s : Finset ι) {v : ι} (hv : v ∉ s) (b : ℝ)
    (x : ι → ℝ) (q : ι → ι → ℝ) (h : ∀ i ∈ s, q v i = q i v) :
    score (insert v s) b x q = score s b x q + x v + ∑ i ∈ s, q v i := by
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ (insert v s).erase i, q i j) =
        q v i + (∑ j ∈ s.erase i, q i j) := by
    have hvi : v ≠ i := by rintro rfl; exact hv hi
    rw [erase_insert_of_ne hvi, sum_insert (notMem_mono (erase_subset i s) hv), h i hi]
  unfold score
  rw [sum_insert hv, sum_insert hv, erase_insert hv]
  rw [sum_congr (s₁ := s) rfl row, sum_add_distrib]
  ring

end Counting

/- Numerical end of WILSON_EXTERIOR_TRANSFER.md, assuming the rows in the record. -/
theorem spatial_lower_bound :
    (616/1000 : ℝ) ≤ 4*(735/1000)-3+6767290133/10^10 := by norm_num

theorem magnetic_change :
    (1.04 : ℝ)^3 * (3/4) < 1 ∧ (1.04 : ℝ) * (3/5) < 1 ∧
    2 * (1.009 : ℝ)^2 / 3 < 17/25 := by norm_num

theorem elementary_bound :
    ((1 + 3 * (206006/10^6:ℝ)) * (19327674/10^8) +
      3*(1-206006/10^6)*(6876719/10^8)) / 4 ≤ 11913188/10^8 := by norm_num

theorem fourth_upper :
    ((82887687 * 16133456^3 + 3 * 25064041 * 10366385^3 + 3 * 16303456 * 8155503^3 +
      13574764 * 6234444^3 : ℝ) / 111117531^4) ≤ 302825/10^8 := by norm_num

theorem rate_lower :
    (5003486/10^8 : ℝ) ≤ (9306742357/10^8) / 1800 - (3003/1000) / 1799 ∧
    (15:ℝ) < 1800 * (5003486/10^8) := by norm_num

end UnifiedTheory.Audit.WilsonQuadraticVisits
