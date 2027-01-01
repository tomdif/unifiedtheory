/-
Finite arithmetic in WILSON_SIZE_AVERAGE.md. The integral estimates at each
size, the common budget, and any bounds for the physical Wilson family are
separate analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonSizeAverage

/-- At zero the clipped reciprocal is the cap. -/
def clipped (L a : ℝ) : ℝ := if a = 0 then L else min L (1 / a)

theorem clipped_zero (L : ℝ) : clipped L 0 = L := by
  simp [clipped]

theorem clipped_bounds {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) :
    0 ≤ clipped L a ∧ clipped L a ≤ L := by
  by_cases hz : a = 0
  · rw [hz, clipped_zero]
    exact ⟨hL, le_rfl⟩
  rw [clipped, if_neg hz]
  exact ⟨le_min hL (by positivity), min_le_left _ _⟩

theorem clipped_product {a : ℝ} (L : ℝ) (ha : 0 ≤ a) :
    a * clipped L a ≤ 1 := by
  by_cases hz : a = 0
  · simp [hz]
  rw [clipped, if_neg hz]
  calc
    _ ≤ a * (1 / a) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha
    _ = 1 := by field_simp

/-- The reciprocal tangent, valid through the zero convention. -/
theorem clipped_tangent {T L a : ℝ} (hT : 0 < T) (hL : 2 / T ≤ L) (ha : 0 ≤ a) :
    2 / T - a / T ^ 2 ≤ clipped L a := by
  have hl : 2 / T - a / T ^ 2 ≤ L :=
    (sub_le_self _ (by positivity)).trans hL
  by_cases hz : a = 0
  · rw [clipped, if_pos hz]
    exact hl
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  rw [clipped, if_neg hz]
  refine le_min hl ?_
  field_simp
  linarith only [sq_nonneg (a - T)]

/-- A positive lower bound on the local integral excludes either factor
of the Cauchy bound being zero. -/
theorem factors_pos {J j q a B : ℝ} (hJ : 0 < J) (hq : 0 < q)
    (hj : q * J ≤ j) (ha : 0 ≤ a) (hB : 0 ≤ B) (hc : j ^ 2 ≤ a * B) :
    0 < a ∧ 0 < B := by
  have hp : 0 < j := (mul_pos hq hJ).trans_le hj
  have hab : 0 < a * B := (pow_pos hp 2).trans_le hc
  constructor
  · by_contra! h
    exact hab.not_ge (mul_nonpos_of_nonpos_of_nonneg h hB)
  · by_contra! h
    exact hab.not_ge (mul_nonpos_of_nonneg_of_nonpos ha h)

/-- Write q for the finite-size factor. Its square comes from the
Cauchy estimate and one further copy from the budget weight. -/
theorem cubic_cost {J j q a B d t : ℝ} (hJ : 0 ≤ J) (hq : 0 ≤ q)
    (hj : q * J ≤ j) (hc : j ^ 2 ≤ a * B) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ha : a * t ≤ 1) :
    J * (J * (d * q ^ 3 * t)) ≤ d * q * B := by
  have hs := (pow_le_pow_left₀ (mul_nonneg hq hJ) hj 2).trans hc
  calc
    _ = d * q * ((q * J) ^ 2 * t) := by ring
    _ ≤ d * q * (a * B * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs ht) (mul_nonneg hd hq)
    _ = (d * q * B) * (a * t) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ha

/-- Finite weighted estimate for arbitrary nonnegative reciprocal probes.
The product hypothesis also permits a finite probe when a is zero. -/
theorem cubic_sum {ι : Type*} (s : Finset ι) (d q j a B t : ι → ℝ) {J b : ℝ}
    (hJ : 0 < J) (hd : ∀ i ∈ s, 0 ≤ d i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hj : ∀ i ∈ s, q i * J ≤ j i)
    (hc : ∀ i ∈ s, j i ^ 2 ≤ a i * B i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (ht : ∀ i ∈ s, 0 ≤ t i) (ha : ∀ i ∈ s, a i * t i ≤ 1)
    (budget : (∑ i ∈ s, d i * q i * B i) ≤ b * J) :
    J * (∑ i ∈ s, d i * q i ^ 3 * t i) ≤ b := by
  apply le_of_mul_le_mul_left _ hJ
  rw [mul_comm J b, mul_sum, mul_sum]
  exact (sum_le_sum fun i hi => cubic_cost hJ.le (hq i hi) (hj i hi)
    (hc i hi) (hB i hi) (hd i hi) (ht i hi) (ha i hi)).trans budget

/-- Specialization to the actual size factor and t ≤ 1/a. -/
theorem size_average (s : Finset ℕ) (d j a B t : ℕ → ℝ) {J b c : ℝ}
    (hJ : 0 < J) (hd : ∀ m ∈ s, 0 ≤ d m)
    (hq : ∀ m ∈ s, 0 < 1 - c / (m : ℝ))
    (hj : ∀ m ∈ s, (1 - c / (m : ℝ)) * J ≤ j m)
    (ha : ∀ m ∈ s, 0 ≤ a m) (hB : ∀ m ∈ s, 0 ≤ B m)
    (hc : ∀ m ∈ s, j m ^ 2 ≤ a m * B m)
    (ht : ∀ m ∈ s, 0 ≤ t m ∧ t m ≤ 1 / a m)
    (budget : (∑ m ∈ s, d m * (1 - c / (m : ℝ)) * B m) ≤ b * J) :
    J * (∑ m ∈ s, d m * (1 - c / (m : ℝ)) ^ 3 * t m) ≤ b := by
  refine cubic_sum s d (fun m => 1 - c / (m : ℝ)) j a B t hJ hd
    (fun m hm => (hq m hm).le) hj hc hB (fun m hm => (ht m hm).1) ?_ budget
  intro m hm
  have hp := (factors_pos hJ (hq m hm) (hj m hm) (ha m hm) (hB m hm) (hc m hm)).1
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp (ht m hm).2)

/-- The summed tangent retains any discrepancy in the arithmetic average. -/
theorem weighted_tangent {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {T L : ℝ}
    (hT : 0 < T) (hL : 2 / T ≤ L)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i) * (2 / T) - (∑ i ∈ s, w i * a i) / T ^ 2 ≤
      ∑ i ∈ s, w i * clipped L (a i) := by
  calc
    _ = ∑ i ∈ s, w i * (2 / T - a i / T ^ 2) := by
      simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ ≤ _ := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (clipped_tangent hT hL (ha i hi)) (hw i hi)

theorem threshold_cap : 0 < (981 / 10000 : ℝ) ∧ 2 / (981 / 10000 : ℝ) ≤ 21 := by
  norm_num

/-- A finite weighted arithmetic bound gives a lower bound on the
clipped reciprocal sum. No strict positivity of the readings is needed. -/
theorem weighted_reciprocal {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {T L : ℝ}
    (hT : 0 < T) (hL : 2 / T ≤ L)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (havg : (∑ i ∈ s, w i * a i) ≤ T * (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i) / T ≤ ∑ i ∈ s, w i * clipped L (a i) := by
  calc
    _ ≤ (∑ i ∈ s, w i) * (2 / T) - (∑ i ∈ s, w i * a i) / T ^ 2 := by
      field_simp
      linarith only [havg]
    _ ≤ _ := weighted_tangent s w a hT hL hw ha

/-- Combining the two estimates with the same cubic weights. -/
theorem arithmetic_budget {ι : Type*} (s : Finset ι) (d q j a B : ι → ℝ) {J b T L : ℝ}
    (hJ : 0 < J) (hT : 0 < T) (hL : 2 / T ≤ L)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hj : ∀ i ∈ s, q i * J ≤ j i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hc : ∀ i ∈ s, j i ^ 2 ≤ a i * B i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (budget : (∑ i ∈ s, d i * q i * B i) ≤ b * J)
    (havg : (∑ i ∈ s, d i * q i ^ 3 * a i) ≤ T * (∑ i ∈ s, d i * q i ^ 3)) :
    J * ((∑ i ∈ s, d i * q i ^ 3) / T) ≤ b := by
  have hp : 0 ≤ L := (show 0 ≤ 2 / T by positivity).trans hL
  have hr := weighted_reciprocal s (fun i => d i * q i ^ 3) a hT hL
    (fun i hi => mul_nonneg (hd i hi) (pow_nonneg (hq i hi) 3)) ha havg
  exact (mul_le_mul_of_nonneg_left hr hJ.le).trans
    (cubic_sum s d q j a B (fun i => clipped L (a i)) hJ hd hq hj hc hB
      (fun i hi => (clipped_bounds hp (ha i hi)).1)
      (fun i hi => clipped_product L (ha i hi)) budget)

/-- Price of replacing q³ by 1 when q = 1 − x and the probe is capped. -/
theorem cubic_loss {x d L t : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hL : t ≤ L) :
    d * t - 3 * d * x * L ≤ d * (1 - x) ^ 3 * t := by
  have h : 1 - 3 * x ≤ (1 - x) ^ 3 := by
    linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - x by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hd ht),
    mul_le_mul_of_nonneg_left hL (mul_nonneg hd hx)]

/-- Recover the original logarithmic weights with an explicit finite error.
This is the tail of (6) before bounding the discarded cost by a constant. -/
theorem capped_size_budget (s : Finset ℕ) (d j a B : ℕ → ℝ) {J b c L : ℝ}
    (hJ : 0 < J) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hd : ∀ m ∈ s, 0 ≤ d m) (hm : ∀ m ∈ s, c < (m : ℝ))
    (hj : ∀ m ∈ s, (1 - c / (m : ℝ)) * J ≤ j m)
    (ha : ∀ m ∈ s, 0 ≤ a m) (hB : ∀ m ∈ s, 0 ≤ B m)
    (hsq : ∀ m ∈ s, j m ^ 2 ≤ a m * B m)
    (budget : (∑ m ∈ s, d m * (1 - c / (m : ℝ)) * B m) ≤ b * J) :
    J * ((∑ m ∈ s, d m * clipped L (a m)) -
      3 * L * c * ∑ m ∈ s, d m / (m : ℝ)) ≤ b := by
  have hx (m) (hi : m ∈ s) : c / (m : ℝ) ≤ 1 :=
    (div_le_one (hc.trans_lt (hm m hi))).mpr (hm m hi).le
  have hq (m) (hi : m ∈ s) := sub_nonneg.mpr (hx m hi)
  have ht := cubic_sum s d (fun m => 1 - c / (m : ℝ)) j a B
    (fun m => clipped L (a m)) hJ hd hq hj hsq hB
    (fun m hi => (clipped_bounds hL (ha m hi)).1)
    (fun m hi => clipped_product L (ha m hi)) budget
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hJ.le) ht
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun m hi => ?_
  obtain ⟨hl, hu⟩ := clipped_bounds hL (ha m hi)
  have he := cubic_loss (show 0 ≤ c / (m : ℝ) by positivity) (hx m hi) (hd m hi) hl hu
  rw [show 3 * L * c * (d m / (m : ℝ)) = 3 * d m * (c / (m : ℝ)) * L by ring]
  exact he

end UnifiedTheory.Audit.WilsonSizeAverage
