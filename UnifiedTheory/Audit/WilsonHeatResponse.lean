/-
Finite spectral and scalar estimates for WILSON_HEAT_RESPONSE.md.
The heat-bath locality identities, spectral representation, and pointwise
filter majorants are separate analytic inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonHeatResponse

variable {ι : Type*}

/-- The signed coefficients are allowed to cancel. -/
def multiplier (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (d + 1), a j * x ^ j

def quadratic (s : Finset ι) (w F : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * F i ^ 2

theorem multiplier_one (d : ℕ) (a : ℕ → ℝ)
    (ha : ∑ j ∈ range (d + 1), a j = 1) : multiplier d a 1 = 1 := by
  simpa [multiplier] using ha

/-- Expand any weighted spectral sum before using the locality moments. -/
theorem moment_expansion (s : Finset ι) (d : ℕ) (a : ℕ → ℝ) (x u : ι → ℝ) :
    (∑ i ∈ s, multiplier d a (x i) * u i) =
      ∑ j ∈ range (d + 1), a j * (∑ i ∈ s, x i ^ j * u i) := by
  simp only [multiplier, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem constant_pairing (s : Finset ι) (d : ℕ) (a : ℕ → ℝ) (x F G : ι → ℝ)
    {C : ℝ} (ha : ∑ j ∈ range (d + 1), a j = 1)
    (hmom : ∀ j ≤ d, (∑ i ∈ s, x i ^ j * (F i * G i)) = C) :
    (∑ i ∈ s, multiplier d a (x i) * (F i * G i)) = C := by
  rw [moment_expansion s d a x (fun i => F i * G i)]
  calc
    _ = ∑ j ∈ range (d + 1), a j * C := by
      refine sum_congr rfl fun j hj => ?_
      rw [hmom j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    _ = C := by rw [← sum_mul, ha, one_mul]

/-- Equality of the time moments of the two squared scores suffices. -/
theorem mirrored_moments (s : Finset ι) (d : ℕ) (a : ℕ → ℝ) (x F G : ι → ℝ)
    (hsym : ∀ j ≤ d, (∑ i ∈ s, x i ^ j * F i ^ 2) = ∑ i ∈ s, x i ^ j * G i ^ 2) :
    quadratic s (fun i => multiplier d a (x i)) F =
      quadratic s (fun i => multiplier d a (x i)) G := by
  unfold quadratic
  rw [moment_expansion s d a x (fun i => F i ^ 2),
    moment_expansion s d a x (fun i => G i ^ 2)]
  refine sum_congr rfl fun j hj => ?_
  rw [hsym j (Nat.lt_succ_iff.mp (mem_range.mp hj))]

/-- The exact slack is half of the filtered squared difference. -/
theorem mirror_slack (s : Finset ι) (w F G : ι → ℝ)
    (hsym : quadratic s w F = quadratic s w G) :
    quadratic s w F - (∑ i ∈ s, w i * (F i * G i)) =
      quadratic s w (fun i => F i - G i) / 2 := by
  have h : quadratic s w (fun i => F i - G i) =
      quadratic s w F + quadratic s w G - 2 * ∑ i ∈ s, w i * (F i * G i) := by
    simp only [quadratic, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  linarith only [h, hsym]

/-- Nonnegativity is needed on the spectrum, not on the coefficients. -/
theorem filter_bound (s : Finset ι) (d : ℕ) (a : ℕ → ℝ) (x F G : ι → ℝ)
    {C : ℝ} (ha : ∑ j ∈ range (d + 1), a j = 1)
    (hmom : ∀ j ≤ d, (∑ i ∈ s, x i ^ j * (F i * G i)) = C)
    (hsym : quadratic s (fun i => multiplier d a (x i)) F =
      quadratic s (fun i => multiplier d a (x i)) G)
    (hpos : ∀ i ∈ s, 0 ≤ multiplier d a (x i)) :
    C ≤ quadratic s (fun i => multiplier d a (x i)) F := by
  apply sub_nonneg.mp
  rw [← constant_pairing s d a x F G ha hmom, mirror_slack _ _ _ _ hsym]
  exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (hpos i hi) (sq_nonneg _)) (by norm_num)

/-- A pointwise spectral upper bound also works with an additive error. -/
theorem quadratic_upper (s : Finset ι) (w v F : ι → ℝ) {δ : ℝ}
    (h : ∀ i ∈ s, w i ≤ v i + δ) :
    quadratic s w F ≤ quadratic s v F + δ * ∑ i ∈ s, F i ^ 2 := by
  simp only [quadratic, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- Pass from the polynomial to the heat-bath autocovariance at T. -/
theorem autocovariance (s : Finset ι) (x F w : ι → ℝ) (T : ℕ) {δ C : ℝ}
    (hC : C ≤ quadratic s w F) (hT : ∀ i ∈ s, w i ≤ x i ^ T + δ) :
    C ≤ quadratic s (fun i => x i ^ T) F + δ * ∑ i ∈ s, F i ^ 2 :=
  hC.trans (quadratic_upper s w (fun i => x i ^ T) F hT)

theorem score_variance {m z V : ℝ} (hz : 0 ≤ z) (h : z ≤ 48 * m ^ 3)
    (hV : V ≤ z ^ 2) : V ≤ 2304 * m ^ 6 := by
  exact hV.trans ((pow_le_pow_left₀ hz h 2).trans_eq (by ring))

theorem scaled_error {m V δ : ℝ} (hm : 0 < m) (hv : 0 ≤ V)
    (hV : V ≤ 2304 * m ^ 6) (hδ : δ ≤ 4 / m ^ 12) :
    m ^ 2 * (δ * V) ≤ 9216 / m ^ 4 := by
  calc
    _ ≤ m ^ 2 * (4 / m ^ 12 * (2304 * m ^ 6)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hδ hV hv (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- Complete finite implication from the separation moments and the
pointwise filter comparison to the scaled, long-time response bound. -/
theorem heat_response (s : Finset ι) (d T : ℕ) (a : ℕ → ℝ) (x F G : ι → ℝ)
    {m δ C : ℝ} (hm : 0 < m) (ha : ∑ j ∈ range (d + 1), a j = 1)
    (hmom : ∀ j ≤ d, (∑ i ∈ s, x i ^ j * (F i * G i)) = C)
    (hsym : ∀ j ≤ d, (∑ i ∈ s, x i ^ j * F i ^ 2) = ∑ i ∈ s, x i ^ j * G i ^ 2)
    (hpos : ∀ i ∈ s, 0 ≤ multiplier d a (x i))
    (hT : ∀ i ∈ s, multiplier d a (x i) ≤ x i ^ T + δ)
    (hV : (∑ i ∈ s, F i ^ 2) ≤ 2304 * m ^ 6) (hδ : δ ≤ 4 / m ^ 12) :
    m ^ 2 * C ≤ m ^ 2 * quadratic s (fun i => x i ^ T) F + 9216 / m ^ 4 := by
  have h := filter_bound s d a x F G ha hmom (mirrored_moments s d a x F G hsym) hpos
  have h' := autocovariance s x F _ T h hT
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg m)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (scaled_error hm (sum_nonneg fun _ _ => sq_nonneg _) hV hδ)

/-- The resolvent estimate retains the 1, including at eigenvalue 1. -/
theorem inverse_moment (s : Finset ι) (x F w : ι → ℝ) (r : ℕ) {A C : ℝ}
    (hC : C ≤ quadratic s w F)
    (h : ∀ i ∈ s, w i ≤ 1 / (1 + A * (1 - x i)) ^ r) :
    C ≤ ∑ i ∈ s, F i ^ 2 / (1 + A * (1 - x i)) ^ r := by
  refine hC.trans (sum_le_sum fun i hi => ?_)
  rw [← one_mul (F i ^ 2), ← div_mul_eq_mul_div, one_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- The objective for a squared polynomial uses only lag sums j + l. -/
theorem square_objective (s : Finset ι) (u : Finset ℕ) (v : ℕ → ℝ) (x F : ι → ℝ) :
    quadratic s (fun i => (∑ j ∈ u, v j * x i ^ j) ^ 2) F =
      ∑ j ∈ u, ∑ l ∈ u, v j * v l * quadratic s (fun i => x i ^ (j + l)) F := by
  have hexp (i : ι) : (∑ j ∈ u, v j * x i ^ j) ^ 2 * F i ^ 2 =
      ∑ j ∈ u, ∑ l ∈ u, v j * v l * (x i ^ (j + l) * F i ^ 2) := by
    simp only [sq, sum_mul, mul_sum, pow_add]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring
  simp only [quadratic, hexp, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- Replacing the omitted cosines by 1 has a one-sided error. -/
theorem cosine_replacement (tail : Finset ι) (w c : ι → ℝ)
    {t : ℕ} {x p e : ℝ} (hx : 0 ≤ x)
    (hw : ∀ i ∈ tail, 0 ≤ w i) (hc : ∀ i ∈ tail, -1 ≤ c i ∧ c i ≤ 1)
    (hp : p = x ^ t + ∑ i ∈ tail, w i * (1 - c i))
    (he : ∑ i ∈ tail, w i ≤ 2 * e) : 0 ≤ p ∧ p ≤ x ^ t + 4 * e := by
  rw [hp]
  constructor
  · exact add_nonneg (pow_nonneg hx _) (sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (sub_nonneg.mpr (hc i hi).2))
  · apply add_le_add le_rfl
    calc
      _ ≤ ∑ i ∈ tail, w i * 2 := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (by linarith only [(hc i hi).1]) (hw i hi)
      _ ≤ _ := by rw [← sum_mul]; linarith only [he]

theorem error_at_start {m : ℝ} (hm : 10000 ≤ m) : 9216 / m ^ 4 < 1 / 10 ^ 12 := by
  have hp : 0 < m := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000) hm 4]

/-- With k = 1 + floor(d / r), the powered Chebyshev filter fits the degree cap. -/
theorem filter_degree (d r : ℕ) : r * ((1 + d / r) - 1) ≤ d := by
  rw [Nat.add_sub_cancel_left]
  exact Nat.mul_div_le d r

/-- Here u and v are the squared sines at θ and kθ. On the first lobe
the sum of the nonzero translates in the cosecant identity is at least a. -/
theorem first_lobe {k u v a b : ℝ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hsum : k ^ 2 / v = 1 / u + b) (hb : a ≤ b) :
    v / (k ^ 2 * u) ≤ 1 / (1 + a * u) := by
  have h : 1 / u + a ≤ k ^ 2 / v := by rw [hsum]; linarith
  rw [le_div_iff₀ hv] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = u * ((1 / u + a) * v) := by field_simp
    _ ≤ u * k ^ 2 := mul_le_mul_of_nonneg_left h hu.le
    _ = _ := by ring

/-- Away from the first lobe, the bound by 1 on the numerator suffices. -/
theorem other_lobes {k u v : ℝ} (hk : 1 ≤ k ^ 2) (hu : 0 ≤ u)
    (hv : v ≤ 1) (hout : 4 ≤ k ^ 2 * u) :
    v / (k ^ 2 * u) ≤ 1 / (1 + (k ^ 2 - 1) / 3 * u) := by
  have h : 0 ≤ k ^ 2 - 1 := sub_nonneg.mpr hk
  have hp : 0 < 1 + (k ^ 2 - 1) / 3 * u := by positivity
  rw [div_le_div_iff₀ (by linarith only [hout]) hp]
  linarith only [mul_le_mul_of_nonneg_right hv hp.le, hout, hu]

theorem resolvent_power {q x a : ℝ} (r : ℕ) (hq : 0 ≤ q)
    (h : q ≤ 1 / (1 + a * (1 - x))) :
    q ^ r ≤ 1 / (1 + a * (1 - x)) ^ r := by
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ hq h r

/-- Comparison used to integrate the random lag with a quadratic decay law. -/
theorem lag_decay {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 + t) ^ 2 ≤ 2 / ((1 + t) * (2 + t)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht, sq_nonneg t]

end UnifiedTheory.Audit.WilsonHeatResponse
