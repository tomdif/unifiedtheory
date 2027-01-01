/-
Scalar estimates for WILSON_ASPECT_PRESSURE.md. The thermodynamic
comparison and existence of pressure limits are analytic inputs.
-/
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace UnifiedTheory.Audit.WilsonAspectPressure

/-- A decrease of the Perron-normalized log gives the single-axis
pressure tail. The lengths are one and N in the chosen units. -/
theorem pressure_tail {pInf p₁ pN H N : ℝ} (hN : 1 ≤ N)
    (hlo : pInf ≤ pN) (hdec : N * (pN - pInf) ≤ p₁ - pInf)
    (hcap : p₁ - pInf ≤ H) :
    pN ≤ p₁ ∧ pN - pInf ≤ H / N := by
  constructor
  · linarith only [hdec, mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hlo)]
  · rw [le_div_iff₀ (by linarith : 0 < N), mul_comm]
    exact hdec.trans hcap

/-- Expose the four infinite axes one after another at a common length N. -/
theorem four_tails {p₀ p₁ p₂ p₃ p₄ H N : ℝ}
    (h₁ : p₀ - p₁ ≤ H / N) (h₂ : p₁ - p₂ ≤ H / N)
    (h₃ : p₂ - p₃ ≤ H / N) (h₄ : p₃ - p₄ ≤ H / N) :
    p₀ - p₄ ≤ 4 * H / N := by
  rw [mul_div_assoc]
  linarith

/-- The comparison of largest exponents has one factor r. Dividing by
the spectator volume and restoring the short side contributes the second. -/
theorem aspect_step {p q short c H r v : ℝ} (hv : 0 < v)
    (hmove : v * (q - p) ≤ r * (r * v * (short - p)))
    (hshort : short ≤ c + H / r) :
    q - p ≤ r ^ 2 * (c + H / r - p) := by
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ r * (r * v * (short - p)) := hmove
    _ = v * r ^ 2 * (short - p) := by ring
    _ ≤ v * r ^ 2 * (c + H / r - p) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hshort le_rfl) (by positivity)
    _ = _ := by ring

theorem denominator_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    0 < 1 - r ^ 2 := by
  nlinarith only [hr, hr', mul_nonneg hr (sub_nonneg.mpr hr'.le)]

/-- The three errors enter with weights (1-r²)², 1-r², 1. -/
theorem three_steps_with_errors {p₀ p₁ p₂ p₃ M r e₁ e₂ e₃ : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (h₁ : p₁ - p₀ ≤ r ^ 2 * (M - p₀) + e₁)
    (h₂ : p₂ - p₁ ≤ r ^ 2 * (M - p₁) + e₂)
    (h₃ : p₃ - p₂ ≤ r ^ 2 * (M - p₂) + e₃) :
    p₃ ≤ (1 - r ^ 2) ^ 3 * p₀ + (1 - (1 - r ^ 2) ^ 3) * M +
      (1 - r ^ 2) ^ 2 * e₁ + (1 - r ^ 2) * e₂ + e₃ := by
  have hq := denominator_pos hr hr'
  have a := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1 - r ^ 2))
  have b := mul_le_mul_of_nonneg_left h₂ hq.le
  linarith only [a, b, h₃]

/-- Begin at bulk zero and end at the three-period correction c. -/
theorem three_steps {c H r p₁ p₂ : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h₁ : p₁ ≤ r ^ 2 * (c + H / r))
    (h₂ : p₂ - p₁ ≤ r ^ 2 * (c + H / r - p₁))
    (h₃ : c - p₂ ≤ r ^ 2 * (c + H / r - p₂)) :
    c ≤ (1 - (1 - r ^ 2) ^ 3) * (c + H / r) := by
  have h := three_steps_with_errors (p₀ := 0) (p₁ := p₁) (p₂ := p₂) (p₃ := c)
    (M := c + H / r) (e₁ := 0) (e₂ := 0) (e₃ := 0) hr hr'
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
  simpa using h

/-- This polynomial quotient extends the pressure coefficient to r = 0. -/
def coefficient (r : ℝ) : ℝ := r * (3 - 3 * r ^ 2 + r ^ 4) / (1 - r ^ 2) ^ 3

theorem coefficient_zero : coefficient 0 = 0 := by simp [coefficient]

theorem coefficient_form {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    coefficient r = (1 / (1 - r ^ 2) ^ 3 - 1) / r := by
  have hq := denominator_pos hr.le hr'
  unfold coefficient
  field_simp
  ring

/-- Solve the inequality retaining an additive error, before any limits. -/
theorem solve_with_error {c H r e : ℝ} (hr : 0 < r) (hr' : r < 1)
    (h : c ≤ (1 - (1 - r ^ 2) ^ 3) * (c + H / r) + e) :
    c ≤ coefficient r * H + e / (1 - r ^ 2) ^ 3 := by
  have hq := denominator_pos hr.le hr'
  rw [coefficient_form hr hr']
  have hid : (1 / (1 - r ^ 2) ^ 3 - 1) / r * H + e / (1 - r ^ 2) ^ 3 =
      ((1 - (1 - r ^ 2) ^ 3) * (H / r) + e) / (1 - r ^ 2) ^ 3 := by
    field_simp
  rw [hid, le_div_iff₀ (by positivity : 0 < (1 - r ^ 2) ^ 3)]
  linarith only [h]

theorem pressure_bound {c H r p₁ p₂ : ℝ} (hr : 0 < r) (hr' : r < 1)
    (h₁ : p₁ ≤ r ^ 2 * (c + H / r))
    (h₂ : p₂ - p₁ ≤ r ^ 2 * (c + H / r - p₁))
    (h₃ : c - p₂ ≤ r ^ 2 * (c + H / r - p₂)) :
    c ≤ coefficient r * H := by
  have h := three_steps hr.le hr' h₁ h₂ h₃
  simpa using solve_with_error (c := c) (H := H) (e := 0) hr hr' (by simpa using h)

def reciprocalSum (u : ℝ) : ℝ := u + u ^ 2 + u ^ 3

theorem coefficient_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    coefficient r = r * reciprocalSum (1 / (1 - r ^ 2)) := by
  have hq := denominator_pos hr hr'
  unfold coefficient reciprocalSum
  field_simp
  ring

theorem reciprocal_sum_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    reciprocalSum (1 / (1 - r ^ 2)) ≤ reciprocalSum (1 / (1 - s ^ 2)) := by
  have hq := denominator_pos hr (hrs.trans_lt hs)
  have ht := denominator_pos (hr.trans hrs) hs
  have h := one_div_le_one_div_of_le ht
    (sub_le_sub_left (pow_le_pow_left₀ hr hrs 2) 1)
  have hn : 0 ≤ 1 / (1 - r ^ 2) := by positivity
  unfold reciprocalSum
  exact add_le_add (add_le_add h (pow_le_pow_left₀ hn h 2)) (pow_le_pow_left₀ hn h 3)

theorem coefficient_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    coefficient r ≤ coefficient s := by
  rw [coefficient_sum hr (hrs.trans_lt hs), coefficient_sum (hr.trans hrs) hs]
  have hq := denominator_pos hr (hrs.trans_lt hs)
  refine mul_le_mul hrs (reciprocal_sum_mono hr hrs hs) ?_ (hr.trans hrs)
  unfold reciprocalSum
  positivity

/-- The factor 148/27 is attained at r = 1/2 after dividing by r. -/
theorem sharp_half_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    coefficient r ≤ 148 / 27 * r := by
  have h := reciprocal_sum_mono hr hr' (by norm_num)
  rw [show reciprocalSum (1 / (1 - (1 / 2 : ℝ) ^ 2)) = 148 / 27 by
    norm_num [reciprocalSum]] at h
  rw [coefficient_sum hr (by linarith), mul_comm (148 / 27 : ℝ)]
  exact mul_le_mul_of_nonneg_left h hr

theorem half_bound {r H c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hH : 0 ≤ H)
    (h : c ≤ coefficient r * H) : c ≤ 6 * r * H := by
  exact h.trans (mul_le_mul_of_nonneg_right ((sharp_half_bound hr hr').trans
    (mul_le_mul_of_nonneg_right (by norm_num : (148 / 27 : ℝ) ≤ 6) hr)) hH)

theorem coefficient_continuous {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ContinuousAt coefficient a := by
  have hx : ContinuousAt (fun r : ℝ => r) a := continuousAt_id
  have hp := denominator_pos ha ha'
  have hn : ContinuousAt (fun r : ℝ => r * (3 - 3 * r ^ 2 + r ^ 4)) a :=
    hx.mul ((continuousAt_const.sub (continuousAt_const.mul (hx.pow 2))).add (hx.pow 4))
  have hd : ContinuousAt (fun r : ℝ => (1 - r ^ 2) ^ 3) a :=
    (continuousAt_const.sub (hx.pow 2)).pow 3
  exact hn.div hd (by change (1 - a ^ 2) ^ 3 ≠ 0; positivity)

/-- Pass from every r strictly above the limiting aspect a to the
endpoint, including a = 0, without evaluating any H/a at a = 0. -/
theorem endpoint_bound {a c H : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (h : ∀ r : ℝ, a < r → r < 1 → c ≤ coefficient r * H) :
    c ≤ coefficient a * H := by
  have hc : ContinuousAt (fun r => coefficient r * H) a :=
    (coefficient_continuous ha ha').mul continuousAt_const
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a)))
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT ha')).mono (fun r hr => h r hr.1 hr.2)

/-- The three-axis factor is at most three times the single-axis one. -/
theorem cubic_loss {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ 1 - (1 - v) ^ 3 ∧ 1 - (1 - v) ^ 3 ≤ 3 * v := by
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hv') (by linarith))
  · linarith only [mul_nonneg (sq_nonneg v) (show 0 ≤ 3 - v by linarith)]

/-- Equation (8) before sending the comparison aspect r down to a. -/
theorem multiple_bound {c H r y p : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hy : 1 ≤ y) (hH : 0 ≤ H) (hc : c ≤ coefficient r * H)
    (hp : p ≤ (1 - (1 - r ^ 2 / y ^ 2) ^ 3) * (c + H / r)) :
    y ^ 4 * p ≤ 3 * y ^ 2 * (r * H / (1 - r ^ 2) ^ 3) := by
  have hy' : 0 < y := by linarith
  have hq := denominator_pos hr.le hr'
  have hs : c + H / r ≤ H / (r * (1 - r ^ 2) ^ 3) := by
    refine (add_le_add_left hc (H / r)).trans ?_
    rw [coefficient_form hr hr']
    apply le_of_eq
    field_simp
    ring
  have hv : r ^ 2 / y ^ 2 ≤ 1 :=
    (div_le_one (by positivity : 0 < y ^ 2)).mpr
      (pow_le_pow_left₀ hr.le (hr'.le.trans hy) 2)
  obtain ⟨hl, hu⟩ := cubic_loss (by positivity : 0 ≤ r ^ 2 / y ^ 2) hv
  have h := hp.trans ((mul_le_mul_of_nonneg_left hs hl).trans
    (mul_le_mul_of_nonneg_right hu (by positivity)))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ y ^ 4)).trans ?_
  apply le_of_eq
  field_simp

/-- Endpoint of (8), including the possibly vanishing limiting aspect. -/
theorem multiple_endpoint {a y H c : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (h : ∀ r : ℝ, a < r → r < 1 → c ≤ 3 * y ^ 2 * (r * H / (1 - r ^ 2) ^ 3)) :
    c ≤ 3 * y ^ 2 * (a * H / (1 - a ^ 2) ^ 3) := by
  have hx : ContinuousAt (fun r : ℝ => r) a := continuousAt_id
  have hp := denominator_pos ha ha'
  have hn : ContinuousAt (fun r : ℝ => r * H) a := hx.mul continuousAt_const
  have hd : ContinuousAt (fun r : ℝ => (1 - r ^ 2) ^ 3) a :=
    (continuousAt_const.sub (hx.pow 2)).pow 3
  have hc : ContinuousAt (fun r : ℝ => 3 * y ^ 2 * (r * H / (1 - r ^ 2) ^ 3)) a :=
    continuousAt_const.mul (hn.div hd (by change (1 - a ^ 2) ^ 3 ≠ 0; positivity))
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a)))
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT ha')).mono (fun r hr => h r hr.1 hr.2)

/-- Mean of the four corner bounds in the dyadic chord interpolation. -/
theorem dyadic_average {h₀ h₁ h₂ h₃ M x : ℝ}
    (hb₀ : h₀ ≤ (2 + x) * M) (hb₁ : h₁ ≤ (5 / 2 + x / 8) * M)
    (hb₂ : h₂ ≤ (5 / 4 + x / 4) * M) (hb₃ : h₃ ≤ (1 + x / 2) * M) :
    (h₀ + h₁ + h₂ + h₃) / 4 ≤ (27 / 16 + 15 * x / 32) * M := by
  linarith only [hb₀, hb₁, hb₂, hb₃]

/-- The two endpoint allowances give the same exponent threshold. -/
theorem dyadic_constants :
    (27 / 16 + 15 * (1 / 4) / 32 : ℝ) * (32 / 77) = 3 / 4 ∧
    (27 / 16 : ℝ) * (4 / 9) = 3 / 4 := by
  constructor <;> norm_num

/-- Uniform allowance on the whole interval 0 ≤ x ≤ 1/4. -/
theorem dyadic_uniform {M x : ℝ} (hM : 0 ≤ M) (hM' : M ≤ 32 / 77)
    (hx : x ≤ 1 / 4) : (27 / 16 + 15 * x / 32) * M ≤ 3 / 4 := by
  rw [← dyadic_constants.1]
  exact mul_le_mul (by linarith only [hx]) hM' hM (by norm_num)

/-- At the larger allowance the excess tends to zero linearly with x. -/
theorem dyadic_small_aspect {M x : ℝ} (hM : M ≤ 4 / 9) (hx : 0 ≤ x) :
    (27 / 16 + 15 * x / 32) * M ≤ 3 / 4 + 5 * x / 24 := by
  refine (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 27 / 16 + 15 * x / 32)).trans ?_
  exact le_of_eq (by ring)

end UnifiedTheory.Audit.WilsonAspectPressure
