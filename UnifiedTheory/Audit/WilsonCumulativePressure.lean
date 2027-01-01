/-
Finite inequalities in WILSON_CUMULATIVE_PRESSURE.md. The log-partition
secants and endpoint signs are hypotheses supplied by transfer positivity.
No estimate of the pressure on the refining sequence is assumed here.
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
namespace UnifiedTheory.Audit.WilsonCumulativePressure

def clockFactor (m : ℝ) : ℝ := (m - 1) / (m - 1 / 2)
def spatialFactor (m : ℝ) : ℝ := (m - 2) / (m - 1)
def multiplier (m : ℝ) : ℝ := clockFactor m * spatialFactor m ^ 3

theorem multiplier_bounds {m : ℝ} (hm : 2 ≤ m) :
    0 ≤ multiplier m ∧ multiplier m < 1 := by
  have ha : 0 < clockFactor m := div_pos (by linarith) (by linarith)
  have hb : 0 ≤ spatialFactor m := div_nonneg (by linarith) (by linarith)
  have ha' : clockFactor m < 1 := (div_lt_one (by linarith : 0 < m - 1 / 2)).mpr (by linarith)
  have hb' : spatialFactor m ≤ 1 := (div_le_one (by linarith : 0 < m - 1)).mpr (by linarith)
  exact ⟨mul_nonneg ha.le (pow_nonneg hb _),
    lt_of_le_of_lt (mul_le_of_le_one_right ha.le (pow_le_one₀ hb hb')) ha'⟩

theorem reset_multiplier : multiplier 2 = 0 := by
  simp [multiplier, spatialFactor]

/-- Equation (4) in residual coordinates. The three arguments are the
half, full and three-halves clock residuals after one affine subtraction. -/
theorem clock_secant {m x y z : ℝ} (hm : 2 ≤ m)
    (hz : z ≤ (1 - 1 / (2 * (m - 1))) * y) :
    y ≤ clockFactor m * (x - (x + z - 2 * y)) := by
  have hp : 0 < 2 * (m - 1) := by linarith
  have h := mul_le_mul_of_nonneg_right hz hp.le
  have he : (1 - 1 / (2 * (m - 1))) * y * (2 * (m - 1)) =
      (2 * (m - 1) - 1) * y := by
    rw [mul_right_comm, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  rw [he] at h
  unfold clockFactor
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < m - 1 / 2)]
  linarith

/-- Three successive spatial interpolations. The long endpoints need
only have nonpositive residual, and the weight may be zero. -/
theorem spatial_secants {b s₀ s₁ s₂ s₃ d₁ d₂ d₃ : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hd₁ : d₁ ≤ 0) (hd₂ : d₂ ≤ 0) (hd₃ : d₃ ≤ 0)
    (h₁ : s₁ ≤ b * s₀ + (1 - b) * d₁)
    (h₂ : s₂ ≤ b * s₁ + (1 - b) * d₂)
    (h₃ : s₃ ≤ b * s₂ + (1 - b) * d₃) :
    s₃ ≤ b ^ 3 * s₀ := by
  have step {x y d : ℝ} (h : y ≤ b * x + (1 - b) * d) (hd : d ≤ 0) :
      y ≤ b * x := h.trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb') hd))
  calc
    s₃ ≤ b * s₂ := step h₃ hd₃
    _ ≤ b * (b * s₁) := mul_le_mul_of_nonneg_left (step h₂ hd₂) hb
    _ ≤ b * (b * (b * s₀)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (step h₁ hd₁) hb) hb
    _ = b ^ 3 * s₀ := by ring

/-- Equation (3) for raw clocks x,y,z,g and scaled long logs p,q.
The two intermediate spatial values and three endpoints are residuals. -/
theorem pressure_step {m x y z g p q u v d₁ d₂ d₃ : ℝ}
    (hm : 2 ≤ m) (ht : z - 3 * p / 2 ≤ (1 - 1 / (2 * (m - 1))) * (y - p))
    (hd₁ : d₁ ≤ 0) (hd₂ : d₂ ≤ 0) (hd₃ : d₃ ≤ 0)
    (h₁ : u ≤ spatialFactor m * (y - p) + (1 - spatialFactor m) * d₁)
    (h₂ : v ≤ spatialFactor m * u + (1 - spatialFactor m) * d₂)
    (h₃ : g - 8 * p ≤ spatialFactor m * v + (1 - spatialFactor m) * d₃) :
    2 * g - q + 2 * multiplier m * (x + z - 2 * y) ≤
      multiplier m * (2 * x - p) + 16 * (p - q / 16) := by
  have hb : 0 ≤ spatialFactor m := div_nonneg (by linarith) (by linarith)
  have hb' : spatialFactor m ≤ 1 := (div_le_one (by linarith : 0 < m - 1)).mpr (by linarith)
  have hs := spatial_secants hb hb' hd₁ hd₂ hd₃ h₁ h₂ h₃
  have hc := clock_secant (x := x - p / 2) hm ht
  have h := hs.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg hb 3))
  unfold multiplier
  linarith only [h]

/-- A common weighted telescope for both ways of accumulating (3).
The note's index 1 corresponds to index 0 here. -/
theorem weighted_telescope (R θ a Δ w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i ≤ n, 0 ≤ w i)
    (h : ∀ i < n, R (i + 1) + 2 * a i * θ i ≤ a i * R i + 16 * Δ i) :
    w n * R n + (∑ i ∈ range n, ((w i - w (i + 1) * a i) * R i +
      2 * (w (i + 1) * a i) * θ i)) ≤
        w 0 * R 0 + 16 * ∑ i ∈ range n, w (i + 1) * Δ i := by
  have hs : (∑ i ∈ range n, ((w (i + 1) * R (i + 1) - w i * R i) +
      ((w i - w (i + 1) * a i) * R i + 2 * (w (i + 1) * a i) * θ i))) ≤
      ∑ i ∈ range n, 16 * (w (i + 1) * Δ i) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    linarith only [mul_le_mul_of_nonneg_left (h i hi') (hw (i + 1) hi')]
  rw [sum_add_distrib, sum_range_sub (fun i => w i * R i), ← mul_sum] at hs
  linarith only [hs]

/-- Equation (8). The vanishing first multiplier cancels the entire
initial value, regardless of its size. -/
theorem cumulative_sum (R θ a Δ : ℕ → ℝ) (n : ℕ) (ha : a 0 = 0)
    (h : ∀ i < n + 1, R (i + 1) + 2 * a i * θ i ≤ a i * R i + 16 * Δ i) :
    R (n + 1) + (∑ i ∈ range n, ((1 - a (i + 1)) * R (i + 1) +
        2 * a (i + 1) * θ (i + 1))) ≤ 16 * ∑ i ∈ range (n + 1), Δ i := by
  have hs := weighted_telescope R θ a Δ (fun _ => 1) (n + 1) (fun _ _ => zero_le_one) h
  simp only [one_mul] at hs
  rw [sum_range_succ'] at hs
  simp only [ha, sub_zero, one_mul, mul_zero, zero_mul, add_zero] at hs
  linarith only [hs]

def tailWeight (a : ℕ → ℝ) (n j : ℕ) : ℝ := ∏ i ∈ Ico j n, a i

/-- Equation (6) with the exact products, including the zero multiplier. -/
theorem discounted_sum (R θ a Δ : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (ha : ∀ i < n, 0 ≤ a i) (hz : a 0 = 0)
    (h : ∀ i < n, R (i + 1) + 2 * a i * θ i ≤ a i * R i + 16 * Δ i) :
    R n + (∑ i ∈ range n, 2 * tailWeight a n i * θ i)
      ≤ 16 * ∑ i ∈ range n, tailWeight a n (i + 1) * Δ i := by
  have hw (i : ℕ) (_ : i ≤ n) : 0 ≤ tailWeight a n i :=
    prod_nonneg fun j hj => ha j (mem_Ico.mp hj).2
  have hstep (i : ℕ) (hi : i < n) :
      tailWeight a n (i + 1) * a i = tailWeight a n i := by
    rw [tailWeight, tailWeight, prod_eq_prod_Ico_succ_bot hi, mul_comm]
  have hzero : tailWeight a n 0 = 0 := by rw [← hstep 0 hn, hz, mul_zero]
  have hend : tailWeight a n n = 1 := by simp [tailWeight]
  have hs := weighted_telescope R θ a Δ (tailWeight a n) n hw h
  rw [hzero, hend, zero_mul, zero_add, one_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  apply congrArg (fun z => R n + z)
  refine sum_congr rfl ?_
  intro i hi
  rw [hstep i (mem_range.mp hi), sub_self, zero_mul, zero_add]

/-- A bound on the full discounted cost controls the contribution from
every intermediate residual, using nonnegativity of the second differences. -/
theorem discounted_prefix (R θ a Δ : ℕ → ℝ) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (ha : ∀ i < n, 0 ≤ a i) (hz : a 0 = 0)
    (ht : ∀ i < n, 0 ≤ θ i) (hd : ∀ i < n, 0 ≤ Δ i)
    (h : ∀ i < n, R (i + 1) + 2 * a i * θ i ≤ a i * R i + 16 * Δ i) :
    tailWeight a n j * R j ≤ 16 * ∑ i ∈ range n, tailWeight a n (i + 1) * Δ i := by
  have hw (i : ℕ) : 0 ≤ tailWeight a n i :=
    prod_nonneg fun l hl => ha l (mem_Ico.mp hl).2
  have hzero : tailWeight a n 0 = 0 := by
    rw [tailWeight, prod_eq_prod_Ico_succ_bot hn, hz, zero_mul]
  have hs := weighted_telescope R θ a Δ (tailWeight a n) j (fun i _ => hw i)
    (fun i hi => h i (lt_of_lt_of_le hi hj))
  rw [hzero, zero_mul, zero_add] at hs
  refine le_trans (le_trans (le_add_of_nonneg_right ?_) hs) ?_
  · apply sum_nonneg
    intro i hi
    have hin := lt_of_lt_of_le (mem_range.mp hi) hj
    have he : tailWeight a n (i + 1) * a i = tailWeight a n i := by
      rw [tailWeight, tailWeight, prod_eq_prod_Ico_succ_bot hin, mul_comm]
    rw [he, sub_self, zero_mul, zero_add]
    exact mul_nonneg (mul_nonneg (by norm_num) (hw i)) (ht i hin)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj) fun i hi _ =>
      mul_nonneg (hw (i + 1)) (hd i (mem_range.mp hi))

/-- Finite version of (5) on a final segment with tail weights at least
one half. No consistency of the selected index across cutoffs is needed. -/
theorem discounted_selection (R Y θ a Δ : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (ha : ∀ i < n, 0 ≤ a i) (hz : a 0 = 0)
    (ht : ∀ i < n, 0 ≤ θ i) (hd : ∀ i < n, 0 ≤ Δ i)
    (hr : ∀ i ≤ n, 0 ≤ R i) (hy : ∀ i < n, Y i ≤ R i)
    (h : ∀ i < n, R (i + 1) + 2 * a i * θ i ≤ a i * R i + 16 * Δ i)
    (s : Finset ℕ) (hs : s ⊆ range n) (hne : s.Nonempty)
    (hw : ∀ i ∈ s, 1 / 2 ≤ tailWeight a n i)
    {C ε : ℝ} (hc : 16 * (∑ i ∈ range n, tailWeight a n (i + 1) * Δ i) ≤ C)
    (hsize : C ≤ s.card * ε) :
    ∃ i ∈ s, Y i ≤ 2 * C ∧ θ i ≤ ε := by
  have htotal := (discounted_sum R θ a Δ n hn ha hz h).trans hc
  have hsub : (∑ i ∈ s, 2 * tailWeight a n i * θ i) ≤
      ∑ i ∈ range n, 2 * tailWeight a n i * θ i := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro i hi _
    have hp : 0 ≤ tailWeight a n i := prod_nonneg fun l hl => ha l (mem_Ico.mp hl).2
    exact mul_nonneg (mul_nonneg (by norm_num) hp) (ht i (mem_range.mp hi))
  by_contra! bad
  have hgt : (∑ _i ∈ s, ε) < ∑ i ∈ s, 2 * tailWeight a n i * θ i := by
    apply sum_lt_sum_of_nonempty hne
    intro i hi
    have hin := mem_range.mp (hs hi)
    have hbound := (discounted_prefix R θ a Δ hn hin.le ha hz ht hd h).trans hc
    have hY : Y i ≤ 2 * C := by
      linarith [hy i hin, mul_le_mul_of_nonneg_right (hw i hi) (hr i hin.le)]
    linarith [bad i hi hY, mul_le_mul_of_nonneg_right (hw i hi) (ht i hin)]
  rw [sum_const, nsmul_eq_mul] at hgt
  linarith only [hgt, hsub, htotal, hr n le_rfl, hsize]

/-- The cost test on the selected tail of the unweighted sum (8). -/
theorem cumulative_selection {ι : Type*} (s : Finset ι) (R Y θ a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hr : ∀ i ∈ s, 0 ≤ R i)
    (hy : ∀ i ∈ s, Y i ≤ R i) (ht : ∀ i ∈ s, 0 ≤ θ i)
    {M ε : ℝ} (hm : ∀ i ∈ s, M * (1 - a i) ≤ 2 * a i * ε)
    (hc : (∑ i ∈ s, ((1 - a i) * R i + 2 * a i * θ i)) <
      M * ∑ i ∈ s, (1 - a i)) :
    ∃ i ∈ s, Y i ≤ M ∧ θ i ≤ ε := by
  by_contra! bad
  rw [mul_sum] at hc
  apply not_le_of_gt hc
  apply sum_le_sum
  intro i hi
  have h₁ := sub_nonneg.mpr (ha i hi).2
  have h₂ : 0 ≤ 2 * a i := mul_nonneg (by norm_num) (ha i hi).1
  by_cases hY : Y i ≤ M
  · linarith [hm i hi, mul_le_mul_of_nonneg_left (bad i hi hY).le h₂,
      mul_nonneg h₁ (hr i hi)]
  · linarith [mul_le_mul_of_nonneg_left ((not_le.mp hY).le.trans (hy i hi)) h₁,
      mul_nonneg h₂ (ht i hi)]

/-- For the default clocks the losses are bounded above and below by
harmonic weights, as required by the unweighted test. -/
theorem harmonic_loss {x : ℝ} (hx : 1 ≤ x) :
    1 / x ≤ 1 - multiplier (x + 1) ∧ 1 - multiplier (x + 1) ≤ 7 / (2 * x) := by
  have hp : 0 < x := by linarith
  have he : 1 - multiplier (x + 1) = (7 * x ^ 2 - 6 * x + 2) / (x ^ 2 * (2 * x + 1)) := by
    unfold multiplier clockFactor spatialFactor
    rw [add_sub_cancel_right, show x + 1 - 1 / 2 = (2 * x + 1) / 2 by ring]
    field_simp
    ring
  rw [he]
  constructor
  · field_simp
    nlinarith [sq_nonneg (x - 1)]
  · field_simp
    linarith

/-- One factor of the squared product in (7), with all common powers
kept outside the index ratios. -/
theorem factor_square_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ^ 7 ≤ multiplier (x + 2) ^ 2 * (x + 1) ^ 7 ∧
      multiplier (x + 2) ^ 2 * (x + 1) ^ 6 * (x + 2) ≤ x ^ 6 * (x + 1) := by
  let b := (2 * (x + 1) / (2 * x + 3)) ^ 2
  have hl : x ≤ b * (x + 1) := by
    unfold b
    field_simp
    linarith
  have hu : b * (x + 2) ≤ x + 1 := by
    unfold b
    field_simp
    linarith
  have key : multiplier (x + 2) ^ 2 * (x + 1) ^ 6 = x ^ 6 * b := by
    unfold multiplier clockFactor spatialFactor b
    rw [show x + 2 - 1 = x + 1 by ring, add_sub_cancel_right,
      show x + 2 - 1 / 2 = (2 * x + 3) / 2 by ring]
    field_simp
  rw [pow_succ (x + 1) 6, ← mul_assoc, key, mul_assoc (x ^ 6) b (x + 1),
    mul_assoc (x ^ 6) b (x + 2), pow_succ x 6]
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),
    mul_le_mul_of_nonneg_left hu (by positivity)⟩

def defaultFactor (i : ℕ) : ℝ := multiplier ((i : ℝ) + 2)

/-- The lower bound and the sharper upper bound before replacing
(j + 1) / (n + 1) by 2j / n. Index j here counts already completed steps. -/
theorem tail_square_bounds {j n : ℕ} (h : j ≤ n) :
    (j : ℝ) ^ 7 ≤ tailWeight defaultFactor n j ^ 2 * (n : ℝ) ^ 7 ∧
    tailWeight defaultFactor n j ^ 2 * (n : ℝ) ^ 6 * (n + 1 : ℝ) ≤
      (j : ℝ) ^ 6 * (j + 1 : ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp [tailWeight]
  | succ n hj ih =>
    let w := tailWeight defaultFactor n j
    have hw : tailWeight defaultFactor (n + 1) j = w * defaultFactor n :=
      prod_Ico_succ_top hj defaultFactor
    obtain ⟨hl, hu⟩ := factor_square_bounds (Nat.cast_nonneg (α := ℝ) n)
    rw [hw, mul_pow, Nat.cast_succ]
    constructor
    · calc
        (j : ℝ) ^ 7 ≤ w ^ 2 * (n : ℝ) ^ 7 := ih.1
        _ ≤ w ^ 2 * (defaultFactor n ^ 2 * (n + 1 : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_left hl (sq_nonneg w)
        _ = _ := by ring
    · calc
        _ = w ^ 2 * (defaultFactor n ^ 2 * (n + 1 : ℝ) ^ 6 * (n + 2 : ℝ)) := by ring
        _ ≤ w ^ 2 * ((n : ℝ) ^ 6 * (n + 1 : ℝ)) := mul_le_mul_of_nonneg_left hu (sq_nonneg w)
        _ = w ^ 2 * (n : ℝ) ^ 6 * (n + 1 : ℝ) := by ring
        _ ≤ _ := ih.2

/-- The exact squared estimate in (7) after clearing the common denominator. -/
theorem squared_weight {j n : ℕ} (hj : 1 ≤ j) (h : j ≤ n) :
    (j : ℝ) ^ 7 ≤ tailWeight defaultFactor n j ^ 2 * (n : ℝ) ^ 7 ∧
    tailWeight defaultFactor n j ^ 2 * (n : ℝ) ^ 7 ≤ 2 * (j : ℝ) ^ 7 := by
  obtain ⟨hl, hu⟩ := tail_square_bounds h
  have hp : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hw : 0 ≤ tailWeight defaultFactor n j ^ 2 * (n : ℝ) ^ 6 := by positivity
  refine ⟨hl, ?_⟩
  linarith only [hu, hw, mul_le_mul_of_nonneg_right hp (show 0 ≤ (j : ℝ) ^ 6 by positivity)]

/-- The last tenth of the steps in the weighted test has weight at
least one half. -/
theorem final_tenth {j n : ℕ} (hn : 0 < n) (h : j ≤ n) (hj : 9 * n ≤ 10 * j) :
    1 / 2 ≤ tailWeight defaultFactor n j := by
  have hp : 0 < (n : ℝ) ^ 7 := by positivity
  have hr : (9 : ℝ) * n ≤ 10 * j := by exact_mod_cast hj
  have hq : (9 / 10 : ℝ) * n ≤ j := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 9 / 10 * n) hq 7
  rw [mul_pow] at hpow
  have hw : 0 ≤ tailWeight defaultFactor n j := by
    apply prod_nonneg
    intro i _
    exact (multiplier_bounds (by linarith [Nat.cast_nonneg (α := ℝ) i] :
      (2:ℝ) ≤ (i : ℝ) + 2)).1
  by_contra! hbad
  have hsq := pow_lt_pow_left₀ hbad hw (by decide : 2 ≠ 0)
  linarith only [hp, hpow, (tail_square_bounds h).1, mul_lt_mul_of_pos_right hsq hp]

end UnifiedTheory.Audit.WilsonCumulativePressure
