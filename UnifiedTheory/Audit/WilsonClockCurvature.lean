/-
Finite estimates for WILSON_CLOCK_CURVATURE.md and WILSON_LOCAL_CLOCK.md. The pressure comparisons,
the convexity input and the existence of a common extraction are analytic
inputs. The pressure, geometric and curvature terms below are real scalars.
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
namespace UnifiedTheory.Audit.WilsonClockCurvature

/-- The ratio of physical sides Lᵢ/Lⱼ. -/
def dyad (j i : ℕ) : ℝ := (2 : ℝ) ^ i / 2 ^ j

theorem dyad_pos (j i : ℕ) : 0 < dyad j i := by
  unfold dyad
  positivity

/-- Remove the three finite sides, using (4) once per side. -/
theorem directional_sum {B p₁ p₂ c q t : ℝ}
    (h₁ : p₁ ≤ B) (h₂ : p₂ - p₁ ≤ B)
    (hc : c - p₂ ≤ B) (hq : q - p₂ ≤ B / t ^ 2) :
    c ≤ 3 * B ∧ q ≤ 2 * B + B / t ^ 2 := by
  constructor <;> linarith

theorem cube_cost {B c X Y : ℝ} (hc : c ≤ 3 * B) (h : Y - X ≤ 15 * c) :
    Y - X ≤ 45 * B := by
  linarith

theorem anchor_cost {B c t X F : ℝ} (ht' : t ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 3 * B) (h : F - X ≤ (t - 1) * c) :
    F - X ≤ 3 * B := by
  have := mul_le_of_le_one_left hc (show t - 1 ≤ 1 by linarith)
  exact h.trans (this.trans hc')

/-- Sum over the added spatial volumes in the three successive doublings. -/
theorem spatial_cost {t B q F₀ F₁ F₂ F₃ : ℝ} (ht : 0 < t)
    (hq : q ≤ 2 * B + B / t ^ 2)
    (h₁ : F₁ - F₀ ≤ t * q) (h₂ : F₂ - F₁ ≤ 2 * t * q)
    (h₃ : F₃ - F₂ ≤ 4 * t * q) :
    F₃ - F₀ ≤ 7 * (2 * t + 1 / t) * B := by
  calc
    _ ≤ 7 * t * q := by linarith only [h₁, h₂, h₃]
    _ ≤ 7 * t * (2 * B + B / t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by field_simp

/-- The inverse time cost retains the dyadic weight after rescaling. -/
theorem weighted_step {a R t B F G : ℝ} {j i : ℕ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (ht : t ≤ 2)
    (hratio : a / t = dyad j i / R)
    (h : G - F ≤ 7 * (2 * t + 1 / t) * B) :
    a * (G - F) ≤ 28 * a * B + 7 / R * (dyad j i * B) := by
  calc
    _ ≤ a * (7 * (2 * t + 1 / t) * B) := mul_le_mul_of_nonneg_left h ha
    _ = 14 * a * B * t + 7 * (a / t) * B := by ring
    _ ≤ 14 * a * B * 2 + 7 * (a / t) * B :=
      add_le_add_left (mul_le_mul_of_nonneg_left ht (by positivity)) _
    _ = _ := by rw [hratio]; ring

/-- Telescoping (7), including the change from cube logs X to fixed-clock
logs F at m. At i=m the anchor uses 3 of the 45 available units. -/
theorem history_cost (X F B : ℕ → ℝ) {k m j : ℕ} {a R : ℝ}
    (hkm : k ≤ m) (hmj : m < j) (ha : 0 ≤ a) (hR : 0 < R)
    (hB : ∀ i ∈ Ico k j, 0 ≤ B i)
    (hX : ∀ i ∈ Ico k m, X (i + 1) - X i ≤ 45 * B i)
    (hanchor : F m - X m ≤ 3 * B m)
    (hF : ∀ i ∈ Ico m j, a * (F (i + 1) - F i) ≤
      28 * a * B i + 7 / R * (dyad j i * B i)) :
    a * F j ≤ a * X k + 45 * a * (∑ i ∈ Ico k j, B i) +
      7 / R * ∑ i ∈ Ico k j, dyad j i * B i := by
  let Y (i : ℕ) := if i ≤ m then X i else F i
  have hkj := hkm.trans hmj.le
  have tel : ∀ n, k ≤ n → (∑ i ∈ Ico k n, (a * Y (i + 1) - a * Y i)) =
      a * Y n - a * Y k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring
  have step (i : ℕ) (hi : i ∈ Ico k j) :
      a * Y (i + 1) - a * Y i ≤ 45 * a * B i + 7 / R * (dyad j i * B i) := by
    obtain ⟨hki, hij⟩ := mem_Ico.mp hi
    have hb := hB i hi
    rcases lt_trichotomy i m with hlt | heq | hgt
    · have hw : 0 ≤ 7 / R * (dyad j i * B i) :=
        mul_nonneg (by positivity) (mul_nonneg (dyad_pos j i).le hb)
      simp only [Y, if_pos hlt.le, if_pos (show i + 1 ≤ m from hlt)]
      linarith only [hw, mul_le_mul_of_nonneg_left (hX i (mem_Ico.mpr ⟨hki, hlt⟩)) ha]
    · subst i
      simp only [Y, if_pos le_rfl, if_neg (Nat.not_succ_le_self m)]
      linarith only [hF m (mem_Ico.mpr ⟨le_rfl, hmj⟩), mul_le_mul_of_nonneg_left hanchor ha,
        mul_nonneg ha hb]
    · simp only [Y, if_neg (not_le.mpr hgt), if_neg (not_le.mpr (Nat.lt_succ_of_lt hgt))]
      linarith only [hF i (mem_Ico.mpr ⟨hgt.le, hij⟩), mul_nonneg ha hb]
  have hs := sum_le_sum step
  rw [tel j hkj, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  simp only [Y, if_pos hkm, if_neg (not_le.mpr hmj)] at hs
  linarith only [hs]

/-- The last clock of the curvature has nonnegative bulk-subtracted log. -/
theorem recover_trace {a R F G H θ X U V : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hθ : θ = F - 2 * G + H)
    (hG : a * G ≤ a * X + 45 * a * U + 7 / R * V) :
    a * F ≤ a * θ + 2 * a * X + 90 * a * U + 14 / R * V := by
  rw [hθ, show 14 / R = 2 * (7 / R) by ring]
  linarith only [hG, mul_nonneg ha hH]

/-- The one-sided energy loss variant needs just one copy of (7). -/
theorem recover_energy {a R F G D X U V : ℝ} (ha : 0 ≤ a)
    (hD : F - G ≤ (R - 1) * D)
    (hG : a * G ≤ a * X + 45 * a * U + 7 / R * V) :
    a * F ≤ (R - 1) * a * D + a * X + 45 * a * U + 7 / R * V := by
  linarith only [hG, mul_le_mul_of_nonneg_left hD ha]

/-- Total geometric weight after rescaling Bᵢ by the index i. -/
def geometric (k j : ℕ) : ℝ := ∑ i ∈ Ico k j, (j : ℝ) / i * dyad j i

theorem geometric_step {k j : ℕ} (hk : 0 < k) (hkj : k ≤ j) :
    geometric k (j + 1) = ((j : ℝ) + 1) / (2 * j) * (geometric k j + 1) := by
  have hj := hk.trans_le hkj
  have hj' : 0 < (j : ℝ) := by positivity
  unfold geometric
  rw [sum_Ico_succ_top hkj, mul_add, mul_sum]
  push_cast
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    have hi' : 0 < i := hk.trans_le (mem_Ico.mp hi).1
    unfold dyad
    rw [pow_succ]
    field_simp
  · unfold dyad
    rw [pow_succ]
    field_simp

theorem geometric_one_step {x : ℝ} (hx : 4 ≤ x) :
    (x + 1) / (2 * x) * ((1 + 6 / x) + 1) ≤ 1 + 6 / (x + 1) := by
  have hx' : 0 < x := by linarith
  field_simp
  nlinarith only [hx, sq_nonneg (x - 4)]

theorem geometric_upper {k j : ℕ} (hk : 0 < k) (hj : 4 ≤ j) :
    geometric k j ≤ 1 + 6 / (j : ℝ) := by
  have hsub : geometric k j ≤ geometric 1 j := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact Ico_subset_Ico hk le_rfl
    · intro i _ _
      exact mul_nonneg (by positivity) (dyad_pos j i).le
  refine hsub.trans ?_
  clear hsub
  induction j, hj using Nat.le_induction with
  | base =>
    norm_num [geometric, dyad, sum_Ico_eq_sum_range, sum_range_succ]
  | succ j hj ih =>
    have hj' : 4 ≤ (j : ℝ) := by exact_mod_cast hj
    rw [geometric_step (by decide) (by omega), Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left ih 1) (by positivity)).trans
      (geometric_one_step hj')

/-- The matching geometric lower bound costs just the omitted tail. -/
theorem geometric_lower {k j : ℕ} (hkj : k ≤ j) (hk : 0 < k) :
    1 - dyad j k ≤ geometric k j := by
  induction j, hkj using Nat.le_induction with
  | base =>
    simp [geometric, dyad]
  | succ j hkj ih =>
    rw [geometric_step hk hkj]
    have hj : 0 < j := hk.trans_le hkj
    have hh : (1 / 2 : ℝ) ≤ ((j : ℝ) + 1) / (2 * j) := by
      field_simp
      linarith
    have hpos : 0 ≤ geometric k j := sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (dyad_pos j i).le
    have heq : dyad (j + 1) k = dyad j k / 2 := by
      unfold dyad
      rw [pow_succ]
      field_simp
    rw [heq]
    linarith only [ih, mul_le_mul_of_nonneg_right hh (show 0 ≤ geometric k j + 1 by positivity)]

def row (a R : ℝ) (j i : ℕ) : ℝ :=
  (j : ℝ) / i * (90 * a + 14 / R * dyad j i)

theorem row_nonneg {a R : ℝ} (j i : ℕ) (ha : 0 ≤ a) (hR : 0 < R) :
    0 ≤ row a R j i := by
  have hd := dyad_pos j i
  unfold row
  positivity

/-- Rescale the finite recurrence from Bᵢ to i Bᵢ. -/
theorem rescale (B : ℕ → ℝ) {k j : ℕ} {a R θ X : ℝ} (hk : 0 < k)
    (hB : B j ≤ a * θ + 2 * a * X + 90 * a * (∑ i ∈ Ico k j, B i) +
      14 / R * ∑ i ∈ Ico k j, dyad j i * B i) :
    j * B j ≤ j * a * (θ + 2 * X) +
      ∑ i ∈ Ico k j, row a R j i * (i * B i) := by
  refine (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) j)).trans ?_
  rw [show (∑ i ∈ Ico k j, row a R j i * (i * B i)) =
          ∑ i ∈ Ico k j, ((j : ℝ) * (90 * a) * B i +
            (j : ℝ) * (14 / R) * (dyad j i * B i)) from ?_]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact le_of_eq (by ring)
  · apply sum_congr rfl
    intro i hi
    have hi' : 0 < i := hk.trans_le (mem_Ico.mp hi).1
    unfold row
    field_simp

/-- A finite upper bound on the total coefficients of all earlier terms. -/
theorem row_sum_bound {k j : ℕ} {a R : ℝ} (hk : 0 < k) (hj : 4 ≤ j) (hR : 0 < R) :
    (∑ i ∈ Ico k j, row a R j i) ≤
      90 * j * a * (∑ i ∈ Ico k j, 1 / (i : ℝ)) + 14 / R * (1 + 6 / j) := by
  refine le_trans (b := 90 * j * a * (∑ i ∈ Ico k j, 1 / (i : ℝ)) +
      14 / R * geometric k j) ?_
      (add_le_add_right (mul_le_mul_of_nonneg_left (geometric_upper hk hj) (by positivity)) _)
  unfold geometric
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold row
  exact le_of_eq (by ring)

/-- Uniform control by the larger of a finite prefix cap and the source
divided by the unused row mass. The same C and ρ may be used on the tail. -/
theorem bounded_history (b src : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    {k n : ℕ} {M C ρ : ℝ} (hm : 0 ≤ M) (hroom : C ≤ (1 - ρ) * M)
    (hpref : ∀ j < n, b j ≤ M)
    (hs : ∀ j ≥ n, src j ≤ C)
    (hw : ∀ j ≥ n, ∀ i ∈ Ico k j, 0 ≤ w j i)
    (hr : ∀ j ≥ n, (∑ i ∈ Ico k j, w j i) ≤ ρ)
    (h : ∀ j ≥ n, b j ≤ src j + ∑ i ∈ Ico k j, w j i * b i) :
    ∀ j, b j ≤ M := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j n with hsml | hj
    · exact hpref j hsml
    have hu : (∑ i ∈ Ico k j, w j i * b i) ≤ ∑ i ∈ Ico k j, w j i * M :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (ih i (mem_Ico.mp hi).2) (hw j hj i hi)
    rw [← sum_mul] at hu
    linarith only [hu, h j hj, hs j hj, hroom, mul_le_mul_of_nonneg_right (hr j hj) hm]

/-- The finite prefix can be retained explicitly while bounding the tail
by an eventual upper bound U on b. -/
theorem split_history (b w : ℕ → ℝ) {k n j : ℕ} {src U : ℝ}
    (hkn : k ≤ n) (hnj : n ≤ j)
    (hw : ∀ i ∈ Ico n j, 0 ≤ w i) (hU : ∀ i ∈ Ico n j, b i ≤ U)
    (h : b j ≤ src + ∑ i ∈ Ico k j, w i * b i) :
    b j ≤ src + (∑ i ∈ Ico k n, w i * b i) + (∑ i ∈ Ico n j, w i) * U := by
  rw [← sum_Ico_consecutive _ hkn hnj, ← add_assoc] at h
  rw [sum_mul]
  exact h.trans (add_le_add_right (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hU i hi) (hw i hi)) _)

/-- The terminal scalar inequality after taking the limsup. -/
theorem absorb {b d α : ℝ} (hα : α < 1) (h : b ≤ d + α * b) :
    b ≤ d / (1 - α) := by
  rw [le_div_iff₀ (sub_pos.mpr hα)]
  linarith

theorem curvature_threshold {b θ R : ℝ} (hR : 14 < R)
    (hθ : θ ≤ 4 / 9 * (1 - 14 / R)) (h : b ≤ θ + 14 / R * b) :
    b ≤ 4 / 9 := by
  have ha := (div_lt_one (by linarith : 0 < R)).mpr hR
  exact (absorb ha h).trans ((div_le_iff₀ (sub_pos.mpr ha)).mpr hθ)

theorem curvature_28 {b θ : ℝ} (hθ : θ ≤ 2 / 9) (h : b ≤ θ + 14 / 28 * b) :
    b ≤ 4 / 9 :=
  curvature_threshold (by norm_num : (14 : ℝ) < 28) (hθ.trans (by norm_num)) h

theorem energy_14 {b D : ℝ} (hD : D ≤ 2 / 117) (h : b ≤ 13 * D + 7 / 14 * b) :
    b ≤ 4 / 9 := by
  linarith

/-- The residual g is convex and t g(t) is nonincreasing.
This interpolation uses s, 3s/2, 2s and 3s. -/
theorem middle_clock {a h b c : ℝ} (hinv : 3 * h ≤ 2 * a)
    (hsec : 3 * b ≤ 2 * h + c) :
    b ≤ 4 / 9 * a + 1 / 3 * c := by
  linarith

/-- The linear part of the elongated top exponent cancels. Keep the
middle residual at the initial length to save eight units of aspect. -/
theorem long_curvature {m a b c y₁ y₂ y₃ F θ : ℝ}
    (hm : 1 ≤ m) (hc : 0 ≤ c) (hy₁ : 0 ≤ y₁) (hy₃ : 0 ≤ y₃)
    (hy₂ : y₂ ≤ F - b)
    (hb : b ≤ 4 / 9 * a + 1 / 3 * c)
    (hθ : θ = m * (a - 2 * b + c) + y₁ - 2 * y₂ + y₃) :
    (m + 8) / 9 * a ≤ θ + 2 * F := by
  have step := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm)
  have hmc := mul_nonneg (show 0 ≤ m + 2 by linarith) hc
  linarith only [step, hmc, hy₁, hy₂, hy₃, hθ]

theorem remove_plane {a B g p : ℝ} (h : a * g = B - a ^ 2 * p)
    (hp : p ≤ 2 * B) : (1 - 2 * a ^ 2) * B ≤ a * g := by
  linarith only [h, mul_le_mul_of_nonneg_left hp (sq_nonneg a)]

/-- Assembly of the long-box recurrence before passing to upper limits. -/
theorem long_history {a B g m θ F X U V : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (hg : (1 - 2 * a ^ 2) * B ≤ a * g)
    (hθ : (m + 8) / 9 * g ≤ θ + 2 * F)
    (hF : a * F ≤ a * X + 45 * a * U + 7 / 2 * V) :
    (m + 8) / 9 * (1 - 2 * a ^ 2) * B ≤
       a * θ + 2 * a * X + 90 * a * U + 7 * V := by
  have he := mul_le_mul_of_nonneg_left hg (show 0 ≤ (m + 8) / 9 by linarith)
  linarith only [he, hF, mul_le_mul_of_nonneg_left hθ ha]

theorem long_threshold {m b d : ℝ} (hm : 55 < m)
    (hd : d ≤ 4 * (m - 55) / 81)
    (h : (m + 8) / 9 * b ≤ d + 7 * b) : b ≤ 4 / 9 := by
  by_contra! hbad
  have := mul_pos (sub_pos.mpr hm) (sub_pos.mpr hbad)
  linarith

theorem long_64 {b d : ℝ} (hd : d ≤ 4 / 9)
    (h : 8 * b ≤ d + 7 * b) : b ≤ 4 / 9 := by
  linarith


/-- Fixed aspect 1/2. Keeping the first pressure in the bound on the
second sharpens the lower bound after the planar subtraction. -/
theorem local_residual {p₁ p₂ B g : ℝ}
    (h₁ : p₁ ≤ B) (h₂ : p₂ ≤ B + 3 / 4 * p₁)
    (hg : g = 2 * B - p₂ / 2) : 9 / 8 * B ≤ g := by
  linarith

/-- Cancellation of the common linear term in the three clock logs.
Here L denotes the last clock, a factor 2R−1 times the first clock. -/
theorem local_cancellation {m R p F₁ Fᵣ Fₗ g gᵣ gₗ y₁ yᵣ yₗ : ℝ}
    (h₁ : F₁ = m * (g + p) + y₁)
    (hᵣ : Fᵣ = m * (gᵣ + R * p) + yᵣ)
    (hₗ : Fₗ = m * (gₗ + (2 * R - 1) * p) + yₗ) :
    F₁ - 2 * Fᵣ + Fₗ = m * (g - 2 * gᵣ + gₗ) + y₁ - 2 * yᵣ + yₗ := by
  rw [h₁, hᵣ, hₗ]
  ring

/-- At the middle clock 7s the inverse time bound alone suffices. -/
theorem local_seven {m B X c g g₇ g₁₃ y₁ y₇ y₁₃ Ξ : ℝ}
    (hm : 1 ≤ m) (hg : 9 / 8 * B ≤ g)
    (h₇ : 7 * g₇ ≤ g) (h₁₃ : 0 ≤ g₁₃)
    (hy₁ : 0 ≤ y₁) (hy₁₃ : 0 ≤ y₁₃)
    (hy₇ : y₇ ≤ X + 5 / 2 * c) (hc : c ≤ 3 * B)
    (hΞ : Ξ = m * (g - 2 * g₇ + g₁₃) + y₁ - 2 * y₇ + y₁₃) :
    (45 * m / 56 - 15) * B ≤ Ξ + 2 * X := by
  have hl : 45 / 56 * B ≤ g - 2 * g₇ + g₁₃ := by linarith only [hg, h₇, h₁₃]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ m by linarith),
    hy₁, hy₁₃, hy₇, hc, hΞ]

/-- Divide the seven-clock estimate by m and rescale by the dyadic
index. Both finite-size corrections retain the factor j/m. -/
theorem local_seven_rescale {m j B X Ξ : ℝ} (hm : 1 ≤ m) (hj : 0 ≤ j)
    (h : (45 * m / 56 - 15) * B ≤ Ξ + 2 * X) :
    45 / 56 * (j * B) ≤ j / m * (Ξ + 2 * X + 15 * B) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (show 0 < m by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h hj]

/-- At the middle clock 2s use the convex comparison in middle_clock. -/
theorem local_two {m B X g g₂ g₃ y₁ y₂ y₃ Ξ : ℝ}
    (hm : 1 ≤ m) (hg : 9 / 8 * B ≤ g)
    (h₂ : g₂ ≤ 4 / 9 * g + g₃ / 3) (h₃ : 0 ≤ g₃)
    (hy₁ : 0 ≤ y₁) (hy₃ : 0 ≤ y₃) (hy₂ : y₂ ≤ X)
    (hΞ : Ξ = m * (g - 2 * g₂ + g₃) + y₁ - 2 * y₂ + y₃) :
    m / 8 * B ≤ Ξ + 2 * X := by
  have hl : B / 8 ≤ g - 2 * g₂ + g₃ := by linarith only [hg, h₂, h₃]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ m by linarith),
    hy₁, hy₂, hy₃, hΞ]

theorem local_weight {W : ℝ} (hW : W ≤ 2) : W / 6 ≤ 1 / 3 := by
  linarith

theorem local_seven_threshold {b d : ℝ} (hd : d ≤ 1 / 3)
    (h : 45 * b / 56 ≤ d) : b ≤ 56 / 135 := by
  linarith

theorem local_two_threshold {b θ : ℝ} (hθ : θ ≤ 1 / 20)
    (h : b / 8 ≤ θ) : b ≤ 2 / 5 := by
  linarith

/-- Both clocks leave a strict margin in the fixed-aspect dyadic test. -/
theorem local_constants :
    (2 / 5 : ℝ) < 56 / 135 ∧ (56 / 135 : ℝ) < 32 / 77 ∧
      (231 / 128 : ℝ) * (56 / 135) < 3 / 4 := by
  norm_num

theorem local_margin {b : ℝ} (hb : b ≤ 56 / 135) :
    b < 32 / 77 ∧ 231 / 128 * b < 3 / 4 :=
  ⟨hb.trans_lt local_constants.2.1,
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 231 / 128)).trans_lt
      local_constants.2.2⟩

/-- In units of scale j, the pressure on (1,2,2) is exactly B' / 4. -/
theorem next_residual {B B' p₁ p₂ g : ℝ} (h₁ : p₁ ≤ B' / 4)
    (h₂ : p₂ ≤ B + 3 / 4 * p₁) (hg : g = 2 * B - p₂ / 2) :
    3 / 2 * B - 3 / 32 * B' ≤ g := by
  linarith

theorem next_chords {M p₁ p₂ p₁₂ h₀ h₁ h₂ h₃ : ℝ}
    (h : p₁ ≤ M / 4) (hp : p₂ ≤ M + 3 / 4 * p₁) (hq : p₁₂ ≤ M / 4)
    (ha : h₀ ≤ M + 3 / 4 * p₂) (hb : h₁ ≤ 2 * (M + 3 / 4 * p₁₂))
    (hc : h₂ ≤ M) (hd : h₃ ≤ 121 / 128 * M) :
    (h₀ + h₁ + h₂ + h₃) / 4 ≤ 795 / 512 * M := by
  linarith

/-- Cleared denominators with z = 2R - 1. The intermediate time is z/2. -/
theorem next_chord_gain {z first mid last aux : ℝ}
    (hz : 3 ≤ z) (h₁ : z * aux ≤ 2 * first)
    (h₂ : z * mid ≤ (z - 1) * aux + last) (hl : 0 ≤ last) :
    (z - 2) ^ 2 * first ≤ z ^ 2 * (first - 2 * mid + last) := by
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ z by linarith)
    (show 0 ≤ z - 2 by linarith)) hl
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ z - 1 by linarith),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ z by linarith), h₃]

theorem next_threshold {d b gain : ℝ} (hp : 0 < gain)
    (hd : d ≤ 36 / 53 * gain) (hb : 45 / 32 * gain * b ≤ d) :
    b ≤ 128 / 265 := by
  by_contra! hbad
  linarith only [hd, hb, mul_pos hp (sub_pos.mpr hbad)]

theorem next_integral {b : ℝ} (hb : b ≤ 128 / 265) :
    795 / 512 * b ≤ 3 / 4 := by
  linarith

theorem three_period_signal {w : ℝ} (hw : w ≤ 2592 / 4505) :
    85 / 648 * w ≤ 36 / 53 * ((2 * 2 - 3) / (2 * 2 - 1)) ^ 2 := by
  linarith

end UnifiedTheory.Audit.WilsonClockCurvature
