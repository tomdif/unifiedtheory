/-
Finite scalar steps in WILSON_RESPONSE_WINDOW.md §3. The angle drop,
absolute continuity and the integrated response estimates are inputs.
Index i represents the step from n₀ + 2i to n₀ + 2i + 2.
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
namespace UnifiedTheory.Audit.WilsonResponseWindow

def term (a θ w : ℕ → ℝ) (q : ℝ) (i : ℕ) : ℝ :=
  (a (i + 1) - a i) / w i * min (w i) (max 0 (θ (i + 1) - q + w i))

def offset (a θ w : ℕ → ℝ) (q : ℝ) (N : ℕ) : ℝ :=
  a 0 + ∑ i ∈ range N, term a θ w q i

def Active (θ w : ℕ → ℝ) (q : ℝ) (i : ℕ) : Prop :=
  q - w i < θ (i + 1) ∧ θ (i + 1) < q

variable {a θ w : ℕ → ℝ} {q : ℝ} {N i j : ℕ}

theorem full_term (a : ℕ → ℝ) (hp : 0 < w i) (h : q ≤ θ (i + 1)) :
    term a θ w q i = a (i + 1) - a i := by
  unfold term
  rw [min_eq_left ((show w i ≤ θ (i + 1) - q + w i by linarith).trans
    (le_max_right 0 _)), div_mul_cancel₀ _ hp.ne']

theorem empty_term (a : ℕ → ℝ) (hp : 0 < w i) (h : θ (i + 1) ≤ q - w i) :
    term a θ w q i = 0 := by
  unfold term
  rw [max_eq_left (by linarith), min_eq_right hp.le, mul_zero]

theorem term_bounds (θ : ℕ → ℝ) (q : ℝ) (hp : 0 < w i) (ha : a i ≤ a (i + 1)) :
    0 ≤ term a θ w q i ∧ term a θ w q i ≤ a (i + 1) - a i := by
  have hd := div_nonneg (sub_nonneg.mpr ha) hp.le
  unfold term
  refine ⟨mul_nonneg hd (le_min hp.le (le_max_left _ _)), ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hd).trans_eq
    (div_mul_cancel₀ _ hp.ne')

theorem initial_offset (a : ℕ → ℝ) (hp : ∀ k < N, 0 < w k)
    (h : ∀ k < N, θ (k + 1) ≤ q - w k) :
    offset a θ w q N = a 0 := by
  unfold offset
  rw [sum_eq_zero (fun k hk => empty_term a (hp k (mem_range.mp hk))
    (h k (mem_range.mp hk))), add_zero]

/-- The drop at a common coefficient propagates to every later step. -/
theorem propagate (hp : ∀ k < N, 0 < w k)
    (hstep : ∀ k < N, θ k ≤ q → θ (k + 1) ≤ q - w k)
    (hi : θ i ≤ q) (hij : i ≤ j) (hj : j ≤ N) :
    θ j ≤ q := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    exact (hstep j hj (ih (by omega))).trans (sub_le_self q (hp j hj).le)

/-- The full prefix of the clipped sum telescopes. -/
theorem full_offset (a : ℕ → ℝ) (hp : ∀ k < N, 0 < w k)
    (hstep : ∀ k < N, θ k ≤ q → θ (k + 1) ≤ q - w k)
    (hbad : q < θ N) :
    offset a θ w q N = a N := by
  have hsum : (∑ k ∈ range N, term a θ w q k) =
      ∑ k ∈ range N, (a (k + 1) - a k) := by
    refine sum_congr rfl fun k hk => full_term a (hp k (mem_range.mp hk)) ?_
    by_contra! h
    exact hbad.not_ge (propagate hp hstep h.le (mem_range.mp hk) le_rfl)
  unfold offset
  rw [hsum, sum_range_sub]
  ring

theorem active_unique (hp : ∀ k < N, 0 < w k)
    (hstep : ∀ k < N, θ k ≤ q → θ (k + 1) ≤ q - w k)
    (hi : i < j) (hj : j < N) (h : Active θ w q i) :
    ¬ Active θ w q j :=
  fun h' => h'.1.not_ge (hstep j hj (propagate hp hstep h.2.le hi hj.le))

theorem active_offset (a : ℕ → ℝ) (hp : ∀ k < N, 0 < w k)
    (hstep : ∀ k < N, θ k ≤ q → θ (k + 1) ≤ q - w k)
    (hi : i < N) (h : Active θ w q i) :
    offset a θ w q N = a i + term a θ w q i := by
  have hbad : q < θ i := by
    by_contra! hl
    exact h.1.not_ge (hstep i hi hl)
  have hprefix : offset a θ w q i = a i :=
    full_offset a (fun k hk => hp k (hk.trans hi))
      (fun k hk => hstep k (hk.trans hi)) hbad
  have htail : ∀ m, i + 1 ≤ m → m ≤ N → offset a θ w q m = a i + term a θ w q i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      unfold offset at hprefix ⊢
      rw [sum_range_succ, ← add_assoc, hprefix]
    | succ m hm ih =>
      intro hmn
      have hzero := empty_term a (hp m hmn)
        (hstep m hmn (propagate hp hstep h.2.le hm (by omega)))
      have hsame : offset a θ w q (m + 1) = offset a θ w q m := by
        unfold offset
        rw [sum_range_succ, hzero, add_zero]
      exact hsame.trans (ih (by omega))
  exact htail N hi le_rfl

/-- Localization to the reference coefficient interval on an active step. -/
theorem active_window {β u₀ u₁ : ℝ} (hp : ∀ k < N, 0 < w k)
    (hstep : ∀ k < N, θ k ≤ q → θ (k + 1) ≤ q - w k)
    (hi : i < N) (h : Active θ w q i) (ha : a i ≤ a (i + 1))
    (hb : 0 ≤ β) (hl : u₀ < offset a θ w q N - β)
    (hu : offset a θ w q N - β < u₁) :
    max 0 (a i - u₁) ≤ β ∧ β ≤ a (i + 1) - u₀ := by
  rw [active_offset a hp hstep hi h] at hl hu
  obtain ⟨h₁, h₂⟩ := term_bounds θ q (hp i hi) ha
  exact ⟨max_le hb (by linarith), by linarith⟩

theorem active_indicator : Active θ w q i ↔ θ (i + 1) < q ∧ q < θ (i + 1) + w i := by
  unfold Active
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The angular interval, even truncated to the chosen row, costs at most w. -/
theorem indicator_width {x q₀ q₁ t : ℝ} (ht : 0 ≤ t) :
    max 0 (min q₁ (x + t) - max q₀ x) ≤ t := by
  exact max_le ht (by linarith only [min_le_right q₁ (x + t), le_max_right q₀ x])

/-- First dominate the signed derivative by the nonnegative W. -/
theorem response_excess {A k c d W v : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hd : 0 < d)
    (ha : 0 ≤ A) (hb : A ≤ c * d) (hw : 0 ≤ W) (hv : v ≤ W) :
    max 0 (A / (k * c * d) * v - 1) ≤ max 0 (W - k) / k := by
  have h : A / (k * c * d) ≤ 1 / k := by
    rw [div_le_div_iff₀ (by positivity) hk]
    linarith only [mul_le_mul_of_nonneg_right hb hk.le]
  have h₁ := mul_le_mul_of_nonneg_left hv (show 0 ≤ A / (k * c * d) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h hw
  refine max_le (div_nonneg (le_max_left _ _) hk.le) ?_
  calc
    _ ≤ (1 / k) * W - 1 := by linarith only [h₁, h₂]
    _ = (W - k) / k := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hk.le

theorem clipped_gain {x y u₀ u₁ : ℝ} (hx : x ≤ u₀) (hy : u₁ ≤ y) (hu : u₀ ≤ u₁) :
    min (u₁ - u₀) (max 0 (y - u₀)) - min (u₁ - u₀) (max 0 (x - u₀)) = u₁ - u₀ := by
  rw [max_eq_left (sub_nonpos.mpr hx), min_eq_right (sub_nonneg.mpr hu),
    min_eq_left ((show u₁ - u₀ ≤ y - u₀ by linarith).trans (le_max_right 0 _)), sub_zero]

/-- E is the integrated contribution of a step. A is its coefficient integral
of the positive excess. The cancellation of k uses the angular width k c d. -/
theorem angular_mass (d A E : ℕ → ℝ) {c k q₀ q₁ u₀ u₁ : ℝ} (N : ℕ)
    (hc : 0 < c) (hk : 0 < k)
    (hpass : (q₁ - q₀) * (u₁ - u₀) ≤ ∑ i ∈ range N, E i)
    (hw : ∀ i < N, E i ≤ k * c * d i / k * A i) :
    (q₁ - q₀) / c * (u₁ - u₀) ≤ ∑ i ∈ range N, d i * A i := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, sum_mul]
  refine hpass.trans (sum_le_sum fun i hi => (hw i (mem_range.mp hi)).trans ?_)
  exact le_of_eq (by field_simp)

theorem window_test (d A E : ℕ → ℝ) {θN B c k q₀ q₁ u₀ u₁ : ℝ} (N : ℕ)
    (hc : 0 < c) (hk : 0 < k)
    (hpass : q₁ < θN → (q₁ - q₀) * (u₁ - u₀) ≤ ∑ i ∈ range N, E i)
    (hw : ∀ i < N, E i ≤ k * c * d i / k * A i)
    (hsmall : (∑ i ∈ range N, d i * A i) ≤ B * (u₁ - u₀))
    (hgap : c * B < q₁ - q₀) (hu : u₀ < u₁) : θN ≤ q₁ := by
  by_contra! hbad
  have h := angular_mass d A E N hc hk (hpass hbad) hw
  have hb : B < (q₁ - q₀) / c := (lt_div_iff₀ hc).mpr (by linarith only [hgap])
  exact (mul_lt_mul_of_pos_right hb (sub_pos.mpr hu)).not_ge (h.trans hsmall)

def Row (k B q₀ q₁ : ℝ) : Prop :=
  0 < k ∧ k * (373 / 1000) * (1 / 5000) < q₀ ∧ 373 / 1000 * B < q₁ - q₀

theorem window_rows :
    Row (35 / 100) (35 / 100) (78 / 1000) (209 / 1000) ∧
    Row (40 / 100) (134 / 1000) (113 / 1000) (163 / 1000) ∧
    Row (41 / 100) (13 / 1000) (135 / 1000) (140 / 1000) := by
  norm_num [Row]

end UnifiedTheory.Audit.WilsonResponseWindow
