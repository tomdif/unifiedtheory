/-
  WILSON_WINDOW_FINE.md, the scalar and ordered-limit implications.
  The transfer estimates and the continuum detector are independent inputs.
  The arrays enumerate retained pairs of periods and refinements.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonWindowFine

/-- A source of weight at least W reaches at most N labels.
    Each receiving label is bounded by the zero coefficient. -/
theorem reachable {ι : Type*} (s : Finset ι) (weight : ι → ℝ)
    {W N zero : ℝ} (hW : W ≤ ∑ i ∈ s, weight i) (hN : (s.card : ℝ) ≤ N)
    (hN' : 0 < N) (hz : 0 ≤ zero) (h : ∀ i ∈ s, weight i ≤ zero) :
    W / N ≤ zero := by
  rw [div_le_iff₀ hN']
  calc
    W ≤ ∑ i ∈ s, weight i := hW
    _ ≤ ∑ _i ∈ s, zero := Finset.sum_le_sum h
    _ = zero * (s.card : ℝ) := by simp [mul_comm]
    _ ≤ zero * N := mul_le_mul_of_nonneg_left hN hz

/-- Fourier comparison when the cosine is at least one half off a bad set.
    The contribution of the bad set is signed. -/
theorem compare_cosine {ι : Type*} (s : Finset ι) (f c e : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hc : ∀ i ∈ s, 1/2 ≤ c i ∨ (-1 ≤ c i ∧ f i ≤ e i)) :
    (∑ i ∈ s, f i) / 2 - (3/2) * (∑ i ∈ s, e i) ≤ ∑ i ∈ s, c i * f i := by
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rcases hc i hi with h | ⟨h, h'⟩
  · linarith [mul_le_mul_of_nonneg_right h (hf i hi), he i hi]
  · linarith [mul_le_mul_of_nonneg_right h (hf i hi)]

/-- Deduct both the far-displacement error and the high-energy tail. -/
theorem survive {base zero target far high : ℝ}
    (h : base ≤ zero) (ht : zero/2 - 3/2*far ≤ target)
    (hf : 6*far ≤ base) (hh : 8*high ≤ base) :
    base/8 ≤ target - high := by
  linarith

/-- s is physical delay times two and y is the logarithm
    of the selected positive moment divided by its (variable) order.
    Constants and the order selection may depend on b and κ. -/
def lowerEstimate (m δ : ℝ) (s : ℕ → ℕ → ℝ) (y : ℝ → ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ b κ : ℝ, m < b → 1-δ < κ → κ < 1 →
    ∃ (C : ℝ) (p₀ : ℕ), ∀ p ≥ p₀, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      -C - b * s p d / 2 ≤ y b κ p d

/-- L is log period. The upper estimate must hold for the same order selection.
    Only cofinally many periods and meshes are needed. -/
def upperEstimate (m α δ : ℝ) (L : ℕ → ℝ) (s : ℕ → ℕ → ℝ)
    (y : ℝ → ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ b κ : ℝ, m < b → 1-δ < κ → κ < 1 →
    ∃ C : ℝ, ∀ β : ℝ, α < β → ∀ p₀ : ℕ, ∃ p ≥ p₀, ∀ d₀ : ℕ, ∃ d ≥ d₀,
      s p d ≤ β*L p ∧ y b κ p d ≤ C - 3/2*(1-κ)*L p

theorem room {m α δ : ℝ} (hm : 0 ≤ m) (ha : 0 < α) (h : m < 3*δ/α) :
    ∃ b κ β : ℝ, m < b ∧ 1-δ < κ ∧ κ < 1 ∧ α < β ∧ b*β < 3*(1-κ) := by
  obtain ⟨b, hb, hb'⟩ := exists_between h
  have hb0 := lt_of_le_of_lt hm hb
  have hrate := (lt_div_iff₀ ha).mp hb'
  obtain ⟨κ, hk, hk'⟩ := exists_between (show 1-δ < 1-b*α/3 by linarith)
  have hk1 : κ < 1 := by linarith [mul_pos hb0 ha]
  have hs : α < 3*(1-κ)/b := by rw [lt_div_iff₀ hb0]; linarith
  obtain ⟨β, hβ, hβ'⟩ := exists_between hs
  refine ⟨b, κ, β, hb, hk, hk1, hβ, ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hb0).mp hβ'

theorem ordered_mass_bound {m α δ : ℝ} {L : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    {y : ℝ → ℝ → ℕ → ℕ → ℝ} (hm : 0 ≤ m) (ha : 0 < α)
    (hL : ∀ c : ℝ, ∃ p₀ : ℕ, ∀ p ≥ p₀, c < L p)
    (lower : lowerEstimate m δ s y) (upper : upperEstimate m α δ L s y) :
    3*δ/α ≤ m := by
  by_contra! h
  obtain ⟨b, κ, β, hb, hk, hk1, hβ, hrate⟩ := room hm ha h
  obtain ⟨C, p₁, hp₁⟩ := lower b κ hb hk hk1
  obtain ⟨K, hup⟩ := upper b κ hb hk hk1
  obtain ⟨p₂, hp₂⟩ := hL (2*(C+K)/(3*(1-κ)-b*β))
  obtain ⟨p, hp, late⟩ := hup β hβ (max p₁ p₂)
  obtain ⟨d₀, hlow⟩ := hp₁ p (le_trans (le_max_left _ _) hp)
  obtain ⟨d, hd, hs, hy⟩ := late d₀
  have hbig := (div_lt_iff₀ (sub_pos.mpr hrate)).mp (hp₂ p (le_trans (le_max_right _ _) hp))
  have ht := mul_le_mul_of_nonneg_left hs (le_trans hm hb.le)
  linarith only [hlow d hd, ht, hbig, hy]

end UnifiedTheory.Audit.WilsonWindowFine
