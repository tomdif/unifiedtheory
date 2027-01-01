/-
  WILSON_RAY_STAGGER.md, final implication. The analytic lower bound,
  the Wilson upper bound and the construction are separate premises.
  The period and refinement indices here enumerate the retained sequences.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonRayStagger

/-- A strict gap between the two rates survives a small increase of both. -/
theorem room {m α : ℝ} (hm : 0 ≤ m) (ha : 0 < α) (h : m < 3 / α) :
    ∃ v β : ℝ, m < v ∧ α < β ∧ β*v < 3 := by
  obtain ⟨v, hv, h'⟩ := exists_between h
  have hv0 : 0 < v := lt_of_le_of_lt hm hv
  have h'' : α < 3 / v := by
    rw [lt_div_iff₀ hv0, mul_comm]
    exact (lt_div_iff₀ ha).mp h'
  obtain ⟨β, hb, hb'⟩ := exists_between h''
  exact ⟨v, β, hv, hb, (lt_div_iff₀ hv0).mp hb'⟩

/-- Specialize k to 4^n, so its square root is exactly 2^n. -/
theorem choose_slots {r A : ℝ} (hr : 0 ≤ r) (hr' : r < 3) (hA : 0 ≤ A) :
    ∃ n : ℕ, 0 < n ∧ 2*A+1 < 3*((2:ℝ)^n)^2 - r*((2:ℝ)^n+1)^2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((3*r+2*A+3)/(3-r)) (show (1:ℝ) < 2 by norm_num)
  let x := (2:ℝ)^n
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hbig : 3*r+2*A+3 < x*(3-r) := (div_lt_iff₀ (by linarith : 0 < 3-r)).mp hn
  have hn0 : 0 < n := by
    by_contra hzero
    have heq : n = 0 := Nat.eq_zero_of_not_pos hzero
    have hx' : x = 1 := by simp [x, heq]
    rw [hx'] at hbig
    linarith
  refine ⟨n, hn0, ?_⟩
  change 2*A+1 < 3*x^2 - r*(x+1)^2
  have hprod := mul_lt_mul_of_pos_right hbig (show 0 < x by linarith)
  have haux := mul_le_mul_of_nonneg_left hx (show 0 ≤ r+2*A+3 by linarith)
  linarith

/-- L is log period, s physical time, and y log odd trace.
    The constant C may depend arbitrarily on the chosen v and n. -/
def lowerEstimate (m : ℝ) (L : ℕ → ℝ) (s y : ℕ → ℕ → ℝ) : Prop :=
  ∀ v : ℝ, m < v → ∀ n : ℕ, 0 < n →
    ∃ (C : ℝ) (p₀ : ℕ), ∀ p ≥ p₀, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      3*((2:ℝ)^n)^2 * L p - v*((2:ℝ)^n+1)^2 * s p d - C ≤ 2*y p d

/-- A polynomial upper bound at arbitrarily late meshes of arbitrarily
    large retained periods, at clocks of asymptotic slope at most α. -/
def upperEstimate (α A : ℝ) (L : ℕ → ℝ) (s y : ℕ → ℕ → ℝ) : Prop :=
  ∀ β : ℝ, α < β → ∀ p₀ : ℕ, ∃ p ≥ p₀, ∀ d₀ : ℕ, ∃ d ≥ d₀,
    s p d ≤ β*L p ∧ y p d ≤ A*L p

theorem ordered_mass_bound {m α A : ℝ} {L : ℕ → ℝ} {s y : ℕ → ℕ → ℝ}
    (hm : 0 ≤ m) (ha : 0 < α) (hA : 0 ≤ A)
    (hL : ∀ c : ℝ, ∃ p₀ : ℕ, ∀ p ≥ p₀, c < L p)
    (lower : lowerEstimate m L s y) (upper : upperEstimate α A L s y) :
    3 / α ≤ m := by
  by_contra! h
  obtain ⟨v, β, hv, hb, hrate⟩ := room hm ha h
  have hv0 := lt_of_le_of_lt hm hv
  have hb0 := lt_trans ha hb
  obtain ⟨n, hn, hslots⟩ := choose_slots (mul_pos hb0 hv0).le hrate hA
  obtain ⟨C, p₁, hp₁⟩ := lower v hv n hn
  obtain ⟨p₂, hp₂⟩ := hL (max C 0)
  obtain ⟨p, hp, late⟩ := upper β hb (max p₁ p₂)
  obtain ⟨d₀, hlow⟩ := hp₁ p (le_trans (le_max_left _ _) hp)
  obtain ⟨d, hd, hs, hy⟩ := late d₀
  have hper := hp₂ p (le_trans (le_max_right _ _) hp)
  have hC := lt_of_le_of_lt (le_max_left _ _) hper
  have hpos := lt_of_le_of_lt (le_max_right _ _) hper
  have hexp := mul_lt_mul_of_pos_right hslots hpos
  have ht := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ v*((2:ℝ)^n+1)^2 by positivity)
  linarith only [hlow d hd, ht, hexp, hC, hy]

end UnifiedTheory.Audit.WilsonRayStagger
