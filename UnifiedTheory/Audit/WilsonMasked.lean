/-
Finite parts of WILSON_SYM27_MASKED.md and WILSON_SLICE_REVEAL.md.
The local recovery, exponential moment, integral and analyticity estimates
remain external hypotheses. No limit assertion.
-/
import UnifiedTheory.Audit.WilsonMarkedPairs

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMasked

/-- Reserving a share pays both a mass and a nonnegative mark price. -/
theorem double_reserve {r s κ : ℝ} (cover : 2 * κ * r ≤ s) :
    κ * r ≤ s - κ * r := by linarith

/-- Reverse incidence forces every needed auxiliary index into a high share. -/
theorem high_share {q ρ ε η : ℝ} {α : Type*} {s : Finset α}
    (hρ : ρ ≤ 1) (hε : η ≤ ε) (high : 1 - η < q)
    (a : α) (reserve : a ∉ s → q + ε ≤ ρ) : a ∈ s := by
  by_contra hn
  linarith [reserve hn]

/-- The partial assignment estimate. W accounts for bounded overlap.
The recovery estimate is required only at indices with high share. -/
theorem partial_assignment {ι α : Type*} (F : Finset ι) (S : Finset α)
    (c q : ι → ℝ) (r : α → ℝ) (W : ι → α → ℝ)
    {η κ : ℝ} (hη : 0 ≤ η)
    (hc : ∀ i ∈ F, 0 ≤ c i) (hr : ∀ a ∈ S, 0 ≤ r a)
    (hq : ∀ i ∈ F, q i ≤ 1)
    (hw : ∀ i ∈ F, ∀ a ∈ S, 0 ≤ W i a)
    (hrec : ∀ i ∈ F, 1 - η < q i → c i ≤ ∑ a ∈ S, W i a * r a)
    (hover : ∀ a ∈ S, η * (∑ i ∈ F, W i a) ≤ κ) :
    (∑ i ∈ F, q i * c i) - κ * (∑ a ∈ S, r a) ≤
      (1 - η) * ∑ i ∈ F, c i := by
  have hi : ∀ i ∈ F, q i * c i ≤
      (1 - η) * c i + η * ∑ a ∈ S, W i a * r a := by
    intro i h
    rcases le_or_gt (q i) (1 - η) with hl|hh
    · have pos : 0 ≤ ∑ a ∈ S, W i a * r a :=
        Finset.sum_nonneg fun a ha => mul_nonneg (hw i h a ha) (hr a ha)
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl (hc i h))
        (mul_nonneg hη pos)
    · linarith only [mul_le_mul_of_nonneg_left (hrec i h hh) hη,
                     mul_le_mul_of_nonneg_right (hq i h) (hc i h)]
  have ht := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := F) (t := S)] at ht
  have hk : η * (∑ a ∈ S, ∑ i ∈ F, W i a * r a) ≤ κ * ∑ a ∈ S, r a := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hover a ha) (hr a ha)
  linarith only [ht, hk]

/-- Adding one signed block either leaves the selected set alone or enlarges it.
The normalized size is the integral of the absolute error after the charges
for the already removed set have been divided out. -/
theorem signed_step {a t u E : ℝ}
    (hu : 0 ≤ u) (ha : a ≤ E - 1) (ht : t ≤ E - 1) :
    a + u * (1 + t) ≤ (1 + u) * E - 1 := by
  linarith only [ha, mul_le_mul_of_nonneg_left ht hu]

/-- Iterate the bound for any family of partial sums and any enlargement rule. -/
theorem signed_iteration {α : Type*} (err : ℕ → α → ℝ)
    (u : ℕ → ℝ) (E : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (h0 : ∀ s, err 0 s ≤ 0)
    (one : E 0 = 1) (step : ∀ i, E (i+1) = (1 + u i) * E i)
    (cost : ∀ i s, ∃ t, err (i+1) s ≤ err i s + u i * (1 + err i t)) :
    ∀ i s, err i s ≤ E i - 1 := by
  intro i
  induction i with
  | zero => intro s; simpa [one] using h0 s
  | succ i ih =>
    intro s
    obtain ⟨t, ht⟩ := cost i s
    rw [step]
    exact ht.trans (signed_step (hu i) (ih s) (ih t))

theorem change_background {A B C x : ℝ} 
    (h1 : x ≤ A - 1 + B * (1 + (A - 1))) (h2 : A * (B + 1) ≤ C) :
    x ≤ C - 1 := by
  linarith only [h1,h2]

/-- A finite-strength link recovers the exact gain up to relative and
additive errors. -/
theorem noisy_gain {l r d a : ℝ} (ha : a < 1)
    (hl : l - r ≤ a * l + a * d ^ 2 / 2) :
    l ≤ (r + a * d ^ 2 / 2) / (1 - a) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - a)).2
  linarith only [hl]

theorem purity_from_gain {p r d a h : ℝ} (ha : a < 1)
    (gain : (1 - p) - r ≤ a * (1 - p) + d)
    (budget : r + d ≤ (1 - a) * (1 - h)) : h ≤ p := by
  have hp : 0 < 1 - a := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith only [gain,budget]

end UnifiedTheory.Audit.WilsonMasked
