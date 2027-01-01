import Mathlib

/-! Finite covariance and moving-preparation estimates used for the
reflection-odd Wilson plaquette pair. The Wilson measure calculations
are in OddWilsonPlaquettePairsAtEverySpatialMomentum.txt. -/

namespace WilsonOddPairHeatBounds

open Filter
open scoped Topology

/-- A nonpositive reflected covariance outside the overlap interval costs
at most the entire absolute covariance inside that interval. -/
theorem absolute_covariance_sum {ι : Type*} [DecidableEq ι]
    (s near : Finset ι) (C : ι → ℝ)
    (hs : 0 ≤ ∑ i ∈ s, C i)
    (ht : ∀ i ∈ s, i ∉ near → C i ≤ 0) :
    ∑ i ∈ s, |C i| ≤ 2 * ∑ i ∈ s, (if i ∈ near then |C i| else 0) := by
  have h : ∑ i ∈ s, |C i| ≤
      ∑ i ∈ s, (2 * (if i ∈ near then |C i| else 0) - C i) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hn : i ∈ near
    · simp only [if_pos hn]
      linarith [le_abs_self (C i)]
    · simp [hn, abs_of_nonpos (ht i hi hn)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith

/-- Monotone heat ratios on refinements can be tested against a fixed
clock before taking an arbitrary diverging number of preparation ticks. -/
theorem moving_preparation_ratio (r : ℕ → ℕ → ℝ) (limitRatio : ℕ → ℝ)
    (k : ℕ → ℕ) (hm : ∀ a, Monotone (r a))
    (hu : ∀ a j, r a j ≤ 1)
    (hf : ∀ j, Tendsto (fun a => r a j) atTop (𝓝 (limitRatio j)))
    (hLimit : Tendsto limitRatio atTop (𝓝 1)) (hk : Tendsto k atTop atTop) :
    Tendsto (fun a => r a (k a)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.1 hLimit (ε / 2) (by linarith)
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.1 (hf j) (ε / 2) (by linarith)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (tendsto_atTop.1 hk j)
  refine ⟨max A B, fun a ha => ?_⟩
  have h₁ := hj j le_rfl
  have h₂ := hA a ((le_max_left A B).trans ha)
  have h₃ := hm a (hB a ((le_max_right A B).trans ha))
  rw [Real.dist_eq, abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith [hu a (k a), h₁.1, h₂.1]

#print axioms absolute_covariance_sum
#print axioms moving_preparation_ratio

end WilsonOddPairHeatBounds
