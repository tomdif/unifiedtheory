import Mathlib

/-! Discrete heat-loss calibration for the ordered single-cut Wilson
observations. These lemmas formalize equation (10) of
WhichWallRegressionsSeeAPropagatingShearMode.txt. -/

namespace WilsonThreeClockInnovationCalibration

def blockLoss (u : ℕ → ℝ) (j n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, u (j + k)

theorem blockLoss_heat (G : ℕ → ℝ) (j n : ℕ) :
    blockLoss (fun k => G k - G (k + 1)) j n = G j - G (j + n) := by
  induction n with
  | zero => simp [blockLoss]
  | succ n ih =>
    unfold blockLoss at *
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_succ]
    ring

private theorem shiftedRatio_mono (u : ℕ → ℝ) (hu : ∀ i, 0 < u i)
    (hr : Monotone (fun i => u (i + 1) / u i)) (k : ℕ) :
    Monotone (fun i => u (i + k) / u i) := by
  induction k with
  | zero =>
    intro x y _
    simp [(hu x).ne', (hu y).ne']
  | succ k ih =>
    intro x y hxy
    have split (j : ℕ) : u (j + (k+1)) / u j =
        (u ((j+k)+1) / u (j+k)) * (u (j+k) / u j) := by
      rw [← Nat.add_assoc]
      field_simp [(hu (j+k)).ne', (hu j).ne']
    change u (x + (k+1)) / u x ≤ u (y + (k+1)) / u y
    rw [split x, split y]
    exact mul_le_mul (hr (Nat.add_le_add_right hxy k)) (ih hxy)
      (div_nonneg (hu _).le (hu _).le) (div_nonneg (hu _).le (hu _).le)

theorem followingBlockRatio_mono (u : ℕ → ℝ) (hu : ∀ i, 0 < u i)
    (hr : Monotone (fun i => u (i+1) / u i)) (n : ℕ) :
    Monotone (fun j => blockLoss u (j+1) n / u j) := by
  intro x y hxy
  simp only [blockLoss, Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  simpa only [Nat.add_assoc, Nat.add_comm 1 k] using
    (shiftedRatio_mono u hu hr (k+1) hxy)

/-- Uniformly at every later time, the one-tick loss relative to the next
slab is at most the ratio of two measured block losses divided by n.
The cross-multiplied statement does not require dividing by small heat. -/
theorem threeClock (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (hd : Antitone u)
    (hr : Monotone (fun i => u (i+1) / u i)) (J j n : ℕ)
    (hj : J + n ≤ j + 1) :
    (n : ℝ) * blockLoss u (J+n) n * u j ≤
      blockLoss u J n * blockLoss u (j+1) n := by
  have hpoint (k : ℕ) (hk : k ∈ Finset.range n) :
      blockLoss u (J+n) n * u j ≤ u (J+k) * blockLoss u (j+1) n := by
    have hkn := Finset.mem_range.mp hk
    have hB : blockLoss u (J+n) n ≤ blockLoss u (J+k+1) n := by
      apply Finset.sum_le_sum
      intro l _
      exact hd (by omega)
    have hrat := followingBlockRatio_mono u hu hr n
      (show J+k ≤ j by omega)
    have hcross := (div_le_div_iff₀ (hu (J+k)) (hu j)).mp hrat
    calc
      _ ≤ blockLoss u (J+k+1) n * u j := mul_le_mul_of_nonneg_right hB (hu j).le
      _ ≤ _ := by simpa only [mul_comm] using hcross
  have hs := Finset.sum_le_sum hpoint
  simpa [blockLoss, Finset.sum_mul, mul_assoc] using hs

#print axioms blockLoss_heat
#print axioms followingBlockRatio_mono
#print axioms threeClock

end WilsonThreeClockInnovationCalibration
