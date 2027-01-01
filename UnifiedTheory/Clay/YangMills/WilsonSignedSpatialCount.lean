import Mathlib

/-! Covariance and interpolation estimates for signed spatial Wilson counts. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSignedSpatialCount

/-- Reflection-odd layer sums have nonpositive off-diagonal covariance. -/
theorem layer_sum_le_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ι → ℝ) (h : ∀ i j, i ≠ j → c i j ≤ 0) :
    (∑ i, ∑ j, c i j) ≤ ∑ i, c i i := by
  apply Finset.sum_le_sum
  intro i _
  calc
    ∑ j, c i j ≤ ∑ j, if j = i then c i i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : j = i
      · simp [hij]
      · simpa [hij] using h i j (Ne.symm hij)
    _ = c i i := by simp

/-- Ordinary covariance positivity at momentum zero bounds the entire
Fourier sum of a reflection-odd layer covariance by twice its diagonal. -/
theorem signed_frequency_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (o : ι) (c w : ι → ℝ) (hz : w o = 1) (hw : ∀ i, -1 ≤ w i)
    (hc : ∀ i, i ≠ o → c i ≤ 0) (htotal : 0 ≤ ∑ i, c i) :
    (∑ i, w i * c i) ≤ 2 * c o := by
  have htail : (∑ i ∈ Finset.univ.erase o, w i * c i) ≤
      -(∑ i ∈ Finset.univ.erase o, c i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hs := hc i (Finset.mem_erase.mp hi).1
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w i + 1 by linarith [hw i]) hs]
  have hsum := Finset.sum_erase_add (s := Finset.univ) (f := c) (Finset.mem_univ o)
  have hweighted := Finset.sum_erase_add (s := Finset.univ) (f := fun i => w i * c i)
    (Finset.mem_univ o)
  simp only [hz, one_mul] at hweighted
  linarith

/-- Pairing the two orders of omitted Bernoulli trials eliminates the
first variation of a count at fixed mean. Here `a i j` represents a
coefficient of the common second difference with i and j omitted. -/
theorem paired_count_derivative {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i) :
    2 * (∑ i, ∑ j, d i * (d j - d i) * a i j) =
      -(∑ i, ∑ j, (d i - d j)^2 * a i j) := by
  have hswap : (∑ i, ∑ j, d j * (d i - d j) * a i j) =
      ∑ i, ∑ j, d i * (d j - d i) * a i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← hswap]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Centered first and second differences along the period-four trial used
in the lower bound on the fine zero-momentum pseudoscalar. -/
def centeredDifference (v : Fin 4 → ℚ) (i : Fin 4) : ℚ :=
  (v (i + 1) - v (i - 1)) / 2

def secondDifference (v : Fin 4 → ℚ) (i : Fin 4) : ℚ :=
  v (i + 1) + v (i - 1) - 2 * v i

/-- The trial is exactly `sin (π x / 2)` on the integer lattice. This is
the coefficient pairing after the two transverse momenta have been set
to zero. -/
theorem fine_pseudoscalar_trial :
    let v : Fin 4 → ℚ := ![0, 1, 0, -1]
    let d := centeredDifference (centeredDifference (centeredDifference v))
    secondDifference (secondDifference d) 0 = -4 := by decide +kernel

end UnifiedTheory.Clay.YangMills.WilsonSignedSpatialCount
