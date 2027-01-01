import Mathlib

/-! Finite weighted version of the comparison in section 2 of
CommonHaarComponentForWilsonWordInnovations.txt. The common peak is
allowed to depend on the unobserved exterior. -/

namespace WilsonWordVarianceAtTheConditionalPeak

private def errorAt {X : Type*} [Fintype X] (p f : X → ℝ) (c : ℝ) :=
  ∑ x, p x * (f x - c)^2

private def mean {X : Type*} [Fintype X] (p f : X → ℝ) := ∑ x, p x * f x

private theorem error_min {X : Type*} [Fintype X] (p f : X → ℝ) (hp : ∑ x, p x = 1)
    (c : ℝ) : errorAt p f (mean p f) ≤ errorAt p f c := by
  have identity : errorAt p f c = errorAt p f (mean p f) + (mean p f-c)^2 := by
    have ex (x : X) (s : ℝ) :
        p x * (f x-s)^2 = p x*(f x)^2-2*s*(p x*f x)+s^2*p x := by ring
    simp only [errorAt, ex, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hp, mul_one]
    unfold mean
    ring
  linarith [sq_nonneg (mean p f-c)]

/-- Averaging the conditional peak in both comparisons costs a single
factor of the lower-to-upper density ratio. -/
theorem variance_floor {X Z : Type*} [Fintype X] [Fintype Z]
    (ref : X → ℝ) (prior : Z → ℝ) (law : Z → X → ℝ)
    (peak : Z → ℝ) (delta : ℝ) (f : X → ℝ)
    (href : ∑ x, ref x = 1) (hp : ∀ z, 0 ≤ prior z)
    (hpeak : ∀ z, 0 ≤ peak z) (hd : 0 ≤ delta)
    (hlo : ∀ z x, delta*peak z*ref x ≤ law z x)
    (hhi : ∀ z x, law z x ≤ peak z*ref x)
    (hpool : ∑ x, (∑ z, prior z*law z x) = 1) :
    let pooled := fun x => ∑ z, prior z * law z x
    delta * errorAt pooled f (mean pooled f) ≤
        ∑ z, prior z * errorAt (law z) f (mean (law z) f) := by
  dsimp only
  let pooled := fun x => ∑ z, prior z * law z x
  let h := mean ref f
  have integrate (c : ℝ) : errorAt pooled f c =
      ∑ z, prior z * errorAt (law z) f c := by
    simp only [pooled, errorAt, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have lower (z : Z) : delta*peak z*errorAt ref f h ≤
      errorAt (law z) f (mean (law z) f) := by
    calc
      _ ≤ delta*peak z*errorAt ref f (mean (law z) f) :=
        mul_le_mul_of_nonneg_left (error_min ref f href _) (mul_nonneg hd (hpeak z))
      _ ≤ _ := by
        unfold errorAt
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hlo z x)
            (sq_nonneg (f x - mean (law z) f))
  have upper (z : Z) : errorAt (law z) f h ≤ peak z*errorAt ref f h := by
    unfold errorAt
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hhi z x) (sq_nonneg (f x-h))
  change delta * errorAt pooled f (mean pooled f) ≤ _
  calc
    _ ≤ delta * errorAt pooled f h :=
      mul_le_mul_of_nonneg_left (error_min pooled f hpool h) hd
    _ = ∑ z, prior z * (delta * errorAt (law z) f h) := by
      rw [integrate, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hp z)
      calc
        _ ≤ delta*(peak z*errorAt ref f h) := mul_le_mul_of_nonneg_left (upper z) hd
        _ = _ := (mul_assoc ..).symm
        _ ≤ _ := lower z

#print axioms variance_floor

end WilsonWordVarianceAtTheConditionalPeak
