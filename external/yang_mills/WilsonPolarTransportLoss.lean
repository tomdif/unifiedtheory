import Mathlib

namespace YangMillsMassGap.WilsonPolarTransportLoss

open scoped BigOperators

/-- The rotation about a quaternion sends i to a vector whose i-component
has this exact quadratic defect. The coordinates are for a unit quaternion. -/
theorem quaternion_i_defect (r x y z : ℝ)
    (hu : r^2 + x^2 + y^2 + z^2 = 1) :
    1 - (r^2 + x^2 - y^2 - z^2) = 2 * (y^2 + z^2) := by linarith

/-- Weighted conditional harmonic-mean loss after a field-dependent
one-tick bound. This version allows an arbitrary finite positive law. -/
theorem average_tick_loss {ι : Type*} [Fintype ι] (p z loss : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hz : ∀ i, 0 < z i) (hn : ∑ i, p i = 1)
    {c C : ℝ} (hc : 0 ≤ c)
    (hmean : ∑ i, p i * z i ≤ C) (hest : ∀ i, c / z i ≤ loss i) :
    c / C ≤ ∑ i, p i * loss i := by
  have hcs := Finset.sq_sum_div_le_sum_sq_div Finset.univ p
    (g := fun i => p i * z i) (fun i _ => mul_pos (hp i) (hz i))
  have hcancel (i : ι) : p i ^ 2 / (p i * z i) = p i / z i := by
    field_simp [(hp i).ne', (hz i).ne']
  simp only [hn, one_pow, hcancel] at hcs
  have hex : Nonempty ι := by
    by_contra! h
    letI := h
    simp at hn
  have hsum : 0 < ∑ i, p i * z i :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (hz i)) Finset.univ_nonempty
  calc
    c / C = c * (1 / C) := by ring
    _ ≤ c * (1 / ∑ i, p i * z i) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsum hmean) hc
    _ ≤ c * ∑ i, p i / z i := mul_le_mul_of_nonneg_left hcs hc
    _ = ∑ i, c * (p i / z i) := Finset.mul_sum ..
    _ ≤ ∑ i, p i * loss i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = p i * (c / z i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hest i) (hp i).le

/-- Iterating the averaged bound over ticks, allowing a different kernel
at each tick after conditioning on a terminal cut. -/
theorem iterate_cut_bound (v : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (h0 : v 0 ≤ 1) (hs : ∀ n, v (n+1) ≤ q * v n) (d : ℕ) : v d ≤ q^d := by
  induction d with
  | zero => simpa using h0
  | succ n ih =>
    calc
      v (n+1) ≤ q * v n := hs n
      _ ≤ q * q^n := mul_le_mul_of_nonneg_left ih hq
      _ = q^(n+1) := by rw [pow_succ, mul_comm]

/-- The color-singlet component survives a common rotation exactly.
Under the usual matrix identification of two vector indices, its
coefficient is the identity matrix. -/
theorem common_rotation_fixes_singlet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R * R.transpose = 1) :
    R * (1 : Matrix ι ι ℝ) * R.transpose = 1 := by simpa using hR

end YangMillsMassGap.WilsonPolarTransportLoss

#print axioms YangMillsMassGap.WilsonPolarTransportLoss.quaternion_i_defect
#print axioms YangMillsMassGap.WilsonPolarTransportLoss.average_tick_loss
#print axioms YangMillsMassGap.WilsonPolarTransportLoss.iterate_cut_bound
#print axioms YangMillsMassGap.WilsonPolarTransportLoss.common_rotation_fixes_singlet
