import Mathlib.Tactic

/-! Finite weighted Hardy estimate for the Jacobi representation of a
positive-time spectral measure. A and B denote square roots of cumulative
mass and tail resistance. The analytic identification with Wilson
correlations is in the accompanying research note. The last theorem
verifies the finite symmetrization and sign in its heat comparison. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.PhysicalHeatHardy

open Finset

private theorem sum_triangular (N : ℕ) (v g : ℕ → ℝ) :
    ∑ i ∈ range N, v i * (∑ j ∈ Ico i N, g j) =
      ∑ j ∈ range N, (∑ i ∈ range (j+1), v i) * g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have h : ∀ i ∈ range N, v i * (∑ j ∈ Ico i (N+1), g j) =
        v i * (∑ j ∈ Ico i N, g j) + v i * g N := by
      intro i hi
      rw [sum_Ico_succ_top (Nat.le_of_lt (mem_range.mp hi)), mul_add]
    rw [sum_congr rfl h, sum_add_distrib, ih, ← sum_mul, sum_range_succ (f := v)]
    simp [add_mul, add_assoc]

private theorem tail_weight (B : ℕ → ℝ) {N i : ℕ} (hi : i ≤ N)
    (hpos : ∀ j < N, 0 < B j) (hN : 0 ≤ B N) :
    ∑ j ∈ Ico i N, (B j^2 - B (j+1)^2) / B j ≤ 2 * B i := by
  calc
    _ ≤ ∑ j ∈ Ico i N, 2 * (B j - B (j+1)) := by
      apply sum_le_sum
      intro j hj
      apply (div_le_iff₀ (hpos j (mem_Ico.mp hj).2)).mpr
      nlinarith only [sq_nonneg (B j - B (j+1))]
    _ = 2 * (B i - B N) := by
      rw [← mul_sum, sum_Ico_eq_sub _ hi]
      have t (k : ℕ) : ∑ j ∈ range k, (B j - B (j+1)) = B 0 - B k := by
        simpa [Finset.sum_sub_distrib] using congrArg Neg.neg (sum_range_sub B k)
      rw [t, t]
      ring
    _ ≤ _ := by linarith

/-- With increments sqrt(r_j) f_j, the energy of a tail sum is
sum f_j². The constant is four times the largest mass-resistance
product when the parameters are taken to be the cumulative square roots. -/
theorem finite_weighted_hardy (N : ℕ) (A B f : ℕ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (ha : ∀ j < N, A j ≤ A (j+1)) (hb : ∀ j < N, B (j+1) ≤ B j)
    (hpos : ∀ j < N, 0 < B j) (hbound : ∀ j < N, A (j+1) * B j ≤ L) :
    ∑ i ∈ range N, (A (i+1)^2 - A i^2) *
        (∑ j ∈ Ico i N, Real.sqrt (B j^2 - B (j+1)^2) * f j)^2 ≤
      4 * L^2 * ∑ j ∈ range N, (f j)^2 := by
  let w (i : ℕ) := A (i+1)^2 - A i^2
  let r (j : ℕ) := B j^2 - B (j+1)^2
  have hw (j : ℕ) (hj : j < N) : 0 ≤ w j := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ (hA j) (ha j hj) 2)
  have hr (j : ℕ) (hj : j < N) : 0 ≤ r j := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ (hB (j+1)) (hb j hj) 2)
  have tail (i : ℕ) (hi : i < N) :
      (∑ j ∈ Ico i N, Real.sqrt (r j) * f j)^2 ≤
        (2 * B i) * ∑ j ∈ Ico i N, B j * f j^2 := by
    have split : ∀ j ∈ Ico i N, Real.sqrt (r j) * f j =
        Real.sqrt (r j / B j) * (Real.sqrt (B j) * f j) := by
      intro j hj
      have hj' := (mem_Ico.mp hj).2
      rw [Real.sqrt_div (hr j hj')]
      field_simp [(Real.sqrt_pos.2 (hpos j hj')).ne']
    rw [sum_congr rfl split]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    have first : ∀ j ∈ Ico i N, Real.sqrt (r j / B j)^2 = r j / B j := by
      intro j hj
      exact Real.sq_sqrt (div_nonneg (hr j (mem_Ico.mp hj).2) (hB j))
    simp_rw [mul_pow, Real.sq_sqrt (hB _)]
    rw [sum_congr rfl first]
    exact mul_le_mul_of_nonneg_right (tail_weight B hi.le hpos (hB N))
      (sum_nonneg fun j _ => mul_nonneg (hB j) (sq_nonneg _))
  have head (j : ℕ) (hj : j < N) :
      ∑ i ∈ range (j+1), w i * (2*B i) ≤ 4*L*A (j+1) := by
    calc
      _ ≤ ∑ i ∈ range (j+1), (4*L)*(A (i+1)-A i) := by
        apply sum_le_sum
        intro i hi
        have hil : i < N := by have := mem_range.mp hi; omega
        have hAB := hbound i hil
        have hsum : (A (i+1)+A i) * B i ≤ 2*L := by
          nlinarith only [hAB, mul_le_mul_of_nonneg_right (ha i hil) (hB i)]
        have hmul := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr (ha i hil))
        dsimp [w]
        nlinarith only [hmul]
      _ = 4*L*(A (j+1)-A 0) := by rw [← mul_sum, sum_range_sub]
      _ ≤ _ := by nlinarith only [mul_nonneg hL (hA 0)]
  change (∑ i ∈ range N, w i * (∑ j ∈ Ico i N, Real.sqrt (r j) * f j)^2) ≤ _
  calc
    _ ≤ ∑ i ∈ range N, (w i * (2*B i)) * (∑ j ∈ Ico i N, B j*f j^2) := by
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tail i (mem_range.mp hi)) (hw i (mem_range.mp hi))
    _ = _ := sum_triangular N (fun i => w i * (2*B i)) (fun j => B j*f j^2)
    _ ≤ ∑ j ∈ range N, (4*L^2) * f j^2 := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hh := mul_le_mul_of_nonneg_right (head j hj') (hB j)
      have hl := mul_le_mul_of_nonneg_left (hbound j hj') (show 0 ≤ 4*L by linarith)
      have hcoef : (∑ i ∈ range (j+1), w i * (2*B i)) * B j ≤ 4*L^2 := by
        nlinarith only [hh, hl]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = _ := (mul_sum ..).symm

/-- For a symmetric kernel the difference in the heat comparison is
nonnegative when heat decreases with energy and the tilt increases.
The sum on the left is the unsymmetrized derivative expression. -/
theorem finite_heat_deficit {ι : Type*} [Fintype ι]
    (E w : ι → ℝ) (f g : ℝ → ℝ) (K : ι → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : Antitone f) (hg : Monotone g)
    (hK : ∀ i j, K i j = K j i) :
    0 ≤ ∑ i, ∑ j, w i * w j * K i j ^ 2 *
      f (E i) * (g (E j) - g (E i)) := by
  classical
  let V (i j : ι) := w i * w j * K i j ^ 2 * f (E i) * (g (E j) - g (E i))
  have hswap : (∑ i, ∑ j, V j i) = ∑ i, ∑ j, V i j := sum_comm
  have hpair (i j : ι) : 0 ≤ V i j + V j i := by
    have hfactors : 0 ≤ (f (E i) - f (E j)) * (g (E j) - g (E i)) := by
      rcases le_total (E i) (E j) with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    have hcoeff := mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg (K i j))
    calc
      0 ≤ (w i * w j * K i j ^ 2) * ((f (E i) - f (E j)) * (g (E j) - g (E i))) :=
        mul_nonneg hcoeff hfactors
      _ = V i j + V j i := by dsimp [V]; rw [← hK i j]; ring
  have hsum : 0 ≤ ∑ i, ∑ j, (V i j + V j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hpair i j
  simp only [sum_add_distrib] at hsum
  rw [hswap] at hsum
  change 0 ≤ ∑ i, ∑ j, V i j
  linarith

end UnifiedTheory.Clay.YangMills.PhysicalHeatHardy
