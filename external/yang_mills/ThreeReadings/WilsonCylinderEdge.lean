import WilsonCylinderVariance

/-!
A three-reading inequality paid by one dimensionless partition ratio.
The source and target use both marginals of the same repeated slab.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open WilsonClock WilsonThreeReadings

variable {q : ℝ} (A : Cell) (p d : ℕ)

theorem thermal_transfer (hq : 0 < q) (i j : Fin (A.N+1)) (h : q < A.x i / A.x j) :
    thermal A.x (2*p) j ≤ (q^p)⁻¹ * thermal A.x (2*p) i := by
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hq _)]
  apply le_of_sq_le_sq _ (show 0 ≤ thermal A.x (2*p) i from Real.sqrt_nonneg _)
  rw [mul_pow, thermal_even, thermal_even, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (z_ge A p))
  have ht := pow_le_pow_left₀ hq.le h.le 2
  rw [div_pow] at ht
  have hj : A.x j ≠ 0 := by
    intro h₀
    rw [h₀, div_zero] at h
    exact (hq.trans h).false
  rw [← pow_mul q, mul_comm p, pow_mul q, ← mul_pow, mul_comm (A.x j ^ 2)]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (sq_pos_of_ne_zero hj)).mp ht) _

theorem two_residuals {a b c : ℝ} (hd : 0 < d) (hr : 0 < a/b) (hu : a/b < 1) :
    1 - a/b ≤ |1-c*(b^2)^d| + |1-c*(a^2)^d| := by
  have hb : b ≠ 0 := by
    intro h
    rw [h, div_zero] at hr
    exact hr.false
  let t := (a/b)^(2*d)
  have ht : t ≤ a/b := by
    simpa using pow_le_pow_of_le_one hr.le hu.le (show 1 ≤ 2*d by omega)
  have hp : 0 ≤ t := pow_nonneg hr.le _
  have he : t*(c*(b^2)^d) = c*(a^2)^d := by
    unfold t
    rw [pow_mul, div_pow, div_pow]
    field_simp
  have hw := mul_le_of_le_one_left (abs_nonneg (1-c*(b^2)^d)) (ht.trans hu.le)
  have hv := mul_le_mul_of_nonneg_left (neg_le_abs (1-c*(b^2)^d)) hp
  linarith only [ht,he,hw,hv,le_abs_self (1-c*(a^2)^d)]

theorem cylinder_edge (hq : 0 < q) (hu : q < 1) (hd : 0 < d) (i j : Fin (A.N+1)) :
    thermal A.x (2*p) j * (1-A.x i/A.x j) * (A.x i/A.x j-q) ≤
      mismatch A p d j + (q^p)⁻¹ * mismatch A p d i := by
  have hp (k) : 0 ≤ thermal A.x (2*p) k := Real.sqrt_nonneg _
  have hn (k) : 0 ≤ mismatch A p d k := mul_nonneg (hp k) (abs_nonneg _)
  let r := A.x i / A.x j
  rw [mul_assoc]
  by_cases h : q < r ∧ r < 1
  · have ht := thermal_transfer A p hq i j h.1
    have hv := two_residuals (c := fittedLevel A p d) d hd (hq.trans h.1) h.2
    have hs : (1-r)*(r-q) ≤ 1-r :=
      mul_le_of_le_one_right (sub_nonneg.mpr h.2.le) (by linarith [h.2])
    refine (mul_le_mul_of_nonneg_left (hs.trans hv) (hp j)).trans ?_
    rw [mul_add, mismatch, mismatch, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  · have hm : (1-r)*(r-q) ≤ 0 := by
      by_cases h₁ : q < r
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp (fun h₂ => h ⟨h₁,h₂⟩)))
          (sub_nonneg.mpr h₁.le)
      by_cases h₂ : r < 1
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₂.le) (sub_nonpos.mpr (not_lt.mp h₁))
      exact False.elim (h₁ (hu.trans_le (not_lt.mp h₂)))
    exact (mul_nonpos_of_nonneg_of_nonpos (hp j) hm).trans
      (add_nonneg (hn j) (mul_nonneg (by positivity) (hn i)))

theorem cylinder_three (F : Matrix (Fin (A.N+1)) (Fin (A.N+1)) ℂ) (W : ℕ)
    (hq : 0 < q) (hu : q < 1) (hd : 0 < d) :
    changeAt (measured A.x F (2*p) W) 1 - q * changeAt (measured A.x F (2*p) W) 0 ≤
      (1+(q^p)⁻¹) * Real.sqrt (spreadLoss A p d) *
        Real.sqrt (fourth F (padding A.x (2*p) W)) := by
  let b := padding A.x (2*p) W
  let K := mark F b
  let w := fun a : Fin (A.N+1) × Fin (A.N+1) => thermal A.x (2*p) a.2 * K a.1 a.2
  let r := fun a : Fin (A.N+1) × Fin (A.N+1) => A.x a.1 / A.x a.2
  let g := mismatch A p d
  let M := Real.sqrt (spreadLoss A p d) * Real.sqrt (fourth F b)
  have hk (i j) : 0 ≤ K i j := by
    unfold K mark b padding
    rw [pow_mul]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (sq_nonneg _) _)) (sq_nonneg _)
  have hcol : ∑ i, ∑ j, g j * K i j ≤ M := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    unfold M
    rw [← mismatch_sq]
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ g (fun j => ∑ i, K i j)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (col_fourth F b)) (Real.sqrt_nonneg _))
  have hrow : ∑ i, ∑ j, g i * K i j ≤ M := by
    simp_rw [← Finset.mul_sum]
    unfold M
    rw [← mismatch_sq]
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ g (fun i => ∑ j, K i j)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (row_fourth F b)) (Real.sqrt_nonneg _))
  change changeAt (mix Finset.univ w r) (0+1) - q * changeAt (mix Finset.univ w r) 0 ≤ _
  rw [mix_identity, Fintype.sum_prod_type]
  simp only [pow_zero, mul_one]
  calc
    _ ≤ ∑ i, ∑ j, (g j * K i j + (q^p)⁻¹ * (g i * K i j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hh := mul_le_mul_of_nonneg_right (cylinder_edge A p d hq hu hd i j) (hk i j)
      dsimp only [w,r,g]
      linarith only [hh]
    _ ≤ M + (q^p)⁻¹*M := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [← Finset.mul_sum] at hrow
      exact add_le_add hcol (mul_le_mul_of_nonneg_left hrow (by positivity))
    _ = _ := by unfold M b; ring

end UnifiedTheory.Clay.YangMills.WilsonBox
end
