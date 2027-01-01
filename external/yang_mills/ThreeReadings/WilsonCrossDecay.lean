import WilsonBoxPass

/-! Interpolate the dyadic bound using the bound it gives on each mode.
This retains the full exponent at all intermediate times. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

variable (A : Cell) (B : Row)

theorem sharp_tail {m i p : ℕ} (hm : 0 < m) (hn : m*2^i ≤ p)
    (h : tail A (m*2^i) ≤ B.q ^ (2^i : ℕ)) :
    tail A p ≤ Real.exp (-mass B m) ^ (2*p) := by
  have he : Real.exp (-mass B m) ^ (2*(m*2^i) : ℕ) = B.q ^ (2^i : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos (q_pos B) (2^i : ℕ)), Real.log_pow]
    congr 1
    unfold mass
    push_cast
    field_simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [mul_add, pow_add, he, pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [tail, tail, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (sq_nonneg _)
  rw [← sq_abs (A.x j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (eigenvalue A B hm h (Finset.mem_erase.mp hj).1) 2

theorem sharp_box (X : Boxes) {m p : ℕ} (hm : 0 < m)
    (h : defect X m ≤ B.size) (hp : 2*m ≤ p) :
    tail (X.atSide p p p) p ≤ Real.exp (-mass B m) ^ (2*p) := by
  obtain ⟨i,_,lo,up⟩ := bracket (m := 0) (p := p) hm (by simpa using hp)
  have hd := decay X B hm h i
  have hb := (one_step X B (by positivity) lo up (pow_nonneg (q_pos B).le _)
    (pow_le_one₀ (q_pos B).le B.contracts.le) hd).2
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^i from Nat.one_le_iff_ne_zero.mpr
    (by positivity))] at hb
  exact sharp_tail _ B hm (by omega : m*2^i ≤ p) hb

end UnifiedTheory.Clay.YangMills.WilsonBox
end
