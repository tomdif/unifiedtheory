import WilsonBoxStep
import WilsonFive

/-!
Signed finite transfers. At the initial triple of readings even a
negative ratio contributes with the right sign. The only exceptional
source columns are those other than column zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open WilsonClock WilsonThreeReadings

def mass (B : Row) (R : ℕ) := -Real.log B.q / (2*(R:ℝ))

theorem mass_pos (B : Row) {R : ℕ} (hR : 0 < R) : 0 < mass B R :=
  div_pos (neg_pos.mpr (Real.log_neg (q_pos B) B.contracts)) (by positivity)

variable (A : Cell)

theorem eigenvalue (B : Row) {R j : ℕ} (hR : 0 < R)
    (h : tail A (R*2^j) ≤ B.q ^ (2^j : ℕ)) {i : Fin (A.N+1)} (hi : i ≠ 0) :
    |A.x i| ≤ Real.exp (-mass B R) := by
  have he : Real.exp (-mass B R) ^ (2*(R*2^j) : ℕ) = B.q ^ (2^j : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos (q_pos B) (2^j : ℕ)), Real.log_pow]
    congr 1
    unfold mass
    push_cast
    field_simp
  by_contra! hh
  have ht := pow_lt_pow_left₀ hh (Real.exp_pos _).le
    (by positivity : 2*(R*2^j : ℕ) ≠ 0)
  rw [he, pow_mul, sq_abs] at ht
  exact (not_le.mpr ht) ((term A hi _).trans h)

def off (p : ℕ) (i : Fin (A.N+1)) :=
  if i = 0 then 0 else thermal A.x (2*p) i

theorem off_sq (p : ℕ) : (∑ i, (off A p i)^2) ≤ tail A p := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (A.N+1))),
    show off A p 0 = 0 by simp [off], zero_pow (by decide : 2 ≠ 0), zero_add]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [off, if_neg (Finset.mem_erase.mp hi).1, thermal, ← z_sum A, pow_mul]
  have hz := z_ge A p
  rw [Real.sq_sqrt (div_nonneg (by positivity) (zero_le_one.trans hz))]
  exact div_le_self (by positivity) hz

theorem off_bound {n p : ℕ} (hp : 2*n ≤ p) :
    Real.sqrt (∑ i, (off A p i)^2) ≤ tail A n := by
  have hd : tail A p ≤ tail A (2*n) :=
    le_of_add_le_add_left (z_mono A hp : 1 + tail A p ≤ 1 + tail A (2*n))
  exact (Real.sqrt_le_sqrt ((off_sq A p).trans (hd.trans (double_tail A n)))).trans_eq
    (Real.sqrt_sq (tail_pos A n))

variable (F : Matrix (Fin (A.N+1)) (Fin (A.N+1)) ℂ) (p W : ℕ)

theorem signed_edge {q : ℝ} (hq : 0 < q) (hu : q < 1)
    (he : ∀ i, i ≠ 0 → |A.x i| ≤ q) (i j : Fin (A.N+1)) :
    (thermal A.x (2*p) j * mark F (padding A.x (2*p) W) i j) *
      (1 - A.x i / A.x j) * (A.x i / A.x j - q) ≤
      off A p j * mark F (padding A.x (2*p) W) i j := by
  let r := A.x i / A.x j
  have hk : 0 ≤ mark F (padding A.x (2*p) W) i j := by
    unfold mark padding
    rw [pow_mul]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (sq_nonneg _) _)) (sq_nonneg _)
  have hp : 0 ≤ thermal A.x (2*p) j := Real.sqrt_nonneg _
  rw [mul_assoc (_ * _)]
  by_cases hj : j = 0
  · subst j
    rw [off, if_pos rfl, zero_mul, A.top, div_one]
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hk)
    by_cases hi : i = 0
    · simp [hi, A.top]
    have hi' := (le_abs_self _).trans (he i hi)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hi'.trans hu.le))
      (sub_nonpos.mpr hi')
  · rw [off, if_neg hj]
    apply mul_le_of_le_one_right (mul_nonneg hp hk)
    change (1-r)*(r-q) ≤ 1
    nlinarith only [sq_nonneg (2*r-(1+q)), mul_nonneg hq.le (sub_nonneg.mpr hu.le), hq]

theorem signed_three {q : ℝ} (hq : 0 < q) (hu : q < 1)
    (he : ∀ i, i ≠ 0 → |A.x i| ≤ q) {n : ℕ} (hp : 2*n ≤ p) :
    changeAt (measured A.x F (2*p) W) 1 - q * changeAt (measured A.x F (2*p) W) 0 ≤
      tail A n * Real.sqrt (fourth F (padding A.x (2*p) W)) := by
  let d := padding A.x (2*p) W
  let w := fun b : Fin (A.N+1) × Fin (A.N+1) =>
    thermal A.x (2*p) b.2 * mark F d b.1 b.2
  let r := fun b : Fin (A.N+1) × Fin (A.N+1) => A.x b.1 / A.x b.2
  change changeAt (mix Finset.univ w r) (0+1) - q * changeAt (mix Finset.univ w r) 0 ≤ _
  rw [mix_identity, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [pow_zero, mul_one]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    signed_edge A F p W hq hu he i j).trans ?_
  simp_rw [← Finset.mul_sum]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ (off A p) (fun j => ∑ i, mark F d i j)).trans
    (mul_le_mul (off_bound A hp) (Real.sqrt_le_sqrt (col_fourth F d))
      (Real.sqrt_nonneg _) (tail_pos A n))

end UnifiedTheory.Clay.YangMills.WilsonBox
end
