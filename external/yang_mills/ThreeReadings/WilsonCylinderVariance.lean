import WilsonMomentWindow

/-!
The normalized two by two Hankel determinant is a weighted squared
residual, including for a signed spectrum with zero modes.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open WilsonClock

def minorLoss (a b c : ℝ) : ℝ := 1 - b^2 / (a*c)

variable (A : Cell) (p d : ℕ)

def spreadLoss := minorLoss (z A p) (z A (p+d)) (z A (p+2*d))
def fittedLevel := z A (p+d) / z A (p+2*d)
def mismatch (i : Fin (A.N+1)) :=
  thermal A.x (2*p) i * |1 - fittedLevel A p d * (A.x i ^ 2)^d|

theorem thermal_even (i : Fin (A.N+1)) :
    thermal A.x (2*p) i ^ 2 = (A.x i ^ 2)^p / z A p := by
  rw [thermal, ← z_sum, pow_mul, Real.sq_sqrt]
  exact div_nonneg (by positivity) (zero_le_one.trans (z_ge A p))

theorem z_even (n : ℕ) : z A n = ∑ i, (A.x i ^ 2)^n := by
  rw [z_sum, Z]
  simp_rw [pow_mul]

theorem mismatch_sq : ∑ i, (mismatch A p d i)^2 = spreadLoss A p d := by
  let c := fittedLevel A p d
  have e (i : Fin (A.N+1)) :
      (mismatch A p d i)^2 =
        ((A.x i ^ 2)^p - 2*c*(A.x i ^ 2)^(p+d) + c^2*(A.x i ^ 2)^(p+2*d)) / z A p := by
    rw [mismatch, mul_pow, thermal_even, sq_abs, div_mul_eq_mul_div, pow_add, pow_add,
      mul_comm 2 d, pow_mul]
    unfold c
    ring
  simp_rw [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← z_even A, ← z_even A, ← z_even A]
  unfold spreadLoss minorLoss c fittedLevel
  have h₁ := (zero_lt_one.trans_le (z_ge A p)).ne'
  have h₂ := (zero_lt_one.trans_le (z_ge A (p+2*d))).ne'
  field_simp
  ring

theorem spread_nonneg : 0 ≤ spreadLoss A p d := by
  rw [← mismatch_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem strip_minor (T : Strip) :
    spreadLoss (asCell T) p d =
      minorLoss (partitionTrace T.Q (2*p)) (partitionTrace T.Q (2*(p+d)))
        (partitionTrace T.Q (2*(p+2*d))) := by
  rw [partition_even, partition_even, partition_even, spreadLoss, minorLoss, minorLoss]
  have hz := sq_pos_of_ne_zero (radius_ne T)
  have h₁ := (zero_lt_one.trans_le (z_ge (asCell T) p)).ne'
  have h₂ := (zero_lt_one.trans_le (z_ge (asCell T) (p+2*d))).ne'
  rw [pow_add, pow_add (radius T ^ 2) p (2*d), mul_comm 2 d, pow_mul]
  field_simp

end UnifiedTheory.Clay.YangMills.WilsonBox
end
