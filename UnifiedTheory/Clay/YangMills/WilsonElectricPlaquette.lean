import Mathlib

/-! Finite estimates for removing a plaquette and for the electric
covariance inferred by varying the normalized temporal coupling. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonElectricPlaquette

/-- The chord triangle inequality on a five-face filling gives this
comparison for the squared chord, for each noncommuting cap separately. -/
theorem five_face_price (x : ℝ) (d : Fin 5 → ℝ) (hx : 0 ≤ x)
    (hcap : x ≤ ∑ i, d i) : x ^ 2 ≤ 5 * ∑ i, d i ^ 2 := by
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
  have hs : x ^ 2 ≤ (∑ i, d i) ^ 2 := pow_le_pow_left₀ hx hcap 2
  exact hs.trans (by simpa using hc)

/-- Four disjoint fillings around each removed plaquette keep a positive
fraction of the original action after a tilt of strength less than 9/5. -/
theorem four_cap_action (S A α : ℝ) (cost : Fin 4 → ℝ) (hα : 0 ≤ α)
    (hcap : ∀ i, A ≤ 5 * cost i) (hrest : ∑ i, cost i ≤ S - A) :
    (1 - 5 * α / 9) * S ≤ S - α * A := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun i _ => hcap i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum] at hsum
  have hprice : A ≤ 5 * S / 9 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hprice hα]

/-- The electric Gaussian covariance is the complement of the magnetic
one. The determinant identity does not require commutation of the
covariance with diagonal coupling changes or invertibility of either covariance. -/
theorem complementary_covariance_det {n : Type*} [Fintype n] [DecidableEq n]
    (cov T D : Matrix n n ℝ) (h : D * (1 + T) = T) :
    (1 - cov * D).det * (1 + T).det = (1 + (1 - cov) * T).det := by
  rw [← Matrix.det_mul]
  congr 1
  rw [sub_mul, one_mul, mul_assoc, h, sub_mul, one_mul]
  abel

end UnifiedTheory.Clay.YangMills.WilsonElectricPlaquette
