import Mathlib

/-! Finite weighted character sums for parity measurements of Wilson magnetic packets. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonMagneticParity

/-- Averaging the incidence of nonzero characters gives at least one code with
the advertised weighted enumerator. The word weights may be nonuniform. -/
theorem exists_small_enumerator {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]
    (occurs : κ → ι → Prop) [∀ c i, Decidable (occurs c i)]
    (w : ι → ℝ) (r : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hinc : ∀ i, (∑ c : κ, if occurs c i then (1 : ℝ) else 0) ≤ Fintype.card κ * r) :
    ∃ c : κ, (∑ i : ι, if occurs c i then w i else 0) ≤ r * ∑ i, w i := by
  classical
  by_contra! hall
  have hlower := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset κ))
    Finset.univ_nonempty (fun c _ => hall c)
  have hupper : (∑ c : κ, ∑ i : ι, if occurs c i then w i else 0) ≤
      Fintype.card κ * (r * ∑ i, w i) := by
    rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = (∑ c : κ, if occurs c i then (1 : ℝ) else 0) * w i := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : occurs c i <;> simp [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hinc i) (hw i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlower
  exact (not_lt_of_ge hupper) hlower

/-- The total weight of global nonidentity characters is the product of block
enumerators with the single vacuum character removed. -/
theorem global_nontrivial_weight {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Zero κ] [DecidableEq κ] (w : ι → κ → ℝ)
    (hzero : ∀ i, w i 0 = 1) :
    (∑ x ∈ (Finset.univ : Finset (ι → κ)).erase 0, ∏ i, w i (x i)) =
      (∏ i, (1 + ∑ z ∈ (Finset.univ : Finset κ).erase 0, w i z)) - 1 := by
  classical
  have htotal := Fintype.prod_sum w
  have hblock (i : ι) : 1 + ∑ z ∈ (Finset.univ : Finset κ).erase 0, w i z = ∑ z, w i z := by
    rw [← hzero i, add_comm]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  simp_rw [hblock]
  rw [htotal, eq_sub_iff_add_eq]
  have hz : (∏ i, w i ((0 : ι → κ) i)) = 1 := by simp [hzero]
  rw [← hz]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

/-- A uniform relative error in an output-word density controls every signed
insertion by its first absolute moment in the reference law. -/
theorem centered_insertion_bound {ι : Type*} [Fintype ι] (p r f : ι → ℝ)
    (err : ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, |r i - 1| ≤ err) :
    |(∑ i, p i * r i * f i) - ∑ i, p i * f i| ≤ err * ∑ i, p i * |f i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show p i * r i * f i - p i * f i = (r i - 1) * (p i * f i) by ring,
    abs_mul, abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_right (hr i) (mul_nonneg (hp i) (abs_nonneg _))

/-- Expand the exponential of a weighted sign sum in characters. A bound on
every character moment gives the generating function of independent biased
signs as a majorant. Set `x i = sinh (t * w i)` and `y i = cosh (t * w i)`
in the spatial tail estimate. -/
theorem character_product_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Finset ι → ℝ) (x y : ι → ℝ) (q A : ℝ) (hy : ∀ i, 0 ≤ y i)
    (hm : ∀ s, |m s| ≤ A * q ^ s.card) :
    |∑ s : Finset ι, m s * (∏ i ∈ s, x i) * ∏ i ∈ sᶜ, y i| ≤
      A * ∏ i, (q * |x i| + y i) := by
  classical
  rw [Fintype.prod_add (fun i => q * |x i|) y, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hpos : 0 ≤ ∏ i ∈ sᶜ, y i := Finset.prod_nonneg fun i _ => hy i
  rw [abs_mul, abs_mul, abs_of_nonneg hpos, Finset.abs_prod,
    Finset.prod_mul_distrib, Finset.prod_const]
  calc
    _ ≤ (A * q ^ s.card) * (∏ i ∈ s, |x i|) * ∏ i ∈ sᶜ, y i := by
      apply mul_le_mul_of_nonneg_right _ hpos
      exact mul_le_mul_of_nonneg_right (hm s) (Finset.prod_nonneg fun i _ => abs_nonneg (x i))
    _ = _ := by ring

end UnifiedTheory.Clay.YangMills.WilsonMagneticParity
