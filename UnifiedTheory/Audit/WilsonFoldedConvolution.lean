/-
  A finite recovery inequality for pairs of convolution factors.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFoldedConvolution
open Finset
open scoped RealInnerProductSpace


open Real

theorem amgm_budget (x y b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : b^2 ≤ x*y) : 0 ≤ x+y-2*b := by
  by_contra! hn
  have h₁ : 0 < 2*b+(x+y) := by linarith
  have h₂ : 0 < (2*b-(x+y))*(2*b+(x+y)) :=
    mul_pos (by linarith) h₁
  nlinarith [sq_nonneg (x-y)]

theorem exp_pair (a b c t : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm : b^2 ≤ a*c) : 0 ≤ a*exp t + c*exp (-t) - 2*b := by
  apply amgm_budget _ _ _ (by positivity) (by positivity)
  calc
    _ ≤ a*c := hm
    _ = a*exp t*(c*exp (-t)) := by
      rw [exp_neg]
      field_simp

theorem log_pair (A B C : ℝ) (ha : 0 < A) (hb : 0 < B) (hm : B^2 ≤ A*C) :
    B*exp (log (A/B)) = A ∧ B*exp (-log (A/B)) ≤ C := by
  rw [exp_neg, exp_log (div_pos ha hb)]
  constructor
  · field_simp
  · rw [inv_div]
    field_simp
    nlinarith

theorem point_lower (a b c d A B C X Y Z t u : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : b^2 ≤ a*c)
    (hd : 0 < d) (hb : d ≤ B) (hy : d ≤ Y)
    (hA : B*exp t = A) (hC : B*exp (-t) ≤ C)
    (hX : Y*exp u = X) (hZ : Y*exp (-u) ≤ Z) :
    d^2 * (a*exp (t+u)+c*exp (-(t+u))-2*b) ≤
       a*A*X+c*C*Z-2*b*B*Y := by
  have hB := hd.trans_le hb
  have hY := hd.trans_le hy
  have h0 := exp_pair a b c (t+u) ha hc hm
  have h1 : d^2 ≤ B*Y := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hy)]
  have h2 : Y*exp (-u) > 0 := by positivity
  have h3 := mul_le_mul hC hZ h2.le (le_trans (by positivity) hC)
  calc
    _ ≤ B*Y*(a*exp (t+u)+c*exp (-(t+u))-2*b) :=
      mul_le_mul_of_nonneg_right h1 h0
    _ ≤ _ := by
      rw [← hA, ← hX, neg_add, exp_add, exp_add]
      nlinarith only [mul_le_mul_of_nonneg_left h3 hc]

theorem tangent (x v : ℝ) : exp v * (x-v+1) ≤ exp x := by
  calc
    _ ≤ exp v * exp (x-v) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le
    _ = exp x := by rw [← exp_add, add_sub_cancel]

variable {ι : Type*} [Fintype ι]

theorem exponential_mean (T : ι → ℝ) (v : ℝ)
    (hv : ∑ i, T i = (Fintype.card ι:ℝ)*v) :
    (Fintype.card ι:ℝ)*exp v ≤ ∑ i, exp (T i) := by
  calc
    _ = ∑ i, exp v * (T i-v+1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hv]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => tangent (T i) _)

theorem pair_sum (T : ι → ℝ) (π : Equiv.Perm ι) (v : ℝ)
    (hv : 2 * ∑ i, T i = (Fintype.card ι:ℝ)*v) :
    ∑ i, (T i+T (π i)) = (Fintype.card ι:ℝ)*v := by
  rw [Finset.sum_add_distrib, Equiv.sum_comp π T]
  linarith

theorem recovery_row (a b c d : ℝ) (A B C T : ι → ℝ) (π : Equiv.Perm ι) (v : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : b^2 ≤ a*c)
    (hd : 0 < d) (hB : ∀ i, d ≤ B i)
    (hyp : ∀ i, B i*exp (T i) = A i ∧ B i*exp (-T i) ≤ C i)
    (hv : 2 * ∑ i, T i = (Fintype.card ι:ℝ)*v) :
    d^2 * Fintype.card ι * (a*exp v + c*exp (-v)-2*b) ≤
    ∑ i, (a*A i*A (π i)+c*C i*C (π i)-2*b*B i*B (π i)) := by
  let S := fun i => T i+T (π i)
  have hh : ∑ i, S i = (Fintype.card ι:ℝ)*v := pair_sum T π v hv
  have hh' : ∑ i, -S i = (Fintype.card ι:ℝ)*(-v) := by
    rw [Finset.sum_neg_distrib, hh, mul_neg]
  have h1 := mul_le_mul_of_nonneg_left (exponential_mean S v hh) ha
  have h2 := mul_le_mul_of_nonneg_left (exponential_mean (fun i => -S i) (-v) hh') hc
  calc
    _ ≤ ∑ i, d^2 * (a*exp (S i)+c*exp (-S i)-2*b) := by
      rw [← Finset.mul_sum, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [h1,h2]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact point_lower a b c d (A i) (B i) (C i) (A (π i)) (B (π i))
        (C (π i)) (T i) (T (π i)) ha hc hm hd (hB i) (hB (π i))
        (hyp i).1 (hyp i).2 (hyp (π i)).1 (hyp (π i)).2

/-- Counting measure version. For a group take the permutation x ↦ w-z-x. -/
theorem midpoint_recovery [Nonempty ι] (a b c A B C : ι → ℝ)
    (π : ι → Equiv.Perm ι) (d M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, b i ^ 2 ≤ a i*c i)
    (hd : 0 < d) (hB : ∀ i, d ≤ B i) (hA : ∀ i, 0 < A i)
    (hmid : ∀ i, B i ^ 2 ≤ A i*C i)
    (hM : M^2 ≤ (∑ z, a z)*(∑ z, c z)) :
    d^2 * Fintype.card ι * (2*M-2*∑ z, b z) ≤
      ∑ z, ∑ i, (a z*A i*A (π z i)+c z*C i*C (π z i)-2*b z*B i*B (π z i)) := by
  let T := fun i => log (A i/B i)
  let v := (2 * ∑ i, T i)/(Fintype.card ι:ℝ)
  have hv : 2 * ∑ i, T i = (Fintype.card ι:ℝ)*v := by
    unfold v
    have hp : 0 < (Fintype.card ι:ℝ) := by positivity
    field_simp
  have hyp : ∀ i, B i*exp (T i) = A i ∧ B i*exp (-T i) ≤ C i :=
    fun i => log_pair _ _ _ (hA i) (hd.trans_le (hB i)) (hmid i)
  have h0 := exp_pair _ _ _ v (Finset.sum_nonneg (fun z _ => ha z))
                (Finset.sum_nonneg (fun z _ => hc z)) hM
  calc
    _ ≤ ∑ z, d^2 * Fintype.card ι * (a z*exp v+c z*exp (-v)-2*b z) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ ≤ _ := Finset.sum_le_sum fun z _ =>
      recovery_row _ _ _ d A B C T (π z) v (ha z) (hc z) (hm z) hd hB hyp hv

end UnifiedTheory.Audit.WilsonFoldedConvolution

