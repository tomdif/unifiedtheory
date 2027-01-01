/-
A gap does not imply that a box passes, from the structure used in `WilsonOneBoxGap` alone.

`Z(t;a,b,c) = 2^t + 2^a + 2^b + 2^c - 3` is symmetric in all four directions and is a trace of
powers of nonnegative eigenvalues: `2` once and `1` with multiplicity `2^a + 2^b + 2^c - 3`. The
gap is `log 2` in every volume, but the one-box test fails at every size. So comparing the first
passing box with the correlation length needs more of the Wilson theory than these axioms.
-/
import UnifiedTheory.Audit.WilsonOneBoxGap

set_option autoImplicit false
set_option linter.style.whitespace false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap

def toyMult (a b c : ℕ) : ℕ := 2^a + 2^b + 2^c - 3

lemma toyMult_cast (a b c : ℕ) : (toyMult a b c : ℝ) = 2^a + 2^b + 2^c - 3 := by
  unfold toyMult
  have h1 : 1 ≤ 2^a := Nat.one_le_two_pow
  have h2 : 1 ≤ 2^b := Nat.one_le_two_pow
  have h3 : 1 ≤ 2^c := Nat.one_le_two_pow
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- The example. -/
def toy : IsoTorus where
  Z t a b c := 2^t + 2^a + 2^b + 2^c - 3
  idx a b c := Option (Fin (toyMult a b c))
  lam _ _ _ i := i.elim 2 fun _ => 1
  swap_time _ _ _ _ := by ring
  swap_ab _ _ _ _ := by ring
  swap_bc _ _ _ _ := by ring
  pos t a b c _ _ _ _ := by
    have h : ∀ n : ℕ, (1:ℝ) ≤ 2^n := fun n => one_le_pow₀ (by norm_num)
    linarith [h t, h a, h b, h c]
  lam_nonneg _ _ _ i := by cases i <;> simp
  trace t a b c _ _ _ _ := by
    have h := hasSum_fintype fun i : Option (Fin (toyMult a b c)) =>
      (i.elim 2 fun _ => 1 : ℝ) ^ t
    rw [Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, toyMult_cast] at h
    convert h using 1; ring

/-- The gap is `log 2` in every volume. -/
theorem toy_gap (a b c : ℕ) : ∃ k, toy.lam a b c k = 2 ∧
    ∀ i, i ≠ k → toy.lam a b c i = 1/2 * toy.lam a b c k := by
  refine ⟨none, rfl, fun i hi => ?_⟩
  cases i with
  | none => exact absurd rfl hi
  | some j => change (1:ℝ) = 1/2 * 2; norm_num

/-- No box passes. -/
theorem toy_fails {t : ℕ} (ht : 1 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    ¬ toy.Good t (2*t) (2*t) (2*t) x := by
  intro h
  have h1 : g 0 = 1/2 := by unfold g; norm_num
  have h2 : 1/2 ≤ g x := h1 ▸ g_mono (le_refl 0) hx
  have h3 : g x * ((2:ℝ)^t + 2^(2*t) + 2^(2*t) + 2^(2*t) - 3) ^ 2
      ≤ 2^(2*t) + 2^(2*t) + 2^(2*t) + 2^(2*t) - 3 := h
  have h4 : (2:ℝ) ≤ 2^t := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  rw [show (2:ℝ)^(2*t) = (2^t)^2 by rw [← pow_mul, mul_comm]] at h3
  set y := (2:ℝ)^t
  have h5 : 5/2 * y^2 ≤ y + y^2 + y^2 + y^2 - 3 := by nlinarith
  have h6 : (5/2 * y^2)^2 ≤ (y + y^2 + y^2 + y^2 - 3)^2 := by gcongr
  have h7 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (y + y^2 + y^2 + y^2 - 3))
  nlinarith [mul_nonneg (sq_nonneg y) (by nlinarith : 0 ≤ y^2 - 4)]

end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.toy_gap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.toy_fails
