/- Complete-pair frame alignment. A small average comparison energy and
single-site replacement minimality control the diameter, with no cardinality
loss. The application must prove the replacement inequality from its actual
energy; this lemma makes no claim about a Gibbs law or a spectral gap. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.FiniteFrameAlignment
noncomputable section
open Finset

variable {I : Type*} [Fintype I] [Nonempty I]

/-- `d` is a squared distance; `a` is a pair energy. The local comparison is
the consequence of replacing one minimizing-frame value by another value.
The bound does not require symmetry of the pair energy. -/
theorem diameter_bound (a d : I → I → ℝ) (ε : ℝ)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ 2 * d x y + 2 * d y z)
    (hcompare : ∀ x y, d x y ≤ 2 * a x y + 2 * ε)
    (henergy : (∑ x, ∑ y, a x y) ≤ (Fintype.card I : ℝ) ^ 2 * ε)
    (hlocal : ∀ x z, (∑ y, (a x y + a y x)) ≤
      4 * (∑ y, d z y) + 4 * (Fintype.card I : ℝ) * ε)
    (x z : I) : d x z ≤ 88 * ε := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos (α := I))
  have hsum : (∑ i, ∑ j, d i j) ≤ 4 * N ^ 2 * ε := by
    have h := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => hcompare i j))
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum] at h
    change (∑ i, ∑ j, d i j) ≤ 2 * (∑ i, ∑ j, a i j) + N * (N * (2 * ε)) at h
    change (∑ i, ∑ j, a i j) ≤ N ^ 2 * ε at henergy
    nlinarith
  have hrow : ∃ w : I, (∑ y, d w y) ≤ 4 * N * ε := by
    have h : (∑ i, ∑ j, d i j) ≤ ∑ _i : I, 4 * N * ε := by
      apply hsum.trans_eq
      simp only [sum_const, card_univ, nsmul_eq_mul]
      change 4 * N ^ 2 * ε = N * (4 * N * ε)
      ring
    obtain ⟨w, _, hw⟩ := exists_le_of_sum_le (univ_nonempty : (univ : Finset I).Nonempty) h
    exact ⟨w, hw⟩
  obtain ⟨w, hw⟩ := hrow
  have hrows (i : I) : (∑ j, d i j) ≤ 22 * N * ε := by
    have h1 := sum_le_sum (s := univ) (fun j _ => hcompare i j)
    have h2 := sum_le_sum (s := univ) (fun j _ => hcompare j i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h1 h2
    simp only [hsymm _ i] at h2
    have hl := hlocal i w
    simp only [sum_add_distrib] at hl
    change (∑ j, d i j) ≤ 2 * (∑ j, a i j) + 2 * (N * ε) at h1
    change (∑ j, d i j) ≤ 2 * (∑ j, a j i) + 2 * (N * ε) at h2
    change (∑ j, a i j) + (∑ j, a j i) ≤ 4 * (∑ j, d w j) + 4 * N * ε at hl
    linarith
  have h := sum_le_sum (s := univ) (fun j _ => htriangle x j z)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  rw [show (∑ j, d j z) = ∑ j, d z j from sum_congr rfl (fun j _ => hsymm j z)] at h
  have hh : N * d x z ≤ N * (88 * ε) := by
    have hx := hrows x
    have hz := hrows z
    change N * d x z ≤ 2 * (∑ j, d x j) + 2 * (∑ j, d z j) at h
    nlinarith
  exact (mul_le_mul_iff_right₀ hN).mp hh

end
end UnifiedTheory.Clay.YangMills.FiniteFrameAlignment
