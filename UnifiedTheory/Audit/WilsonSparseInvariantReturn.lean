/-
  Selected scalar bounds for sparse clocks, signed nodes and the return from an affine interval.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSparseInvariantReturn
open Finset
open scoped RealInnerProductSpace


theorem stride_drop (a D d d' t L : ℝ)
    (ht : 0 < t) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hscale : 1024*D*L ≤ a) (hskip : a < 32*D*t*d)
    (hstep : t*d' ≤ 4*L) : d' ≤ d / 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < D*t by positivity)
  have hh := mul_le_mul_of_nonneg_left hstep (show 0 ≤ D by linarith)
  nlinarith [mul_nonneg (show 0 ≤ D by linarith) hL]

theorem clock_charge (T U N L d h c : ℝ) (ht : 0 ≤ T) (hu : 0 < U)
    (hn : 0 ≤ N) (hl : 0 ≤ L) (hc : 0 < c) (hcap : T*U^2 ≤ c)
    (hbound : h ≤ 2*N*(d + 8*L/c)) :
    T*h ≤ 2*N*(T*d + 8*L/U^2) := by
  have he : T * (8*L/c) ≤ 8*L/U^2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hc (by positivity : 0 < U^2)]
    nlinarith [mul_le_mul_of_nonneg_right hcap hl]
  calc
    T*h ≤ T*(2*N*(d + 8*L/c)) := mul_le_mul_of_nonneg_left hbound ht
    _ = 2*N*(T*d + T*(8*L/c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem harmonic_charge (B Y j : ℝ) (hb : 0 < B) (hy : 0 < Y)
    (hj : 0 ≤ j) (hj' : j ≤ 3*Y) :
    B*(j^2/(64*B*Y^2)) ≤ 9/64 := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 64*B*Y^2)]
  have h := pow_le_pow_left₀ hj hj' 2
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]

theorem determinant_card : 6 * (16:ℕ)^3 = 24576 := by norm_num

theorem product_factor (a b c v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hc' : c ≤ 1) (hv : v ≤ a*b*c) :
    v ≤ a := by
  have h := mul_le_mul_of_nonneg_left hb' ha
  have h' := mul_le_mul_of_nonneg_left hc' (mul_nonneg ha hb)
  linarith

theorem negative_exclusion (u v a e : ℝ) (hv : 1-a ≤ v)
    (hu : v ≤ u) (he : e ≤ 1-u) (hs : a < e) : False := by
  linarith

theorem endpoint_extraction (n : ℕ) (a : Fin n → ℝ) (α : ℝ)
    (hα : 0 ≤ α) (hp : ∏ i, (1-a i) < α^n) : ∃ i, 1-α ≤ a i := by
  by_contra! h
  have hle : ∏ _i : Fin n, α ≤ ∏ i, (1-a i) :=
    Finset.prod_le_prod (fun _ _ => hα) (fun i _ => by linarith [h i])
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  exact (not_lt_of_ge hle) hp

theorem affine_removal (a b c δ : ℝ) (hc : 0 ≤ c)
    (ha : 4*b ≤ 3*a) (he : |c-(5*b-4*a)| ≤ δ) :
    b ≤ 3*δ := by
  rw [abs_le] at he
  linarith

end UnifiedTheory.Audit.WilsonSparseInvariantReturn
