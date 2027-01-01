/-
Algebra for WILSON_FIXED_SLAB_TRIALS.md, WILSON_FIXED_SLAB_READINGS.md
and WILSON_GROWING_SLAB.md. Analytic kernel bounds and measure
identifications are separate from these Hilbert space statements.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonFixedSlab
open scoped RealInnerProductSpace
open Finset

section Forms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q P : E →ₗ[ℝ] E}

def Orth (R : E →ₗ[ℝ] E) : Prop :=
  (∀ x, R (R x) = R x) ∧ (∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫)

theorem absorption (hQ : Orth Q) (x : E) :
    ⟪Q x, x⟫ = ‖Q x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← hQ.2 (Q x) x, hQ.1]

theorem commute_pair (hP : Orth P) (hQ : Orth Q)
    (hc : ∀ x, P (Q x) = Q (P x)) (f : E) :
    ⟪P f, Q f⟫ = ‖Q (P f)‖ ^ 2 := by
  rw [← absorption hQ, ← hc, hP.2 (Q f) (P f), hP.1, real_inner_comm]

theorem projected_cross (hP : Orth P) (hQ : Orth Q)
    (hc : ∀ x, P (Q x) = Q (P x)) {v w : E}
    (hp : P v = v) (hq : Q w = w) :
    ⟪v,w⟫ = ⟪Q v,P w⟫ := by
  rw [← hP.2, hc, hp, hQ.2, hq]

theorem outward_pair (hQ : Orth Q) (f : E) :
    ⟪Q (P f), P f⟫ = ‖Q (P f)‖ ^ 2 := absorption hQ _

theorem low_leakage (f : E) :
    Q (f - P f) = Q f - Q (P f) := map_sub _ _ _

theorem high_pair (hQ : Orth Q) (v e r f : E)
    (he : ⟪v-e,r⟫ = 0) (hf : Q f = Q v + Q r) :
    ⟪v-e,Q f⟫ = ‖Q v‖ ^ 2 - ⟪e,Q v⟫ - ⟪v-e,r-Q r⟫ := by
  have hv : ⟪v,Q v⟫ = ‖Q v‖ ^ 2 := by rw [real_inner_comm, absorption hQ]
  rw [hf, inner_add_right, inner_sub_right, he, inner_sub_left v e, hv]
  ring

theorem pair_cost {v w : E} (hP : Orth P) (hQ : Orth Q)
    (hc : ∀ x, P (Q x) = Q (P x)) (hp : P v = v) (hq : Q w = w) :
    2*⟪v,w⟫ ≤ ‖Q v‖ ^ 2 + ‖P w‖ ^ 2 := by
  rw [projected_cross hP hQ hc hp hq]
  have hn := sq_nonneg ‖Q v - P w‖
  rw [norm_sub_sq_real] at hn
  linarith

/-- The missing term in the boundary square is (B-C)Cf. -/
theorem boundary_square (A B C : E →ₗ[ℝ] E) (f : E)
    (h : B f = C f) (h' : B (A f) = C (A f)) :
    (A+B) ((A+B) f) = (A+C) ((A+C) f) + (B-C) (C f) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, h, h']
  abel

theorem square_test (F X : E) (H : E →ₗ[ℝ] E) (η r : ℝ)
    (hs : ∀ x y, ⟪H x,y⟫ = ⟪x,H y⟫)
    (hp : 0 ≤ ⟪F,H F⟫) (ht : 0 ≤ η)
    (hr : r ≤ ‖X-H (H F+(2*η) • F)‖^2) :
    r ≤ ‖X-H (H F+(2*η) • F)‖^2 + η^2*⟪F,H (H F+(2*η) • F)⟫ := by
  refine le_trans hr (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ?_))
  rw [← hs, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_comm F (H F)]
  positivity

omit [InnerProductSpace ℝ E] in
theorem additive_obstruction {x y z : E} :
    ‖x-y‖ ≤ ‖x-(y+z)‖+‖z‖ := by
  have h := norm_add_le (x-(y+z)) z
  rw [← sub_sub, sub_add_cancel, sub_sub] at h
  exact h

theorem project_part (hQ : Orth Q) (f g : E) :
    ⟪Q f,g⟫ = ⟪Q f,Q g⟫ := by
  rw [← hQ.2 (Q f), hQ.1]

theorem test_sum {ι : Type*} (s : Finset ι) (R : ι → E →ₗ[ℝ] E)
    (h : ∀ i ∈ s, Orth (R i)) (f x : E) :
    ⟪∑ i ∈ s, R i f,x⟫ = ∑ i ∈ s, ⟪R i f,R i x⟫ := by
  rw [sum_inner]
  exact sum_congr rfl fun i hi => project_part (h i hi) f x

end Forms

section Tail
theorem deletion_ratio :
    (1:ℝ)/13^2 + (8/13)^4/(1-(8/13)^2) < 1/4 := by norm_num

theorem series_weight {x : ℝ} (hu : x ≤ 13/40000) :
    (6-5*x)/(1-x)^2 ≤ 7 := by
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  nlinarith [sq_nonneg x]

theorem tail_strength {g : ℝ} (hp : 0 < g) (hg : g ≤ 1/40000) :
    (3/10)*13^6*g^5*7 < g^3/128 := by
  have h : 21/10 * (13:ℝ)^6 * g^2 < 1/128 := by
    have hsq : g^2 ≤ (1/40000:ℝ)^2 := pow_le_pow_left₀ hp.le hg 2
    linarith
  linarith only [mul_lt_mul_of_pos_right h (show 0 < g^3 by positivity)]

theorem block_component {a p r : ℝ} (hp : a/64 ≤ p) (hr : r ≤ a/128) :
    a/128 ≤ p-r := by linarith

theorem block_sum {V d a w : ℝ} (hV : 0 ≤ V) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hw : a/128 ≤ w) :
    V*d*a^2/1048576 ≤ V/64*d*w^2 := by
  have hs := pow_le_pow_left₀ (show 0 ≤ a/128 by positivity) hw 2
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hV hd)]

theorem exterior_step {cut near far value eps : ℝ}
    (h : value = cut + near + far) (hn : -eps ≤ near)
    (hf : -eps ≤ far) (hv : value ≤ eps) : cut ≤ 3*eps := by linarith

theorem normalized_contradiction {d x r t : ℝ} (h : d + x = 1)
    (hd : d ≤ 1/4) (hr : r ≤ 1/4) (ht : t ≤ 1/4)
    (hx : x ≤ t + r) : False := by linarith

end Tail
end UnifiedTheory.Audit.WilsonFixedSlab
