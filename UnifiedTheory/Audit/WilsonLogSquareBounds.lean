/-
  Square identities and traces of nonsymmetric velocity derivatives.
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
namespace UnifiedTheory.Audit.WilsonLogSquareBounds
open Finset
open scoped RealInnerProductSpace


section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projector_defect (x y : E) :
    ‖x‖^2-(2*⟪x,y⟫-‖y‖^2)=‖x-y‖^2 := by
  rw [norm_sub_sq_real]
  ring

theorem projection_bound (x y : E) :
    2*⟪x,y⟫-‖y‖^2 ≤ ‖x‖^2 := by
  exact sub_nonneg.mp ((projector_defect x y).symm ▸ sq_nonneg ‖x-y‖)

end Hilbert

section Trace
variable {ι : Type*}

def pairing (s : Finset ι) (u v : ι → ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, u i j*v j i

theorem trace_commute (s : Finset ι) (u v : ι → ι → ℝ) :
    pairing s u v = pairing s v u := by
  unfold pairing
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem trace_error (s : Finset ι) (u v : ι → ι → ℝ) :
    pairing s (fun i j => u i j+v i j) (fun i j => u i j+v i j)
       = pairing s u u+2*pairing s u v+pairing s v v := by
  have he := trace_commute s u v
  unfold pairing at he ⊢
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  linarith

theorem trace_bound (s : Finset ι) (u : ι → ι → ℝ) :
    |pairing s u u| ≤ ∑ i ∈ s, ∑ j ∈ s, (u i j)^2 := by
  have he : (∑ i ∈ s, ∑ j ∈ s, (u j i)^2) =
      ∑ i ∈ s, ∑ j ∈ s, (u i j)^2 := by rw [Finset.sum_comm]
  have h : 2*|pairing s u u| ≤
      ∑ i ∈ s, ∑ j ∈ s, ((u i j)^2+(u j i)^2) := by
    unfold pairing
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ s)
       (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ s)
       (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    nlinarith only [sq_nonneg (|u i j|-|u j i|),sq_abs (u i j),sq_abs (u j i)]
  simp only [Finset.sum_add_distrib] at h
  linarith

end Trace

theorem quadratic_gauge_cost (g L : ℝ) (hL : 0 < L)
    (hg : 0 ≤ g) (hx : g*L ≤ 1) :
    g^2/L^2 ≤ g/L^3 ∧ g^3/L ≤ g/L^3 ∧ g^4 ≤ g/L^3 := by
  have hx' := mul_nonneg hg hL.le
  have h1 : (g*L)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hx' hx 2
  have h2 : (g*L)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hx' hx 3
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hx hg]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h1 hg]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h2 hg]

end UnifiedTheory.Audit.WilsonLogSquareBounds

