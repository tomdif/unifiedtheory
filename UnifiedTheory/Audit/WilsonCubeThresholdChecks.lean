/-
  Finite Gram inequality for the Fourier correction and scalar constants.
  The Wilson input and the construction of the analytic limit are separate.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonCubeThresholdChecks
open scoped RealInnerProductSpace BigOperators

section Vectors
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem one_square (c : ι → ℝ) (v : ι → H) :
    0 ≤ ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ := by
  have hh := real_inner_self_nonneg (x := ∑ i, c i • v i)
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at hh
  have comm : ∀ i j, c i * (c j * ⟪v j,v i⟫) = c i * (c j * ⟪v i,v j⟫) := by
    intro i j
    rw [real_inner_comm (v j) (v i)]
  simp only [mul_assoc]
  refine hh.trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => comm i j

theorem two_squares (a b : ι → ℝ) (v : ι → H) :
    0 ≤ ∑ i, ∑ j, (a i * a j + b i * b j) * ⟪v i, v j⟫ := by
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (one_square a v) (one_square b v)

theorem pair_compare (u v : H) (a r b : ℝ)
    (h : a+r = b ∨ (a+r ≤ b ∧ 0 ≤ ⟪u,v⟫)) :
    (a+r)*⟪u,v⟫ ≤ b*⟪u,v⟫ := by
  rcases h with he | ⟨hb,hp⟩
  · rw [he]
  · exact mul_le_mul_of_nonneg_right hb hp

theorem gram_bound (A R B : ι → ι → ℝ) (v : ι → H)
    (hR : 0 ≤ ∑ i, ∑ j, R i j * ⟪v i, v j⟫)
    (h : ∀ i j, A i j + R i j = B i j ∨
                 (A i j + R i j ≤ B i j ∧ 0 ≤ ⟪v i, v j⟫)) :
    (∑ i, ∑ j, A i j * ⟪v i, v j⟫) ≤ ∑ i, ∑ j, B i j * ⟪v i, v j⟫ := by
  have h' : (∑ i, ∑ j, (A i j + R i j) * ⟪v i, v j⟫) ≤
              ∑ i, ∑ j, B i j * ⟪v i, v j⟫ := by
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pair_compare _ _ _ _ _ (h i j)
  simp only [add_mul, Finset.sum_add_distrib] at h'
  exact le_trans (le_add_of_nonneg_right hR) h'

theorem time_charge (u v : H) :
    -(‖u‖^2+‖v‖^2) ≤ 2*⟪u,v⟫ := by
  have h := sq_nonneg ‖u+v‖
  rw [norm_add_sq_real] at h
  linarith

end Vectors

theorem critical_positive (g b u a k : ℝ)
    (ha : 0 < a) (hu : 0 < u)
    (h : (b+54*a*(k-1))/u < g) :
    0 < (u/a)*(g-(b+54*a*(k-1))/u) :=
  mul_pos (div_pos hu ha) (sub_pos.mpr h)

theorem coercive (g b u a k q v e d : ℝ)
    (ha : 0 < a) (hu : 0 < u)
    (h1 : g*u*e-d ≤ a*v+b*e) (h2 : v-54*(k-1)*e ≤ q) :
    (u/a)*(g-(b+54*a*(k-1))/u)*e-d/a ≤ q := by
  have hc := mul_le_mul_of_nonneg_left h2 ha.le
  have he : (u/a)*(g-(b+54*a*(k-1))/u)*e-d/a =
       ((u*g-b-54*a*(k-1))*e-d)/a := by
    field_simp
    ring
  rw [he, div_le_iff₀ ha]
  linarith

theorem tail (m a b u r : ℝ)
    (ha : a ≤ 1-b) (hb : 1+m = u+b) (hr : r ≤ m) : a+r ≤ u := by
  linarith

theorem variance_to_dissipation (e v g d : ℝ) (he : 0 ≤ e) (hv : 0 ≤ v)
    (hg : 0 ≤ g) (hd : 0 ≤ d) (h : g*e^2 ≤ v*(e+d)) : g*(e-d) ≤ v := by
  by_cases hz : e+d=0
  · have : e = 0 := by linarith
    rw [this]
    nlinarith
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (add_nonneg he hd) (Ne.symm hz))
  nlinarith [mul_nonneg hg (sq_nonneg d)]

theorem table_row :
    (62463/1000000:ℝ) < 1/16 ∧ 2*3^3 = (54:ℕ) := by norm_num

end UnifiedTheory.Audit.WilsonCubeThresholdChecks
