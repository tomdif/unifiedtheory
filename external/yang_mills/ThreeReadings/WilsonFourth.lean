import WilsonClock
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
One ordinary four-insertion bound dominates the two thermal marginals.
For a slab matrix F and diagonal D, use tr((F D F*)²) = tr((D F* F)²).
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonClock
open Matrix
open scoped BigOperators ComplexConjugate
variable {I : Type*} [Fintype I]
    (F : Matrix I I ℂ) (d : I → ℝ)

def energy (A : Matrix I I ℂ) := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem diag_le (A : Matrix I I ℂ) : ∑ i, ‖A i i‖ ^ 2 ≤ energy A :=
  Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem trace_real_sq (A : Matrix I I ℂ) :
    (trace (A * A)).re = ∑ i, ∑ j, (A i j * A j i).re := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum]

theorem trace_upper (A : Matrix I I ℂ) : (trace (A*A)).re ≤ energy A := by
  rw [trace_real_sq]
  have h (z w : ℂ) : (z*w).re ≤ ‖z‖^2/2 + ‖w‖^2/2 := by
    apply (Complex.re_le_norm (z*w)).trans
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    h (A i j) (A j i)).trans ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => ‖A j i‖ ^ 2)]
  unfold energy
  exact le_of_eq (by ring)

theorem trace_exact (A : Matrix I I ℂ) (h : Aᴴ = A) :
    (trace (A*A)).re = energy A := by
  rw [trace_real_sq]
  unfold energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : A j i = conj (A i j) := by
    conv_lhs => rw [← h]
    rfl
  rw [he, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

def mark (i j : I) := d j * ‖F i j‖^2

variable [DecidableEq I]

def scale : Matrix I I ℂ := Matrix.diagonal (fun j => (d j : ℂ))

def fourth := energy (scale d * (Fᴴ * F))

theorem row_value (i : I) :
    (F * scale d * Fᴴ) i i = ↑(∑ j, mark F d i j) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scale, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
    mul_comm (F i j), mul_assoc, mul_comm (F i j), ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, mark, Complex.ofReal_mul]

theorem col_value (j : I) :
    (scale d * (Fᴴ * F)) j j = ↑(∑ i, mark F d i j) := by
  rw [scale, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, mark, Complex.ofReal_mul]

theorem row_fourth :
    (∑ i, (∑ j, mark F d i j)^2) ≤ fourth F d := by
  let A := F * scale d * Fᴴ
  let B := scale d * (Fᴴ * F)
  have hd : (scale d)ᴴ = scale d := by
    ext i j
    by_cases h : i = j
    · subst j; simp [scale]
    · simp [scale, h, Ne.symm h]
  have ha : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]
  have he : trace (A*A) = trace (B*B) := by
    unfold A B
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm F]
    simp only [Matrix.mul_assoc]
  have h := diag_le A
  rw [← trace_exact A ha, he] at h
  apply le_trans _ (h.trans (trace_upper B))
  refine Finset.sum_le_sum fun i _ => ?_
  unfold A
  rw [row_value, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem col_fourth :
    (∑ j, (∑ i, mark F d i j)^2) ≤ fourth F d := by
  apply le_trans _ (diag_le (scale d * (Fᴴ * F)))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [col_value, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end UnifiedTheory.Clay.YangMills.WilsonClock
end
