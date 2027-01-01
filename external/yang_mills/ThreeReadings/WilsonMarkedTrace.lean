import WilsonDiagonal

/-!
Change of basis and normalization for an ordinary finite trace with two
marked slabs. No spectral gap or positivity is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def partitionTrace (Q : Matrix I I ℂ) (P : ℕ) := (trace (Q^P)).re
def paired (Q F : Matrix I I ℂ) (n m : ℕ) := (trace (Fᴴ * Q^n * F * Q^m)).re

theorem scaled_partition (Q : Matrix I I ℂ) (r : ℝ) (P : ℕ) :
    partitionTrace ((r:ℂ) • Q) P = r^P * partitionTrace Q P := by
  rw [partitionTrace, smul_pow, trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem scaled_pair (Q F : Matrix I I ℂ) (r : ℝ) (n m W : ℕ) :
    paired ((r:ℂ) • Q) ((r:ℂ)^W • F) n m =
      r^(2*W+n+m) * paired Q F n m := by
  simp only [paired, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_pow, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

theorem diag_partition (x : I → ℝ) (P : ℕ) :
    partitionTrace (diagReal x) P = ∑ i, x i ^ P := by
  simp only [partitionTrace, diagReal, diagonal_pow, trace_diagonal, Pi.pow_apply,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem pair_entry (x : I → ℝ) (F : Matrix I I ℂ) (n m : ℕ) (j : I) :
    ((Fᴴ * diagReal x^n * F * diagReal x^m) j j).re =
      ∑ i, (x i)^n * (x j)^m * ‖F i j‖^2 := by
  rw [diagReal, diagonal_pow, diagonal_pow, mul_diagonal, mul_apply, Finset.sum_mul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def, Pi.pow_apply, Pi.pow_apply]
  rw [show conj (F i j) * (x i : ℂ)^n * F i j * (x j : ℂ)^m =
      (x i : ℂ)^n * (x j : ℂ)^m * (conj (F i j) * F i j) by ring,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem diag_pair (x : I → ℝ) (F : Matrix I I ℂ) (n m : ℕ) :
    paired (diagReal x) F n m = ∑ a : I × I, (x a.1)^n * (x a.2)^m * ‖F a.1 a.2‖^2 := by
  rw [paired, trace, Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => pair_entry x F n m j

variable (A : Strip)

def rotated (F : Op A) (W : ℕ) : SpecOp A :=
  ((radius A:ℂ)^W)⁻¹ • moveToBasis A F

theorem restore (F : Op A) (W : ℕ) :
    (radius A:ℂ)^W • rotated A F W = moveToBasis A F :=
  smul_inv_smul₀ (pow_ne_zero W (Complex.ofReal_ne_zero.mpr (radius_ne A))) _

theorem gram_rotated (F : Op A) (W : ℕ) :
    rotated A (Fᴴ * F) (2*W) = (rotated A F W)ᴴ * rotated A F W := by
  simp only [rotated, map_mul, moved_adjoint, conjTranspose_smul, star_inv₀, star_pow,
    Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
    two_mul, pow_add, mul_inv]

theorem free_scale (P : ℕ) :
    partitionTrace A.Q P = radius A ^ P * ∑ i, mode A i ^ P := by
  rw [← diag_partition, ← scaled_partition, ← moved_free, partitionTrace, ← moved_trace A, map_pow]
  rfl

theorem pair_scale (F : Op A) (W n m : ℕ) :
    paired A.Q F n m =
    radius A ^ (2*W+n+m) * paired (diagReal (mode A)) (rotated A F W) n m := by
  rw [← scaled_pair, restore, ← moved_free, paired, ← moved_trace A]
  simp only [map_mul, moved_adjoint, map_pow, paired]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
