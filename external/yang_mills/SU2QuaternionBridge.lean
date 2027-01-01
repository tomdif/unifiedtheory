import SmoothedRectangleAction
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.Adjugate

/- Explicit quaternion coordinates for the actual external SU2 gauge.
Adapted from the repository's SU2QuaternionCoordinates/Equivalence proofs;
all statements here are replayed with the pinned external Lean toolchain. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSU2QuaternionBridge
open YM YM.RG Matrix
open ExternalSU2ConstantField
open scoped Quaternion RealInnerProductSpace Matrix.Norms.Frobenius

abbrev TwoMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev matrix (u : SU2.El) : TwoMatrix := u.val.val

/-- For `q = a + b i + c j + d k`, the matrix is
`[[a + b I, c + d I], [-c + d I, a - b I]]`. -/
def toMatrix (q : Quaternion ℝ) : TwoMatrix :=
  !![Complex.mk q.re q.imI, Complex.mk q.imJ q.imK;
     Complex.mk (-q.imJ) q.imK, Complex.mk q.re (-q.imI)]

@[simp] theorem toMatrix_zero : toMatrix 0 = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toMatrix]

@[simp] theorem toMatrix_one : toMatrix 1 = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toMatrix]

theorem toMatrix_add (p q : Quaternion ℝ) : toMatrix (p + q) = toMatrix p + toMatrix q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toMatrix] <;> ring

/-- This coordinate map preserves the actual quaternion multiplication law. -/
theorem toMatrix_mul (p q : Quaternion ℝ) : toMatrix (p * q) = toMatrix p * toMatrix q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem toMatrix_star (q : Quaternion ℝ) : toMatrix (star q) = star (toMatrix q) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toMatrix, Matrix.star_apply]

theorem toMatrix_real (a : ℝ) : toMatrix (a : Quaternion ℝ) = (a : ℂ) • (1 : TwoMatrix) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [toMatrix]

/-- The unnormalized fundamental trace has the required factor of two. -/
theorem trace_toMatrix (q : Quaternion ℝ) : Matrix.trace (toMatrix q) = (2 * q.re : ℝ) := by
  apply Complex.ext
  · simp [toMatrix, Matrix.trace, Fin.sum_univ_two]
    ring
  · simp [toMatrix, Matrix.trace, Fin.sum_univ_two]

/-- The determinant is the quaternion norm squared. -/
theorem det_toMatrix (q : Quaternion ℝ) :
    Matrix.det (toMatrix q) = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [Quaternion.normSq_def']
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    simp [toMatrix, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im] <;>
    ring

theorem realTrace_toMatrix (q : Quaternion ℝ) : (Matrix.trace (toMatrix q)).re = 2 * q.re := by
  rw [trace_toMatrix]
  rfl

theorem trace_im_toMatrix (q : Quaternion ℝ) : (Matrix.trace (toMatrix q)).im = 0 := by
  rw [trace_toMatrix]
  rfl

/-- The real trace pairing is exactly twice the Euclidean quaternion pairing. -/
theorem realTrace_toMatrix_mul_star (p q : Quaternion ℝ) :
    (Matrix.trace (toMatrix p * star (toMatrix q))).re = 2 * inner ℝ p q := by
  rw [← toMatrix_star, ← toMatrix_mul, realTrace_toMatrix, Quaternion.inner_def]

def fromMatrix (A : TwoMatrix) : ℍ :=
  ⟨(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im⟩

theorem fromMatrix_toMatrix (q : ℍ) : fromMatrix (toMatrix q)=q := by
  apply Quaternion.ext <;> simp [fromMatrix,toMatrix]

theorem toMatrix_injective : Function.Injective toMatrix :=
  Function.HasLeftInverse.injective ⟨fromMatrix,fromMatrix_toMatrix⟩

theorem adjugate_eq_star (u : SU2.El) : adjugate (matrix u)=star (matrix u) := by
  have hd : (matrix u).det=1 := u.property
  calc
    _ = (star (matrix u)*matrix u)*adjugate (matrix u) := by rw [show star (matrix u)*matrix u=1 from SU2.mat_star_mul u,one_mul]
    _ = star (matrix u) := by rw [mul_assoc,Matrix.mul_adjugate,hd,one_smul,mul_one]

theorem entry11 (u : SU2.El) : matrix u 1 1=star (matrix u 0 0) := by
  have h := congrArg (fun M : TwoMatrix => M 0 0) (adjugate_eq_star u)
  simpa [Matrix.adjugate_fin_two,Matrix.star_apply] using h

theorem entry10 (u : SU2.El) : matrix u 1 0 = -star (matrix u 0 1) := by
  have h := congrArg (fun M : TwoMatrix => M 1 0) (adjugate_eq_star u)
  have he : -matrix u 1 0=star (matrix u 0 1) := by
    simpa [Matrix.adjugate_fin_two,Matrix.star_apply] using h
  linear_combination -he

def encode (u : SU2.El) : ℍ := fromMatrix (matrix u)

theorem toMatrix_encode (u : SU2.El) : toMatrix (encode u)=matrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toMatrix,encode,fromMatrix,entry10,entry11]

theorem encode_norm (u : SU2.El) : ‖encode u‖=1 := by
  have hd : (matrix u).det=1 := u.property
  have hh := congrArg Matrix.det (toMatrix_encode u)
  rw [det_toMatrix,hd] at hh
  have hn : Quaternion.normSq (encode u)=1 := by simpa using congrArg Complex.re hh
  rw [Quaternion.normSq_eq_norm_mul_self] at hn
  nlinarith [norm_nonneg (encode u)]

def decode (q : ℍ) (hq : ‖q‖=1) : SU2.El := by
  have hn : Quaternion.normSq q=1 := by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
  have hm : toMatrix q*star (toMatrix q)=1 := by
    rw [← toMatrix_star,← toMatrix_mul,Quaternion.self_mul_star,hn]
    exact toMatrix_one
  exact ⟨⟨toMatrix q,Matrix.mem_unitaryGroup_iff.mpr hm⟩,by
    change (toMatrix q).det=1
    rw [det_toMatrix,hn]; norm_num⟩

theorem encode_decode (q : ℍ) (hq : ‖q‖=1) : encode (decode q hq)=q :=
  fromMatrix_toMatrix q

theorem encode_one : encode 1=1 := by
  apply toMatrix_injective
  rw [toMatrix_encode,toMatrix_one]
  rfl

theorem encode_mul (u v : SU2.El) : encode (u*v)=encode u*encode v := by
  apply toMatrix_injective
  rw [toMatrix_encode,toMatrix_mul,toMatrix_encode,toMatrix_encode]
  rfl

theorem encode_inv (u : SU2.El) : encode u⁻¹=star (encode u) := by
  apply toMatrix_injective
  rw [toMatrix_encode,toMatrix_star,toMatrix_encode]
  rfl

theorem price_encode (u : SU2.El) : SU2.price u=1-(encode u).re := by
  change 1-(matrix u).trace.re/2=1-(encode u).re
  rw [← toMatrix_encode,realTrace_toMatrix]
  ring

theorem pair_price (u v : SU2.El) : SU2.price (u*v⁻¹)=1-inner ℝ (encode u) (encode v) := by
  rw [price_encode,encode_mul,encode_inv,Quaternion.inner_def]

theorem chord_encode (u : SU2.El) : SU2.chord u=‖encode u-1‖ := by
  apply (sq_eq_sq₀ (SU2.chord_nonneg u) (norm_nonneg _)).mp
  rw [SU2.chord_price,price_encode,norm_sub_sq_real,encode_norm,norm_one]
  simp only [Quaternion.inner_def,star_one,mul_one]
  ring

end UnifiedTheory.Clay.YangMills.ExternalSU2QuaternionBridge

