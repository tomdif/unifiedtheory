import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
A symmetric finite transfer may have negative eigenvalues. Choose an
eigenvalue of maximal absolute value, with its sign, and use the same
orthonormal basis for the free and marked slabs. The period is even.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

/-- A nonzero Hermitian matrix on an arbitrary finite set of cut states. -/
structure Strip where
  State : Type
  fin : Fintype State
  dec : DecidableEq State
  Q : Matrix State State ℂ
  herm : Q.IsHermitian
  live : Q ≠ 0

attribute [instance] Strip.fin Strip.dec

variable (A : Strip)

abbrev Op := Matrix A.State A.State ℂ

theorem nonzero_value : ∃ i, A.herm.eigenvalues i ≠ 0 := by
  have h := mt A.herm.eigenvalues_eq_zero_iff.mp A.live
  exact Function.ne_iff.mp h

theorem max_value : ∃ i, ∀ j, |A.herm.eigenvalues j| ≤ |A.herm.eigenvalues i| := by
  obtain ⟨j,_⟩ := nonzero_value A
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun i => |A.herm.eigenvalues i|) ⟨j,Finset.mem_univ _⟩
  exact ⟨i,fun l => h l (Finset.mem_univ _)⟩

def principal := (max_value A).choose
def radius := A.herm.eigenvalues (principal A)

theorem radius_ne : radius A ≠ 0 := by
  obtain ⟨j,hj⟩ := nonzero_value A
  exact abs_pos.mp ((abs_pos.mpr hj).trans_le ((max_value A).choose_spec j))

def modes := Fintype.card A.State - 1

theorem count : Fintype.card A.State = modes A + 1 := by
  haveI : Nonempty A.State := ⟨principal A⟩
  exact (Nat.sub_add_cancel (Fintype.card_pos (α := A.State))).symm

def orderModes : A.State ≃ Fin (modes A + 1) :=
  let e := Fintype.equivFinOfCardEq (count A)
  e.trans (Equiv.swap (e (principal A)) 0)

theorem first_mode : (orderModes A).symm 0 = principal A := by
  apply (orderModes A).injective
  rw [Equiv.apply_symm_apply]
  simp [orderModes]

def mode (i : Fin (modes A + 1)) := A.herm.eigenvalues ((orderModes A).symm i) / radius A

theorem mode_one : mode A 0 = 1 := by
  rw [mode,first_mode]
  exact div_self (radius_ne A)

theorem mode_bound (i : Fin (modes A + 1)) : |mode A i| ≤ 1 := by
  rw [mode,abs_div,div_le_one (abs_pos.mpr (radius_ne A))]
  exact (max_value A).choose_spec _

abbrev SpecOp := Matrix (Fin (modes A + 1)) (Fin (modes A + 1)) ℂ

def moveToBasis : Op A ≃ₐ[ℂ] SpecOp A :=
  (conjStarAlgAut ℂ (Op A) (star A.herm.eigenvectorUnitary)).toAlgEquiv.trans
    (reindexAlgEquiv ℂ ℂ (orderModes A))

theorem moved_adjoint (F : Op A) :
    moveToBasis A Fᴴ = (moveToBasis A F)ᴴ := by
  let e := orderModes A
  let U := conjStarAlgAut ℂ (Op A) (star A.herm.eigenvectorUnitary)
  change reindex e e (U Fᴴ) = (reindex e e (U F))ᴴ
  rw [conjTranspose_reindex, ← star_eq_conjTranspose, map_star, star_eq_conjTranspose]

theorem moved_trace (F : Op A) : trace (moveToBasis A F) = trace F := by
  let U := conjStarAlgAut ℂ (Op A) (star A.herm.eigenvectorUnitary)
  calc
    _ = trace (U F) := (orderModes A).symm.sum_comp (fun i => (U F) i i)
    _ = _ := by
      unfold U
      rw [conjStarAlgAut_star_apply, trace_mul_cycle]
      rw [show (A.herm.eigenvectorUnitary : Op A) * star (A.herm.eigenvectorUnitary : Op A)
        = 1 from Unitary.coe_mul_star_self _, one_mul]

def diagReal {I : Type} [DecidableEq I] (x : I → ℝ) : Matrix I I ℂ :=
  diagonal (fun i => (x i : ℂ))

theorem moved_free :
    moveToBasis A A.Q = (radius A : ℂ) • diagReal (mode A) := by
  let e := orderModes A
  change reindex e e (conjStarAlgAut ℂ (Op A) (star A.herm.eigenvectorUnitary) A.Q) = _
  rw [A.herm.conjStarAlgAut_star_eigenvectorUnitary, RCLike.ofReal_eq_complex_ofReal,
    reindex_apply, submatrix_diagonal _ _ e.symm.injective, diagReal, ← diagonal_smul]
  congr 1
  funext i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mode, Complex.ofReal_div]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (radius_ne A))).symm

end UnifiedTheory.Clay.YangMills.WilsonBox
end
