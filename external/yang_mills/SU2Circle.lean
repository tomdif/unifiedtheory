import SU2MajorantObstruction
import MaxCappedAlignment

/- Exact small SU(2) rotations with a prescribed central power. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSU2Circle
open YM YM.Lattice YM.Wilson YM.RG
open ExternalSU2ConstantField

def rotationMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨Real.cos t,Real.sin t⟩,0;0,⟨Real.cos t,-Real.sin t⟩]

theorem rotationMatrix_unitary (t : ℝ) : rotationMatrix t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rotationMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

def rotation (t : ℝ) : SU2.El := ⟨⟨rotationMatrix t,rotationMatrix_unitary t⟩,by
  change (rotationMatrix t).det=1
  apply Complex.ext <;>
    simp [rotationMatrix,Matrix.det_fin_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]⟩

theorem rotation_zero : rotation 0=1 := by
  apply SU2.mat_injective
  change rotationMatrix 0=(1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix,Complex.ext_iff]

theorem rotation_add (s t : ℝ) : rotation (s+t)=rotation s*rotation t := by
  apply SU2.mat_injective
  change rotationMatrix (s+t)=rotationMatrix s*rotationMatrix t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.ext_iff,
      Real.sin_add,Real.cos_add]
  all_goals ring

theorem rotation_pow (t : ℝ) (m : ℕ) : rotation t^m=rotation ((m : ℝ)*t) := by
  induction m with
  | zero => simpa using rotation_zero.symm
  | succ m ih => rw [pow_succ,ih,← rotation_add]; congr 1; push_cast; ring

theorem rotation_pi : rotation Real.pi=z := by
  apply SU2.mat_injective
  rw [mat_z]
  change rotationMatrix Real.pi=-(1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix,Complex.ext_iff]

theorem rotation_root (m : ℕ) (hm : 0 < m) : rotation (Real.pi/(m : ℝ))^m=z := by
  rw [rotation_pow,show (m : ℝ)*(Real.pi/(m : ℝ))=Real.pi by
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    field_simp]
  exact rotation_pi

theorem rotation_price (t : ℝ) : SU2.price (rotation t)=1-Real.cos t := by
  change 1-(rotationMatrix t).trace.re/(2 : ℝ)=1-Real.cos t
  simp [rotationMatrix,Matrix.trace,Matrix.diag,Fin.sum_univ_two]

theorem rotation_chord_bound (t : ℝ) : SU2.chord (rotation t)^2 ≤ t^2 := by
  rw [SU2.chord_price,rotation_price]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]

end UnifiedTheory.Clay.YangMills.ExternalSU2Circle
