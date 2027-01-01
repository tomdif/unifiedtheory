import Mathlib

/-! The onsite square, its two twisted-dimer minima, and the phase readout
in the pinned two-layer Wilson strip. -/

namespace UnifiedTheory.Clay.YangMills.WilsonTwistedStripCell

open scoped Quaternion RealInnerProductSpace

def twist (q : ℍ) : ℍ := ⟨q.re, q.imI, -q.imJ, -q.imK⟩

def axis : ℍ := ⟨0,1,0,0⟩

theorem twist_is_conjugation (q : ℍ) :
    axis * q * (-axis) = twist q := by
  ext <;> simp [axis, twist, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The defect made by the two opposed exterior staples is an exact square. -/
theorem column_square (u v : ℍ) (hu : Quaternion.normSq u = 1)
    (hv : Quaternion.normSq v = 1) :
    3 - 2 * (u.re + ⟪u,v⟫ - v.re) = Quaternion.normSq (u-v-1) := by
  simp only [Quaternion.normSq_def'] at hu hv ⊢
  simp [Quaternion.inner_def, Quaternion.re_mul]
  linarith only [hu, hv]

noncomputable def defect (u v u' v' : ℍ) : ℝ :=
  Quaternion.normSq (u-v-1) + Quaternion.normSq (u'-v'-1)
    + Quaternion.normSq (u-u') + Quaternion.normSq (v-twist v')

/-- The four unit spins in an isolated zero-defect cell occupy one common well. -/
theorem zero_cell (u v u' v' : ℍ) (hu : Quaternion.normSq u = 1)
    (hv : Quaternion.normSq v = 1) (h : defect u v u' v' = 0) :
    u = u' ∧ v = v' ∧ u.re = 1/2 ∧ v.re = -1/2 ∧ u.imI = v.imI ∧
      v.imI^2 = 3/4 ∧ v.imJ = 0 ∧ v.imK = 0 := by
  have h₁ := Quaternion.normSq_nonneg (a := u-v-1)
  have h₂ := Quaternion.normSq_nonneg (a := u'-v'-1)
  have h₃ := Quaternion.normSq_nonneg (a := u-u')
  have h₄ := Quaternion.normSq_nonneg (a := v-twist v')
  unfold defect at h
  have hcol : u-v-1 = 0 := Quaternion.normSq_eq_zero.mp (by linarith)
  have hcol' : u'-v'-1 = 0 := Quaternion.normSq_eq_zero.mp (by linarith)
  have heq : u=u' := sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp (by linarith : Quaternion.normSq (u-u')=0))
  have htw : v=twist v' := sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp (by linarith : Quaternion.normSq (v-twist v')=0))
  have hvv : v=v' := by
    rw [← heq] at hcol'
    exact sub_right_inj.mp ((sub_eq_zero.mp hcol).trans (sub_eq_zero.mp hcol').symm)
  have hJ := congrArg QuaternionAlgebra.imJ htw
  have hK := congrArg QuaternionAlgebra.imK htw
  rw [← hvv] at hJ hK
  change v.imJ = -v.imJ at hJ
  change v.imK = -v.imK at hK
  have hj : v.imJ=0 := by linarith
  have hk : v.imK=0 := by linarith
  have huv : u = v+1 := by rw [← sub_eq_zero] ; abel_nf at hcol ⊢ ; exact hcol
  rw [huv, Quaternion.normSq_def'] at hu
  rw [Quaternion.normSq_def'] at hv
  simp [hj,hk] at hu hv
  have hre : v.re = -1/2 := by linarith only [hu,hv]
  refine ⟨heq, hvv, ?_, hre, ?_, ?_, hj, hk⟩
  · rw [huv]
    norm_num [hre]
  · simp [huv]
  · rw [hre] at hv
    linarith only [hv]

/-- Difference of the two adjoint traces for reference staples
with coordinates (1,+1)/sqrt(2) and (1,-1)/sqrt(2). -/
theorem adjoint_readout (x y : ℝ) :
    ((4*((x+y)/Real.sqrt 2)^2-1) - (4*((x-y)/Real.sqrt 2)^2-1))/8 = x*y := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [div_pow, hs]
  ring

end UnifiedTheory.Clay.YangMills.WilsonTwistedStripCell
