import AxisLinePatch
import Mathlib.Analysis.Real.Pi.Bounds

/- Even the maximum-based capped moment has no weak-coupling bound uniform
over general permitted growing steps at fixed positive penalty. This does
not obstruct the actual kernel, a specified Calendar diagonal, or mass gap. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalMaxMomentObstruction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalSU2ConstantField ExternalSU2MajorantObstruction ExternalSU2RouteCostGrowth
open ExternalAxisLinePatch ExternalMaxCappedAlignment ExternalWilsonExponentialObstruction

theorem small_action_arithmetic (r n : ℕ) (hr : 0 < r) (hn : n ≤ 200*r)
    (κ : ℝ) (hk : 750000 < κ*(r : ℝ)) :
    48*(n : ℝ)*(Real.pi/(r : ℝ))^2 < κ := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : (n : ℝ) ≤ 200*(r : ℝ) := by exact_mod_cast hn
  have hpi : Real.pi^2 < 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have h1 := mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ 48*Real.pi^2)
  have h2 := mul_lt_mul_of_pos_right hpi (by positivity : (0 : ℝ) < 9600*(r : ℝ))
  have h3 := mul_lt_mul_of_pos_right hk hR
  rw [div_pow,← mul_div_assoc]
  apply (div_lt_iff₀ (sq_pos_of_pos hR)).mpr
  nlinarith

theorem witness_excess (C : KernelChoices) (j : ℕ)
    (hk : 750000 < C.penalty*((familyPatch j).radius : ℝ))
    (A : Finset (Edge (Site (familyCoarse j)))) (hA : (0,0) ∈ A)
    (a : Config SU2 (familyFine j) → (Site (familyFine j) → SU2.El)) :
    energy (witness (familyStep C j)) < C.penalty*
      maxCappedAlignmentEnergy SU2 (familyStep C j) A 1 a (witness (familyStep C j)) := by
  haveI : Fact (1 < (familyFine j).val) := ⟨by rw [family_fine]; omega⟩
  have h10 : (1 : Per (familyFine j)) ≠ 0 := one_ne_zero
  have he := (witness_energy (familyStep C j)).trans_lt
    (small_action_arithmetic (familyPatch j).radius (familyFine j).val
      (radius_pos (familyPatch j)) (family_fine_le j) C.penalty hk)
  have hc := witness_cost (familyStep C j) h10 A hA a
  have hm := mul_le_mul_of_nonneg_left hc C.penalty_pos.le
  have hp := C.penalty_pos
  nlinarith

theorem fixed_kernel_growth (C : KernelChoices) :
    ∃ j : ℕ, 100*((familyPatch j).radius+1) ≤ (familyFine j).val ∧
      ∀ A : Finset (Edge (Site (familyCoarse j))), (0,0) ∈ A →
      ∀ a : Config SU2 (familyFine j) → (Site (familyFine j) → SU2.El), Continuous a →
      ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β →
        c*Real.exp (β*δ) ≤ maxCappedAlignmentMoment SU2 (familyStep C j)
          (law SU2 (familyFine j) β) A 1 β a := by
  obtain ⟨j,hj⟩ := exists_large_patch C.penalty C.penalty_pos
  refine ⟨j,family_fits_patch j,?_⟩
  intro A hA a ha
  exact positive_excess_growth SU2 (familyFine j) _
    (maxCappedAlignmentEnergy_continuous SU2 (familyStep C j) A 1 a ha)
    C.penalty (witness (familyStep C j)) (witness_excess C j hj A hA a)

theorem fixed_kernel_obstruction (C : KernelChoices) :
    ∃ j : ℕ, 100*((familyPatch j).radius+1) ≤ (familyFine j).val ∧
      ∀ A : Finset (Edge (Site (familyCoarse j))), (0,0) ∈ A →
      ∀ a : Config SU2 (familyFine j) → (Site (familyFine j) → SU2.El), Continuous a →
      ∀ B : ℝ, ∃ β : ℝ, 0 < β ∧ B < maxCappedAlignmentMoment SU2 (familyStep C j)
          (law SU2 (familyFine j) β) A 1 β a := by
  obtain ⟨j,hj⟩ := exists_large_patch C.penalty C.penalty_pos
  refine ⟨j,family_fits_patch j,?_⟩
  intro A hA a ha B
  exact positive_excess_unbounded SU2 (familyFine j) _
    (maxCappedAlignmentEnergy_continuous SU2 (familyStep C j) A 1 a ha)
    C.penalty (witness (familyStep C j)) (witness_excess C j hj A hA a) B

theorem viable_max_obstruction (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : KernelChoices, C.penalty=κ ∧ (∀ P : Patch, P.Branches C SU2) ∧
      ∃ j : ℕ, 100*((familyPatch j).radius+1) ≤ (familyFine j).val ∧
        ∀ A : Finset (Edge (Site (familyCoarse j))), (0,0) ∈ A →
        ∀ a : Config SU2 (familyFine j) → (Site (familyFine j) → SU2.El), Continuous a →
        ∀ B : ℝ, ∃ β : ℝ, 0 < β ∧ B < maxCappedAlignmentMoment SU2 (familyStep C j)
          (law SU2 (familyFine j) β) A 1 β a := by
  obtain ⟨C,hC,hbranches⟩ := YM.Axial.viable SU2 κ hκ
  exact ⟨C,hC,hbranches,fixed_kernel_obstruction C⟩

end UnifiedTheory.Clay.YangMills.ExternalMaxMomentObstruction
