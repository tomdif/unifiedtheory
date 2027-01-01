import SU2RouteCostGrowth

/- The current unnormalized Gamma majorant cannot have a weak-coupling
bound uniform over all permitted steps with a fixed positive penalty.
The family respects 100*(patch.radius+1)<=fine period and the viable-kernel
branch contract. It is not asserted to realize an entire fixed Calendar. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSU2MajorantObstruction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalSU2ConstantField ExternalSU2RouteCostGrowth
open ExternalTransportGaugeAlignment ExternalPathFrameCurvature ExternalWilsonExponentialObstruction

theorem cost_exceeds_action (r n : ℕ) (hr : 0 < r) (hn : n ≤ 200*r)
    (κ : ℝ) (hκ : 0 < κ) (hk : 750000 < κ*(r : ℝ)) :
    12*(n : ℝ)^4 < κ*(51200*((r/2+1 : ℕ) : ℝ)*((r+1 : ℕ) : ℝ)^4) := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hn4 : (n : ℝ)^4 ≤ (200*(r : ℝ))^4 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hn
  have hhalf : (r : ℝ)/2 ≤ ((r/2+1 : ℕ) : ℝ) := by
    have hh : r ≤ 2*(r/2+1) := by omega
    have hh' : (r : ℝ) ≤ 2*((r/2+1 : ℕ) : ℝ) := by exact_mod_cast hh
    linarith
  have hpow : (r : ℝ)^4 ≤ ((r+1 : ℕ) : ℝ)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_add_right r 1
  have hlarge : 12*(200*(r : ℝ))^4 < κ*(25600*(r : ℝ)^5) := by
    have hh := mul_lt_mul_of_pos_right hk (mul_pos (by norm_num : (0 : ℝ) < 25600) (pow_pos hR 4))
    nlinarith
  have hmajor : 25600*(r : ℝ)^5 ≤ 51200*((r/2+1 : ℕ) : ℝ)*((r+1 : ℕ) : ℝ)^4 := by
    calc
      _ = 51200*((r : ℝ)/2)*(r : ℝ)^4 := by ring
      _ ≤ 51200*((r/2+1 : ℕ) : ℝ)*(r : ℝ)^4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (by norm_num)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  exact (mul_le_mul_of_nonneg_left hn4 (by norm_num : (0 : ℝ) ≤ 12)).trans_lt
    (hlarge.trans_le (mul_le_mul_of_nonneg_left hmajor hκ.le))

def familyPatch (j : ℕ) : Patch where
  L := 3
  J := j+4
  order_cut := by omega
  coarse := by decide
  odd_side := by decide

def familyCoarse (j : ℕ) : Side := ⟨100*(j+8),by omega⟩
def familyFine (j : ℕ) : Side := familyCoarse j*3

def familyStep (C : KernelChoices) (j : ℕ) : StepData (familyCoarse j) (familyFine j) where
  patch := familyPatch j
  kernel := C
  sizes := rfl

theorem family_radius (j : ℕ) : (familyPatch j).radius=3*(j+7) := by
  change (j+4+3)*3=3*(j+7)
  ring

theorem family_fine (j : ℕ) : (familyFine j).val=300*(j+8) := by
  change (100*(j+8))*3=300*(j+8)
  ring

theorem family_fits_patch (j : ℕ) : 100*((familyPatch j).radius+1) ≤ (familyFine j).val := by
  rw [family_radius,family_fine]
  omega

theorem family_period_four (j : ℕ) : 4 ∣ (familyCoarse j).val ∧ 4 ∣ (familyFine j).val := by
  rw [family_fine]
  change 4 ∣ 100*(j+8) ∧ 4 ∣ 300*(j+8)
  omega

theorem family_fine_le (j : ℕ) : (familyFine j).val ≤ 200*(familyPatch j).radius := by
  rw [family_radius,family_fine]
  omega

theorem exists_large_patch (κ : ℝ) (hκ : 0 < κ) :
    ∃ j : ℕ, 750000 < κ*((familyPatch j).radius : ℝ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (750000/κ)
  have hh : 750000 < κ*(j : ℝ) := by
    have hx := (div_lt_iff₀ hκ).mp hj
    nlinarith
  have hr : (j : ℝ) ≤ ((familyPatch j).radius : ℝ) := by
    rw [family_radius]
    push_cast
    linarith
  exact ⟨j,hh.trans_le (mul_le_mul_of_nonneg_left hr hκ.le)⟩

/-- For each fixed kernel, one member of this large-period family has an
unbounded Wilson exponential moment on every nonempty selected support. -/
theorem fixed_kernel_path_obstruction (C : KernelChoices) :
    ∃ j : ℕ, 100*((familyPatch j).radius+1) ≤ (familyFine j).val ∧
      ∀ A : Finset (Edge (Site (familyCoarse j))), A.Nonempty →
      ∀ b : Site (familyFine j), ∀ R : ℝ, ∃ β : ℝ, 0 < β ∧
        R < alignmentMoment SU2 (familyStep C j) (law SU2 (familyFine j) β) A 1 β (pathFrame SU2 b 1) := by
  obtain ⟨j,hj⟩ := exists_large_patch C.penalty C.penalty_pos
  refine ⟨j,family_fits_patch j,?_⟩
  intro A hA b R
  obtain ⟨e,he⟩ := hA
  have hs := cost_exceeds_action (familyPatch j).radius (familyFine j).val
    (radius_pos (familyPatch j)) (family_fine_le j) C.penalty C.penalty_pos hj
  have hx := majorant_excess (familyStep C j) A e he (pathFrame SU2 b 1) hs
  exact positive_excess_unbounded SU2 (familyFine j) _
    (alignmentEnergy_continuous SU2 (familyStep C j) A 1 _ (pathFrame_continuous SU2 b 1))
    C.penalty (field (familyFine j)) hx R

/-- The obstruction persists for the actual viable branch choices at every
prescribed fixed positive penalty. It concerns Gamma, not the channel. -/
theorem viable_path_obstruction (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : KernelChoices, C.penalty=κ ∧ (∀ P : Patch, P.Branches C SU2) ∧
      ∃ j : ℕ, 100*((familyPatch j).radius+1) ≤ (familyFine j).val ∧
        ∀ A : Finset (Edge (Site (familyCoarse j))), A.Nonempty →
        ∀ b : Site (familyFine j), ∀ R : ℝ, ∃ β : ℝ, 0 < β ∧
          R < alignmentMoment SU2 (familyStep C j) (law SU2 (familyFine j) β) A 1 β (pathFrame SU2 b 1) := by
  obtain ⟨C,hC,hbranches⟩ := YM.Axial.viable SU2 κ hκ
  exact ⟨C,hC,hbranches,fixed_kernel_path_obstruction C⟩

end UnifiedTheory.Clay.YangMills.ExternalSU2MajorantObstruction
