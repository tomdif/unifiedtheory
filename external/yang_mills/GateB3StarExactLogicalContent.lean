import EightMaskRelativeEntropySecondDifferenceAnd762TheoremSynthesis

/-!
The exact logical content of the B3* structure in the 762-theorem synthesis.
This file proves a reverse construction from eventual canonical-source decay.
It does not establish that decay, identify a Wilson conditional variance, or
modify the research ledger.  In the reverse construction even the auxiliary
mesh can be chosen to tend to zero; the source means are the actual connected
OS diagonals.  The innovation field is only the numerical field declared by
the imported structure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace YangMillsMassGap.GateB3StarExactLogicalContent

noncomputable section

open Filter Topology
open UnifiedTheory.Clay.YangMills
open YangMillsMassGap.EightMaskRelativeEntropySecondDifferenceAnd762TheoremSynthesis

variable {W : ContinuumControl.Hierarchy} {plane : PeriodicLattice4.Plane}
  {hp : OSPositiveTimeKernel.Positive W plane}

/-- Eventual source decay itself supplies every field of the imported B3* gate. -/
def gateOfEventualDiagonalDecay (m : ℝ) (hm : 0 < m)
    (hdecay : OSPhysicalDecay.EventualDiagonalDecay
      (W := W) (plane := plane) (hp := hp) m) :
    AuditCleanGateB3StarScaleMatchedBlockSparseDecay W plane hp where
  A := 1
  r := 0
  γ_0 := m
  hA := le_rfl
  hr_nn := le_rfl
  hr_lt1 := by norm_num
  hγ_0 := hm
  a_seq := fun j => 1 / ((j : ℝ) + 1)
  R_seq := fun _ => 1
  ε_B_seq := fun _ => 0
  I_avg_seq := fun j => m * ((1 / ((j : ℝ) + 1)) * (1 : ℝ))
  hReg := by intro j; exact ⟨by positivity, le_rfl, le_rfl⟩
  hBlockInnovation := by intro j; simp
  hBadTubeSublinear := by simp
  fiber_B3 := fun _ _ _ => 0
  means_B3 := fun i t _ => connectedOSDiagonal (W := W) (plane := plane) (hp := hp) i t
  fiberLimit := by intro i t; exact tendsto_const_nhds
  gramLimit := by intro i t; simp
  meanBlockDecay := by
    intro i
    obtain ⟨C, hC, hbound⟩ := hdecay i
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with t ht
    exact Filter.Eventually.of_forall fun j => by
      simpa [connectedOSDiagonal] using ht

theorem gateOfEventualDiagonalDecay_rate (m : ℝ) (hm : 0 < m)
    (hdecay : OSPhysicalDecay.EventualDiagonalDecay
      (W := W) (plane := plane) (hp := hp) m) :
    let G := gateOfEventualDiagonalDecay m hm hdecay
    (1 - G.r) * G.γ_0 / (G.A : ℝ) = m := by
  simp [gateOfEventualDiagonalDecay]

/-- At each prescribed rate, B3* is equivalent to eventual diagonal decay.
The forward direction is the imported theorem; the reverse is explicit. -/
theorem gateB3Star_at_rate_iff (m : ℝ) :
    (∃ G : AuditCleanGateB3StarScaleMatchedBlockSparseDecay W plane hp,
      (1 - G.r) * G.γ_0 / (G.A : ℝ) = m) ↔
    0 < m ∧ OSPhysicalDecay.EventualDiagonalDecay
      (W := W) (plane := plane) (hp := hp) m := by
  constructor
  · rintro ⟨G, hrate⟩
    simpa [hrate] using G.eventualDiagonalDecay
  · rintro ⟨hm, hdecay⟩
    exact ⟨gateOfEventualDiagonalDecay m hm hdecay,
      gateOfEventualDiagonalDecay_rate m hm hdecay⟩

theorem gateB3Star_nonempty_iff :
    Nonempty (AuditCleanGateB3StarScaleMatchedBlockSparseDecay W plane hp) ↔
    ∃ m : ℝ, 0 < m ∧ OSPhysicalDecay.EventualDiagonalDecay
      (W := W) (plane := plane) (hp := hp) m := by
  constructor
  · rintro ⟨G⟩
    exact ⟨(1 - G.r) * G.γ_0 / (G.A : ℝ), G.eventualDiagonalDecay⟩
  · rintro ⟨m, hm, hdecay⟩
    exact ⟨gateOfEventualDiagonalDecay m hm hdecay⟩

#print axioms gateOfEventualDiagonalDecay_rate
#print axioms gateB3Star_at_rate_iff
#print axioms gateB3Star_nonempty_iff

end
end YangMillsMassGap.GateB3StarExactLogicalContent
