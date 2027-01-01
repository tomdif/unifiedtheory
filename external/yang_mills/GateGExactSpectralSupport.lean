import CompactShearCurvatureFrameBridgeAnd1052TheoremOctaGateSynthesis

/-! The exact support supplied by the Wave 18 gate, at a prescribed rate.
The underlying hierarchy, diagonal correlators and gate structure are the
ones in the imported project. -/
set_option autoImplicit false

namespace YangMillsMassGap.GateGExactSpectralSupport
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal
open UnifiedTheory.Clay.YangMills
open CoupledLateBlockInnovationGuardContractionAndGateB3DoubleStarRepair
open EightMaskRelativeEntropySecondDifferenceAnd762TheoremSynthesis (connectedOSDiagonal)
open CompactShearCurvatureFrameBridgeAnd1052TheoremOctaGateSynthesis

variable {W : ContinuumControl.Hierarchy} {plane : PeriodicLattice4.Plane}
  {hp : OSPositiveTimeKernel.Positive W plane}

/-- Each diagonal has its stated Laplace representation with the same lower support bound. -/
def RepresentedAbove (W : ContinuumControl.Hierarchy) (plane : PeriodicLattice4.Plane)
    (hp : OSPositiveTimeKernel.Positive W plane) (m : ℝ) : Prop :=
  ∃ σ : OSPositiveTimeKernel.Label → Measure ℝ,
    (∀ i, σ i (Set.Iio m) = 0) ∧ (∀ i, σ i (Set.Ici 0) < ⊤) ∧
    ∀ i (s : ℝ) (hs : 0 < s),
      connectedOSDiagonal (W := W) (plane := plane) (hp := hp) i ⟨s/2, by positivity⟩ =
        laplaceHeat (σ i) s

private def scalarPath (m : ℝ) (hm : 0 < m) : CompactDiagonalStressLateHeatSavingPathway where
  T_shear := 1
  q_shear := Real.exp (-m)
  m2_edge := m
  m_phys := m
  hT_pos := one_pos
  hq_pos := Real.exp_pos _
  hq_lt1 := (Real.exp_lt_one_iff).mpr (neg_lt_zero.mpr hm)
  s_seq := fun k => (k : ℝ)
  K_curr := fun _ => 1
  K_next := fun _ => Real.exp (-m)
  hs_top := tendsto_natCast_atTop_atTop
  hK_curr_pos := fun _ => one_pos
  hK_next_pos := fun _ => Real.exp_pos _
  hLateSaving := fun _ => by simp
  hSpinTwoEdgeLimit := by simp
  hWardSpinTwoSandwich := ⟨by linarith, le_rfl⟩

theorem gateG_at_rate_iff (m : ℝ) :
    (∃ G : GateGTripleStarCompactStressShearAndCurvatureFrameCriterion W plane hp,
       gateGTripleStarExtractedGap G.pathway = m) ↔
    0 < m ∧ RepresentedAbove W plane hp m := by
  constructor
  · rintro ⟨G, rfl⟩
    refine ⟨?_, G.σ_cont, G.hσ_gap, G.hσ_fin, G.hσ_repr⟩
    obtain ⟨h₁, h₂, h₃⟩ := gateGTripleStar_pathway_bounds
    rcases G.pathway with p | p | p
    · exact (h₁ p).2.2.2.2
    · exact (h₂ p).2.2.2
    · exact (h₃ p).2.2.2
  · rintro ⟨hm, σ, hs, hf, hr⟩
    exact ⟨{ pathway := Sum.inl (scalarPath m hm)
             σ_cont := σ
             hσ_gap := hs
             hσ_fin := hf
             hσ_repr := hr }, rfl⟩

/-- A single positive transfer multiplier bounds the alternating-frequency
weight by the one-step decrement of the squared prepared norm. -/
theorem alternating_weight_le_loss {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1-r)/(1+r) ≤ 1-r^2 := by
  apply (div_le_iff₀ (by linarith : 0 < 1+r)).mpr
  nlinarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr'))
    (show 0 ≤ 2+r by linarith)]

/-- The measured losses may occur at uneven preparation times in the window. -/
theorem summed_fisher_saving {J G : ℕ → ℝ} (h : ∀ i, J i ≤ G i - G (i+1))
    (k n : ℕ) (η : ℝ) (hwindow : η*G (k+n) ≤ ∑ j ∈ Finset.range n, J (k+j)) :
    (1+η)*G (k+n) ≤ G k := by
  have hsum : ∑ j ∈ Finset.range n, J (k+j) ≤ G k - G (k+n) := by
    clear hwindow
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_succ]
      linarith only [ih, h (k+n)]
  linarith only [hsum, hwindow]

end
end YangMillsMassGap.GateGExactSpectralSupport
