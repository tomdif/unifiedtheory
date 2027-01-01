import AuditRepairedWindowFisherRowRemovedGateCAnd1102TheoremRoute100Synthesis

/-! A rate-by-rate audit of the Route 100 Gate G. The forward implication
uses the imported Tauberian theorem. For the converse we integrate over
the spectral support to supply the precise Ward decay field. -/
set_option autoImplicit false

namespace YangMillsMassGap.GateGQuadStarAtPrescribedRate
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open UnifiedTheory.Clay.YangMills
open CoupledLateBlockInnovationGuardContractionAndGateB3DoubleStarRepair (laplaceHeat)
open AuditRepairedWindowFisherRowRemovedGateCAnd1102TheoremRoute100Synthesis

variable {W : ContinuumControl.Hierarchy} {plane : PeriodicLattice4.Plane}
  {hp : OSPositiveTimeKernel.Positive W plane}

private theorem heat_bound_of_support (σ : Measure ℝ) {m s : ℝ} (hs : 0 ≤ s)
    (hsupp : σ (Iio m) = 0) (hfin : σ (Ici 0) < ⊤) :
    laplaceHeat σ s ≤ (σ (Ici 0)).toReal * Real.exp (-m*s) := by
  haveI : IsFiniteMeasure (σ.restrict (Ici 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hAE : ∀ᵐ E : ℝ ∂σ, m ≤ E := by
    apply ae_iff.mpr
    simpa only [not_le, Iio] using hsupp
  have hbound : ∀ᵐ E : ℝ ∂σ.restrict (Ici 0),
      Real.exp (-s*E) ≤ Real.exp (-m*s) := by
    filter_upwards [ae_restrict_of_ae hAE] with E hE
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hE)])
  have hint : IntegrableOn (fun E : ℝ => Real.exp (-s*E)) (Ici 0) σ := by
    refine Integrable.mono' (integrable_const (Real.exp (-m*s)))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbound
  calc
    laplaceHeat σ s ≤ ∫ _E in Ici (0 : ℝ), Real.exp (-m*s) ∂σ :=
      integral_mono_ae hint (integrable_const _) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]

abbrev Pathway :=
  TauberianCompactStressLateSavingPathway ⊕ WindowSummedFisherShearPathway ⊕
    TauberianQuaternionOrbitPhasePathway

/-- Fixing the full pathway data still leaves precisely the simultaneous
diagonal spectral-support condition at its extracted rate. -/
theorem fixed_pathway_iff (P : Pathway) :
    (∃ G : GateGQuadStarWindowFisherAndTauberianShearCriterion W plane hp, G.pathway = P) ↔
    0 < gateGQuadStarExtractedGap P ∧
      RepresentedAboveThreshold W plane hp (gateGQuadStarExtractedGap P) := by
  constructor
  · rintro ⟨G, rfl⟩
    have h := audit_repaired_gates_gap_pos_and_tauberian_support.1 G
    exact ⟨h.1, G.σ_cont, h.2.2, G.hσ_fin, G.hσ_repr⟩
  · rintro ⟨hm, σ, hsup, hfin, hrepr⟩
    refine ⟨{ pathway := P
              σ_cont := σ
              hσ_nonneg := fun i => measure_mono_null (Iio_subset_Iio hm.le) (hsup i)
              hσ_fin := hfin
              hσ_repr := hrepr
              C_ward := fun i => (σ i (Ici 0)).toReal
              hC_ward_nn := fun _ => ENNReal.toReal_nonneg
              hWardDiagDecay := ?_ }, rfl⟩
    intro i s hs
    rw [hrepr i s (by linarith)]
    exact heat_bound_of_support _ (by linarith) (hsup i) (hfin i)

private def scalarPath (m : ℝ) (hm : 0 < m) : TauberianCompactStressLateSavingPathway := by
  let q := Real.exp (-(3500*m))
  have hq : 0 < q := Real.exp_pos _
  have ratio (k : ℕ) : q^(k+1)/q^k = q := by
    rw [pow_succ]
    field_simp
  exact
    { T_shear := 1
      q_shear := q
      m2_edge := 3500*m
      hT_pos := one_pos
      hq_pos := hq
      hq_lt1 := Real.exp_lt_one_iff.mpr (by linarith)
      s_seq := fun k => (k : ℝ)
      K_curr := fun k => q^k
      K_next := fun k => q^(k+1)
      hs_top := tendsto_natCast_atTop_atTop
      hK_curr_pos := fun k => pow_pos hq k
      hK_next_pos := fun k => pow_pos hq (k+1)
      hLateSaving := fun k => (ratio k).le
      hSpinTwoEdgeLimit := by simp only [ratio, q, Real.log_exp, neg_neg, div_one]; exact tendsto_const_nhds }

theorem gateGQuadStar_at_rate_iff (m : ℝ) :
    (∃ G : GateGQuadStarWindowFisherAndTauberianShearCriterion W plane hp,
      gateGQuadStarExtractedGap G.pathway = m) ↔
    0 < m ∧ RepresentedAboveThreshold W plane hp m := by
  constructor
  · rintro ⟨G, rfl⟩
    exact (fixed_pathway_iff G.pathway).mp ⟨G, rfl⟩
  · rintro ⟨hm, hσ⟩
    let P : Pathway := Sum.inl (scalarPath m hm)
    have hrate : gateGQuadStarExtractedGap P = m := by
      change (3500*m)/3500 = m
      ring
    obtain ⟨G, hG⟩ := (fixed_pathway_iff (hp := hp) P).mpr (by simpa only [hrate] using And.intro hm hσ)
    exact ⟨G, hG ▸ hrate⟩

end
end YangMillsMassGap.GateGQuadStarAtPrescribedRate
