import PathFrameCurvature

/- A positive pointwise excess of scaled cost over Wilson action forces
exponential growth of that cost's Wilson moment. This is an obstruction to
a proposed majorant, not an obstruction to the actual mass gap. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalWilsonExponentialObstruction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalWilsonPlaquetteMoments ExternalTransportGaugeAlignment ExternalPathFrameCurvature

variable (G : Gauge) (n : Side)
local instance : IsFiniteMeasure (prior G n) := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts (prior G n) := ⟨fun {_} _ => measure_lt_top _ _⟩

def costMoment (C : Config G n → ℝ) (κ β : ℝ) : ℝ :=
  ∫ U, Real.exp ((β*κ)*C U) ∂law G n β

theorem partition_le_one (β : ℝ) (hβ : 0 ≤ β) : partition G n β ≤ 1 := by
  have hh := integral_mono (bare_integrable (G := G) (n := n) β) (integrable_const (1 : ℝ))
    (fun U => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (energy_nonneg U)))
  simpa only [partition, integral_const, probReal_univ, one_smul] using hh

theorem costMoment_formula (C : Config G n → ℝ) (hC : Continuous C) (κ β : ℝ) :
    costMoment G n C κ β=(partition G n β)⁻¹*
      ∫ U, Real.exp (β*(κ*C U-energy U)) ∂prior G n := by
  unfold costMoment
  have hi : Integrable (fun U => Real.exp ((β*κ)*C U)) (law G n β) :=
    YM.Wilson.continuous_integrable β (Real.continuous_exp.comp (hC.const_mul (β*κ)))
  rw [real_integral_formula G n β _ hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  unfold bare
  rw [← Real.exp_add]
  congr 1
  ring

theorem costMoment_integral_lower (C : Config G n → ℝ) (hC : Continuous C)
    (κ β : ℝ) (hβ : 0 ≤ β) :
    (∫ U, Real.exp (β*(κ*C U-energy U)) ∂prior G n) ≤ costMoment G n C κ β := by
  rw [costMoment_formula G n C hC κ β]
  have hz := (one_le_inv₀ (partition_pos (G := G) (n := n) β)).mpr (partition_le_one G n β hβ)
  have hi : 0 ≤ ∫ U, Real.exp (β*(κ*C U-energy U)) ∂prior G n := integral_nonneg (fun _ => (Real.exp_pos _).le)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hz hi

theorem costMoment_set_lower (C : Config G n → ℝ) (hC : Continuous C)
    (κ β δ : ℝ) (hβ : 0 ≤ β) (V : Set (Config G n)) (hV : MeasurableSet V)
    (hcost : ∀ U ∈ V, δ ≤ κ*C U-energy U) :
    (prior G n).real V*Real.exp (β*δ) ≤ costMoment G n C κ β := by
  have hi : Integrable (fun U => Real.exp (β*(κ*C U-energy U))) (prior G n) :=
    (Real.continuous_exp.comp (((hC.const_mul κ).sub energy_cont).const_mul β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun U => Real.exp (β*(κ*C U-energy U))) ((prior G n).restrict V) := hi.integrableOn
  have hh := integral_mono_ae (integrable_const (Real.exp (β*δ))) hv (by
    filter_upwards [ae_restrict_mem hV] with U hU
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcost U hU) hβ))
  change (∫ _ in V, Real.exp (β*δ) ∂prior G n) ≤ _ at hh
  rw [setIntegral_const, smul_eq_mul] at hh
  exact hh.trans ((setIntegral_le_integral hi (Eventually.of_forall (fun _ => (Real.exp_pos _).le))).trans
    (costMoment_integral_lower G n C hC κ β hβ))

/-- Full support of the actual product Haar prior turns one strict witness
into a positive-measure neighborhood and an exponential lower bound. -/
theorem positive_excess_growth (C : Config G n → ℝ) (hC : Continuous C)
    (κ : ℝ) (U₀ : Config G n) (hex : energy U₀ < κ*C U₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β →
      c*Real.exp (β*δ) ≤ costMoment G n C κ β := by
  let δ := (κ*C U₀-energy U₀)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let V := {U : Config G n | δ < κ*C U-energy U}
  have ho : IsOpen V := isOpen_lt continuous_const ((hC.const_mul κ).sub energy_cont)
  have hn : V.Nonempty := ⟨U₀,by change δ < κ*C U₀-energy U₀; dsimp [δ]; linarith⟩
  have hm := ho.measure_pos (prior G n) hn
  have hc : 0 < (prior G n).real V := ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  refine ⟨(prior G n).real V,hc,δ,hd,fun β hβ => ?_⟩
  exact costMoment_set_lower G n C hC κ β δ hβ V ho.measurableSet (fun U hU => hU.le)

theorem positive_excess_unbounded (C : Config G n → ℝ) (hC : Continuous C)
    (κ : ℝ) (U₀ : Config G n) (hex : energy U₀ < κ*C U₀) (R : ℝ) :
    ∃ β : ℝ, 0 < β ∧ R < costMoment G n C κ β := by
  obtain ⟨c,hc,δ,hd,hbound⟩ := positive_excess_growth G n C hC κ U₀ hex
  have ht : Tendsto (fun β : ℝ => c*Real.exp (β*δ)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hd)).const_mul_atTop hc
  obtain ⟨β,hβ,hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (eventually_gt_atTop R))).exists
  exact ⟨β,hβ,hR.trans_le (hbound β hβ.le)⟩

theorem uniform_costMoment_requires_domination (C : Config G n → ℝ) (hC : Continuous C)
    (κ R : ℝ) (hbound : ∀ β : ℝ, 0 ≤ β → costMoment G n C κ β ≤ R) :
    ∀ U : Config G n, κ*C U ≤ energy U := by
  intro U
  by_contra hn
  obtain ⟨β,hβ,hR⟩ := positive_excess_unbounded G n C hC κ U (lt_of_not_ge hn) R
  exact (not_lt_of_ge (hbound β hβ.le)) hR

variable {c f : Side} (S : StepData c f)

/-- Specialization to the explicit curvature cost used in the alignment. -/
theorem path_moment_excess_growth (A : Finset (Edge (Site c))) (b : Site f) (l : Lattice.Order)
    (U₀ : Config G f) (hex : energy U₀ < S.kernel.penalty*alignmentEnergy G S A l (pathFrame G b l) U₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β →
      c*Real.exp (β*δ) ≤ alignmentMoment G S (law G f β) A l β (pathFrame G b l) :=
  positive_excess_growth G f _ (alignmentEnergy_continuous G S A l _ (pathFrame_continuous G b l))
    S.kernel.penalty U₀ hex

end UnifiedTheory.Clay.YangMills.ExternalWilsonExponentialObstruction
