import ConnectorLoopGeometry

/- The actual predictor's minimum is controlled by the normalized pair
dispersion of its connector samples. Fallback can occur only when that
dispersion exceeds the fixed predictor cutoff. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPredictorDispersion
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalFrameAlignment ExternalPredictorAlignment ExternalLocalKernelNoise

variable (G : Gauge) (P : Patch)

def dispersion (Y : P.Connector G) : ℝ := ∑ y, P.weight y*P.bondCost Y (Y y)

theorem bondCost_nonneg (Y : P.Connector G) (u : G.El) : 0 ≤ P.bondCost Y u :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (P.weight_nonneg x) (price_range G (Y x*u⁻¹)).1)

theorem bondCost_le_two (Y : P.Connector G) (u : G.El) : P.bondCost Y u ≤ 2 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (price_range G (Y x*u⁻¹)).2 (P.weight_nonneg x))
  rwa [← Finset.sum_mul,P.weight_sum,one_mul] at hh

theorem dispersion_nonneg (Y : P.Connector G) : 0 ≤ dispersion G P Y :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (P.weight_nonneg y) (bondCost_nonneg G P Y (Y y)))

theorem dispersion_le_two (Y : P.Connector G) : dispersion G P Y ≤ 2 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (bondCost_le_two G P Y (Y y)) (P.weight_nonneg y))
  rwa [← Finset.sum_mul,P.weight_sum,one_mul] at hh

theorem dispersion_continuous : Continuous (dispersion G P) := by
  unfold dispersion
  apply continuous_finsetSum
  intro y _
  exact (P.bondCost_cont.comp (continuous_id.prodMk (continuous_apply y))).const_mul _

theorem bestCost_le_dispersion (Y : P.Connector G) : P.bondCost Y (P.best Y) ≤ dispersion G P Y := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left ((P.bond_min Y).choose_spec (Y y)) (P.weight_nonneg y))
  rwa [← Finset.sum_mul,P.weight_sum,one_mul] at hh

theorem good_predictor_mismatch (C : KernelChoices) (Y : P.Connector G)
    (hb : P.usesBest C Y) (r : P.Points) :
    (∑ y, P.weight y*distance G (P.predict C Y r) (Y y)^2) ≤ 2*dispersion G P Y := by
  simp only [Patch.predict,if_pos hb]
  simp_rw [distance_symm G (P.best Y)]
  rw [squared_bond_energy]
  exact mul_le_mul_of_nonneg_left (bestCost_le_dispersion G P Y) (by norm_num)

theorem fallback_dispersion (C : KernelChoices) (Y : P.Connector G)
    (hb : ¬ P.usesBest C Y) : C.predictor_cut ≤ dispersion G P Y :=
  (le_of_not_gt hb).trans (bestCost_le_dispersion G P Y)

end UnifiedTheory.Clay.YangMills.ExternalPredictorDispersion
