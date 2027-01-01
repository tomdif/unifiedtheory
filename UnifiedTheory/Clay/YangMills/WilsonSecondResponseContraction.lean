/- A proved second contraction of the actual nonlinear plaquette response.
After an independent first elimination the response uses at most eighteen
retained links. Integrating this whole support contracts its variance under
the genuine evolved law. No independence of the second block is required.
The explicit second rate is exponential in beta, not a repeated polynomial
rate. No arbitrary-depth spatial decay or physical heat gap is asserted. -/
import UnifiedTheory.Clay.YangMills.WilsonRetainedBlockContraction
import UnifiedTheory.Clay.YangMills.WilsonPlaquetteResponseSupport
import UnifiedTheory.Clay.YangMills.WilsonBlockNoiseKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSecondResponseContraction
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonBlockMarginal
open WilsonSingleLinkStaples GibbsMarginalTower WilsonRetainedBlockContraction
open WilsonPlaquetteResponseSupport (outsideSupport)

variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _
local instance : DecidableEq (WilsonIndependentBlocks.Link n) := Classical.decEq _

/-- The actual first response of the plaquette defect. -/
def first (β : ℝ) (S : Finset (Edge (Vertex n))) (p : PlaquetteIndex n) :
    Outside (G := Q) S → ℝ :=
  WilsonCrossCovariance.retainedSource n Q character β 2 S (WilsonBlockNoiseKernel.basis n p)

/-- Integrate exactly the proved support of the first response. -/
def second (β : ℝ) (S : Finset (Edge (Vertex n))) (p : PlaquetteIndex n) :
    Outside (G := Q) (outsideSupport n S p) → ℝ :=
  response (insideMeasure (outsideSupport n S p) (compactHaar Q))
    (blockAction n Q character β 2 S (outsideSupport n S p))
    (fun z => first n β S p (assemble (outsideSupport n S p) z))

def secondLaw (β : ℝ) (S : Finset (Edge (Vertex n))) (p : PlaquetteIndex n) :=
  marginal (outsideMeasure (outsideSupport n S p) (compactHaar Q))
    (insideMeasure (outsideSupport n S p) (compactHaar Q))
    (blockAction n Q character β 2 S (outsideSupport n S p))

theorem first_continuous (β : ℝ) (S : Finset (Edge (Vertex n))) (p : PlaquetteIndex n) :
    Continuous (first n β S p) :=
  WilsonCrossCovariance.retainedSource_continuous n Q character character_continuous β 2 S _

theorem first_supported (β : ℝ) (S : Finset (Edge (Vertex n)))
    (hS : WilsonIndependentBlocks.Independent n (S.image (WilsonIndependentBlocks.edgeCoord n)))
    (p : PlaquetteIndex n) :
    DependsOn (first n β S p) (outsideSupport n S p : Set _) := by
  have he : WilsonSeparatedSources.splitSource n Q character 2 S
      (WilsonBlockNoiseKernel.basis n p) =
      (fun z => WilsonIndependentBlocks.plaquetteTerm n Q character 2 (assemble S z) p) :=
    funext (fun z => WilsonBlockNoiseKernel.source_basis n p (assemble S z))
  unfold first WilsonCrossCovariance.retainedSource
  rw [he]
  exact WilsonPlaquetteResponseSupport.outside_response_dependsOn
    n Q character character_continuous β 2 S hS p

/-- Both coordinate changes are tied to the original Wilson measure. -/
theorem secondLaw_eq_map (β : ℝ) (S : Finset (Edge (Vertex n))) (p : PlaquetteIndex n) :
    secondLaw n β S p = (wilsonLaw n Q character β 2).map
      (fun U => ((assemble (outsideSupport n S p)).symm ((assemble S).symm U).1).1) := by
  unfold secondLaw
  rw [block_marginal_eq_map n Q character character_continuous β 2 S,
    WilsonRetainedLawComparison.retainedLaw_eq_map n Q character character_continuous β 2 S,
    Measure.map_map]
  · rfl
  · exact measurable_fst.comp (assemble (outsideSupport n S p)).symm.measurable
  · exact measurable_fst.comp (assemble S).symm.measurable

/-- The second integration contracts the real nonlinear first response,
without assuming that response is a new plaquette or that its law factors. -/
theorem second_variance_contraction (β : ℝ) (S : Finset (Edge (Vertex n)))
    (hS : WilsonIndependentBlocks.Independent n (S.image (WilsonIndependentBlocks.edgeCoord n)))
    (p : PlaquetteIndex n) :
    variance (second n β S p) (secondLaw n β S p) ≤
      (1 - Real.exp (-(24 * |β| * ((outsideSupport n S p).card : ℝ)))) *
        variance (first n β S p) (WilsonCrossCovariance.retainedLaw n Q character β 2 S) := by
  have hb (q : Q) : ‖character q‖ ≤ 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      UnitaryCharacterObservables.unitary_trace_bound (WilsonEnergyDensity.representation q)
  have h := supported_response_contraction n Q character character_continuous
    2 (by norm_num) hb β 2 S (outsideSupport n S p) (first n β S p)
    (first_continuous n β S p) (first_supported n β S hS p)
  have he : 12 * |β| * 2 * ((outsideSupport n S p).card : ℝ) =
      24 * |β| * ((outsideSupport n S p).card : ℝ) := by ring
  simpa only [he] using h

/-- Eighteen links give a lattice-volume-independent second-step rate. -/
theorem second_variance_eighteen (β : ℝ) (S : Finset (Edge (Vertex n)))
    (hS : WilsonIndependentBlocks.Independent n (S.image (WilsonIndependentBlocks.edgeCoord n)))
    (p : PlaquetteIndex n) :
    variance (second n β S p) (secondLaw n β S p) ≤
      (1 - Real.exp (-(432 * |β|))) *
        variance (first n β S p) (WilsonCrossCovariance.retainedLaw n Q character β 2 S) := by
  have hcard : ((outsideSupport n S p).card : ℝ) ≤ 18 := by
    exact_mod_cast WilsonPlaquetteResponseSupport.outsideSupport_card n S hS p
  have he : Real.exp (-(432 * |β|)) ≤
      Real.exp (-(24 * |β| * ((outsideSupport n S p).card : ℝ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg β]
  exact (second_variance_contraction n β S hS p).trans
    (mul_le_mul_of_nonneg_right (by linarith) (variance_nonneg _ _))

/-- The first variance is bounded under the original Wilson law, with its
mean subtracted and the actual discarded variance retained in the proof. -/
theorem first_variance_le_original (β : ℝ) (S : Finset (Edge (Vertex n)))
    (p : PlaquetteIndex n) :
    variance (first n β S p) (WilsonCrossCovariance.retainedLaw n Q character β 2 S) ≤
      variance (WilsonBlockNoiseKernel.source n (WilsonBlockNoiseKernel.basis n p))
        (wilsonLaw n Q character β 2) := by
  let F := WilsonBlockNoiseKernel.source n (WilsonBlockNoiseKernel.basis n p)
  have hF : Continuous F := WilsonBlockNoiseKernel.source_continuous n _
  have h := GibbsResponseContraction.total_variance
    (outsideMeasure S (compactHaar Q)) (insideMeasure S (compactHaar Q))
    (splitAction n Q character β 2 S) (fun z => F (assemble S z))
    (splitAction_continuous n Q character character_continuous β 2 S)
    (hF.comp (assemble_continuous S))
  have hp := (WilsonRetainedLawComparison.wilson_coordinates_preserving
    n Q character character_continuous β 2 S).symm (assemble S).symm
  simp only [MeasurableEquiv.symm_symm] at hp
  rw [hp.variance_fun_comp hF.measurable.aemeasurable] at h
  have hn : 0 ≤ GibbsResponseContraction.removedSquare
      (outsideMeasure S (compactHaar Q)) (insideMeasure S (compactHaar Q))
      (splitAction n Q character β 2 S) (fun z => F (assemble S z)) :=
    integral_nonneg (fun _ => sq_nonneg _)
  change variance F (wilsonLaw n Q character β 2) = _ +
    variance (first n β S p) (WilsonCrossCovariance.retainedLaw n Q character β 2 S) at h
  linarith

theorem two_step_variance_bound (β : ℝ) (S : Finset (Edge (Vertex n)))
    (hS : WilsonIndependentBlocks.Independent n (S.image (WilsonIndependentBlocks.edgeCoord n)))
    (p : PlaquetteIndex n) :
    variance (second n β S p) (secondLaw n β S p) ≤
      (1 - Real.exp (-(432 * |β|))) *
        variance (WilsonBlockNoiseKernel.source n (WilsonBlockNoiseKernel.basis n p))
          (wilsonLaw n Q character β 2) := by
  have hrate := (GibbsResponseContraction.contraction_factor_range
    (432 * |β|) (by positivity)).1
  exact (second_variance_eighteen n β S hS p).trans
    (mul_le_mul_of_nonneg_left (first_variance_le_original n β S p) hrate)

end
end UnifiedTheory.Clay.YangMills.WilsonSecondResponseContraction
