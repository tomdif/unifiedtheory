/- A finite-block response contracts variance under every actual Wilson
marginal. Previous elimination may create arbitrary interactions; the bound
uses the proved surviving-coordinate oscillation, not Wilson-form closure.
For SU(2) the variance factor is 1-exp(-24*|beta|*block.card). It deteriorates
with coupling and block size. No uniform buffer iteration or gap is claimed. -/
import UnifiedTheory.Clay.YangMills.GibbsResponseContraction
import UnifiedTheory.Clay.YangMills.WilsonRetainedLawComparison
import UnifiedTheory.Clay.YangMills.ParallelOscillation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonRetainedBlockContraction
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonBlockMarginal
open GibbsMarginalTower WilsonRetainedLawComparison

variable (n : ℕ) [NeZero n] (G : Type*) [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

local instance edgeDecidableEq : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- Split a further finite block from the genuine evolved action. -/
def blockAction (χ : G → ℂ) (β c : ℝ) (S : Finset (Edge (Vertex n)))
    (T : Finset {e : Edge (Vertex n) // e ∉ S})
    (z : Outside (G := G) T × Inside (G := G) T) : ℝ :=
  evolvedAction n G χ β c S (assemble T z)

theorem blockAction_continuous (χ : G → ℂ) (hχ : Continuous χ) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S}) :
    Continuous (blockAction n G χ β c S T) :=
  (evolvedAction_continuous n G χ hχ β c S).comp (assemble_continuous T)

/-- The action cost counts only links in the newly integrated block, not
the volume or the number of earlier eliminated links. -/
theorem blockAction_oscillation (χ : G → ℂ) (hcχ : Continuous χ)
    (B : ℝ) (hB : 0 ≤ B) (hχ : ∀ g, ‖χ g‖ ≤ B) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S})
    (r : Outside (G := G) T) (x y : Inside (G := G) T) :
    |blockAction n G χ β c S T (r, x) - blockAction n G χ β c S T (r, y)| ≤
      12 * |β| * B * (T.card : ℝ) := by
  classical
  have hc : FiniteProductInfluence.OscBound
      (fun x : Inside (G := G) T => blockAction n G χ β c S T (r, x))
      (fun _ => 12 * |β| * B) := by
    intro e x y hxy
    apply evolvedAction_oscillation n G χ hcχ B hB hχ β c S e.val
    intro j hj
    by_cases hjT : j ∈ T
    · simp only [assemble_inside T _ j hjT]
      exact hxy ⟨j, hjT⟩ (fun h => hj (congrArg Subtype.val h))
    · simp only [assemble_outside T _ j hjT]
  have h := ParallelOscillation.global_difference _ _ hc x y
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_comm (T.card : ℝ)] using h

/-- The block-coordinate Gibbs law is exactly the retained Wilson law in
new coordinates. In particular it is not an independent replacement law. -/
theorem block_coordinates_preserving (χ : G → ℂ) (hχ : Continuous χ) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S}) :
    MeasurePreserving (assemble (G := G) T)
      (CompactGibbsContinuity.law
        ((outsideMeasure T (compactHaar G)).prod (insideMeasure T (compactHaar G)))
        (blockAction n G χ β c S T))
      (WilsonCrossCovariance.retainedLaw n G χ β c S) := by
  rw [retainedLaw_eq_effective n G χ hχ β c S]
  exact weightedLaw_preserving _ _ (assemble T) (assemble_preserving T (compactHaar G))
    (fun b => Real.exp (-evolvedAction n G χ β c S b))
    (Real.continuous_exp.comp (evolvedAction_continuous n G χ hχ β c S).neg).measurable

/-- The next marginal is the literal pushforward of the true retained law. -/
theorem block_marginal_eq_map (χ : G → ℂ) (hχ : Continuous χ) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S}) :
    marginal (outsideMeasure T (compactHaar G)) (insideMeasure T (compactHaar G))
      (blockAction n G χ β c S T) =
      (WilsonCrossCovariance.retainedLaw n G χ β c S).map
        (fun b => ((assemble (G := G) T).symm b).1) := by
  have hp := (block_coordinates_preserving n G χ hχ β c S T).symm (assemble T)
  unfold marginal
  rw [← hp.map_eq, Measure.map_map measurable_fst (assemble T).symm.measurable]
  rfl

/-- Transport the actual source variance, including its mean subtraction. -/
theorem block_source_variance (χ : G → ℂ) (hχ : Continuous χ) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S})
    (F : Outside (G := G) S → ℝ) (hF : Continuous F) :
    variance (fun z => F (assemble T z))
      (CompactGibbsContinuity.law
        ((outsideMeasure T (compactHaar G)).prod (insideMeasure T (compactHaar G)))
        (blockAction n G χ β c S T)) =
      variance F (WilsonCrossCovariance.retainedLaw n G χ β c S) := by
  have hp := block_coordinates_preserving n G χ hχ β c S T
  letI := CompactGibbsContinuity.law_probability
    ((outsideMeasure T (compactHaar G)).prod (insideMeasure T (compactHaar G)))
    (blockAction n G χ β c S T)
    (blockAction_continuous n G χ hχ β c S T)
  letI : IsProbabilityMeasure (WilsonCrossCovariance.retainedLaw n G χ β c S) := by
    rw [retainedLaw_eq_effective n G χ hχ β c S]
    exact CompactGibbsContinuity.law_probability _ _ (evolvedAction_continuous n G χ hχ β c S)
  have hFc : Continuous (fun z : Outside (G := G) T × Inside (G := G) T =>
      F (assemble T z)) := hF.comp (assemble_continuous T)
  rw [CompactLikelihoodVariance.variance_formula
    (CompactGibbsContinuity.law
      ((outsideMeasure T (compactHaar G)).prod (insideMeasure T (compactHaar G)))
      (blockAction n G χ β c S T)) _ hFc,
    CompactLikelihoodVariance.variance_formula
      (WilsonCrossCovariance.retainedLaw n G χ β c S) F hF,
    hp.integral_comp' (fun b => (F b) ^ 2), hp.integral_comp' F]

/-- A local source loses a definite fraction of its variance to the block
integration. The source must be supported in T; its response need not be. -/
theorem retained_variance_contraction (χ : G → ℂ) (hcχ : Continuous χ)
    (B : ℝ) (hB : 0 ≤ B) (hχ : ∀ g, ‖χ g‖ ≤ B) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S})
    (F : Outside (G := G) S → ℝ) (hF : Continuous F)
    (f : Inside (G := G) T → ℝ) (hf : Continuous f)
    (hlocal : ∀ r x, F (assemble T (r, x)) = f x) :
    variance (response (insideMeasure T (compactHaar G)) (blockAction n G χ β c S T)
      (fun z => F (assemble T z)))
      (marginal (outsideMeasure T (compactHaar G)) (insideMeasure T (compactHaar G))
        (blockAction n G χ β c S T)) ≤
      (1 - Real.exp (-(12 * |β| * B * (T.card : ℝ)))) *
        variance F (WilsonCrossCovariance.retainedLaw n G χ β c S) := by
  have he : (fun z : Outside (G := G) T × Inside (G := G) T => F (assemble T z)) =
      (fun z => f z.2) := funext (fun z => hlocal z.1 z.2)
  have h := GibbsResponseContraction.retained_variance_contraction
    (outsideMeasure T (compactHaar G)) (insideMeasure T (compactHaar G))
    (blockAction n G χ β c S T) (blockAction_continuous n G χ hcχ β c S T)
    f hf (12 * |β| * B * (T.card : ℝ))
    (blockAction_oscillation n G χ hcχ B hB hχ β c S T)
  rw [← he, block_source_variance n G χ hcχ β c S T F hF] at h
  exact h

/-- The local source on T can be constructed directly from coordinate
support; no supplied boundary-independent representation is necessary. -/
theorem supported_response_contraction (χ : G → ℂ) (hcχ : Continuous χ)
    (B : ℝ) (hB : 0 ≤ B) (hχ : ∀ g, ‖χ g‖ ≤ B) (β c : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S})
    (F : Outside (G := G) S → ℝ) (hF : Continuous F)
    (hsupport : DependsOn F (T : Set {e : Edge (Vertex n) // e ∉ S})) :
    variance (response (insideMeasure T (compactHaar G)) (blockAction n G χ β c S T)
      (fun z => F (assemble T z)))
      (marginal (outsideMeasure T (compactHaar G)) (insideMeasure T (compactHaar G))
        (blockAction n G χ β c S T)) ≤
      (1 - Real.exp (-(12 * |β| * B * (T.card : ℝ)))) *
        variance F (WilsonCrossCovariance.retainedLaw n G χ β c S) := by
  let r₀ : Outside (G := G) T := fun _ => 1
  let f : Inside (G := G) T → ℝ := fun x => F (assemble T (r₀, x))
  have hf : Continuous f := hF.comp
    ((assemble_continuous T).comp (continuous_const.prodMk continuous_id))
  apply retained_variance_contraction n G χ hcχ B hB hχ β c S T F hF f hf
  intro r x
  apply hsupport
  intro e he
  simp only [assemble_inside T _ e he]

end

noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonBlockMarginal
open GibbsMarginalTower WilsonSingleLinkStaples Filter
variable (n : ℕ) [NeZero n]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- Fundamental SU(2) specialization, still allowing any previously removed
set S and any local source on the further block T. -/
theorem su2_retained_variance_contraction (β : ℝ)
    (S : Finset (Edge (Vertex n))) (T : Finset {e : Edge (Vertex n) // e ∉ S})
    (F : Outside (G := Q) S → ℝ) (hF : Continuous F)
    (f : Inside (G := Q) T → ℝ) (hf : Continuous f)
    (hlocal : ∀ r x, F (assemble T (r, x)) = f x) :
    variance (response (insideMeasure T (compactHaar Q)) (blockAction n Q character β 2 S T)
      (fun z => F (assemble T z)))
      (marginal (outsideMeasure T (compactHaar Q)) (insideMeasure T (compactHaar Q))
        (blockAction n Q character β 2 S T)) ≤
      (1 - Real.exp (-(24 * |β| * (T.card : ℝ)))) *
        variance F (WilsonCrossCovariance.retainedLaw n Q character β 2 S) := by
  have hb (q : Q) : ‖character q‖ ≤ 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      UnitaryCharacterObservables.unitary_trace_bound (WilsonEnergyDensity.representation q)
  have h := retained_variance_contraction n Q character character_continuous
    2 (by norm_num) hb β 2 S T F hF f hf hlocal
  have he : 12 * |β| * 2 * (T.card : ℝ) = 24 * |β| * (T.card : ℝ) := by ring
  simpa only [he] using h

/-- At fixed nonempty block size, this proved comparison rate deteriorates
to one as beta grows. This concerns the bound, not the actual spectrum. -/
theorem fixed_block_factor_tendsto_one (k : ℕ) (hk : 0 < k) :
    Filter.Tendsto (fun β : ℝ => 1 - Real.exp (-(24 * β * (k : ℝ))))
      Filter.atTop (nhds 1) := by
  have hc : 0 < 24 * (k : ℝ) := by positivity
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.tendsto_id.const_mul_atTop hc)
  change Tendsto (fun β : ℝ => Real.exp (-(24 * (k : ℝ) * β))) atTop (nhds 0) at h
  have he : (fun β : ℝ => Real.exp (-(24 * (k : ℝ) * β))) =
      (fun β => Real.exp (-(24 * β * (k : ℝ)))) := by
    funext β
    congr 2
    ring
  rw [he] at h
  simpa only [sub_zero] using (tendsto_const_nhds.sub h :
    Filter.Tendsto (fun β : ℝ => 1 - Real.exp (-(24 * β * (k : ℝ)))) _ (nhds (1 - 0)))

end
end UnifiedTheory.Clay.YangMills.WilsonRetainedBlockContraction
