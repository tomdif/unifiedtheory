/- A polynomial variance contraction after the four outgoing links have
been integrated. The next block consists of two non-target backward middle
links under the true evolved law. No equivalence with the earlier nested
three-spoke API, arbitrary iteration, or physical spectral gap is asserted. -/
import UnifiedTheory.Clay.YangMills.WilsonStarVariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarContraction
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonLatticeResponseWitness
open WilsonStarFiber WilsonStarVariance WilsonWitnessMarginalCost WilsonBlockMarginal
open WilsonRetainedBlockContraction WilsonSecondResponseContraction
open WilsonStarConditionalBridge
open GibbsMarginalTower

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def action (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :=
  blockAction n Q character β 2 (outgoingLinks n x) (block n (outgoingLinks n x) x μ p)

def input (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (z : Outside (G := Q) (block n (outgoingLinks n x) x μ p) ×
      Inside (G := Q) (block n (outgoingLinks n x) x μ p)) : ℝ :=
  first n β (outgoingLinks n x) (backward n x (transverse μ p),p)
    (assemble (block n (outgoingLinks n x) x μ p) z)

def next (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :=
  response (insideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
    (action n β x μ p) (input n β x μ p)

def nextLaw (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :=
  marginal (outsideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
    (insideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q)) (action n β x μ p)

omit [Fact (2 < n)] in
theorem action_continuous (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    Continuous (action n β x μ p) := blockAction_continuous n Q character character_continuous β 2
      (outgoingLinks n x) (block n (outgoingLinks n x) x μ p)

omit [Fact (2 < n)] in
theorem input_continuous (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    Continuous (input n β x μ p) :=
  (first_continuous n β (outgoingLinks n x) (backward n x (transverse μ p),p)).comp
    (assemble_continuous (block n (outgoingLinks n x) x μ p))

omit [Fact (2 < n)] in
/-- The resulting law is a pushforward of the original interacting Wilson law. -/
theorem nextLaw_eq_map (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    nextLaw n β x μ p = (wilsonLaw n Q character β 2).map
      (fun U => ((assemble (block n (outgoingLinks n x) x μ p)).symm
        ((assemble (outgoingLinks n x)).symm U).1).1) := by
  unfold nextLaw action
  rw [block_marginal_eq_map n Q character character_continuous β 2,
    WilsonRetainedLawComparison.retainedLaw_eq_map n Q character character_continuous β 2,
    Measure.map_map]
  · rfl
  · exact measurable_fst.comp (assemble (block n (outgoingLinks n x) x μ p)).symm.measurable
  · exact measurable_fst.comp (assemble (outgoingLinks n x)).symm.measurable

/-- The polynomial conditional fluctuation survives averaging over the true
exterior law. No independence assumption on retained links is used. -/
theorem removed_lower (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    varianceFloor β ≤ GibbsResponseContraction.removedSquare
      (outsideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
      (insideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
      (action n β x μ p) (input n β x μ p) := by
  let T := block n (outgoingLinks n x) x μ p
  let μB := outsideMeasure T (compactHaar Q)
  let μX := insideMeasure T (compactHaar Q)
  let A := action n β x μ p
  let F := input n β x μ p
  let H := fun z : Outside (G := Q) T × Inside (G := Q) T => (F z-next n β x μ p z.1)^2
  have hA : Continuous A := action_continuous n β x μ p
  have hF : Continuous F := input_continuous n β x μ p
  have hR : Continuous (next n β x μ p) := response_continuous μX A F hA hF
  have hH : Continuous H := (hF.sub (hR.comp continuous_fst)).pow 2
  have hcond (r : Outside (G := Q) T) : varianceFloor β ≤ response μX A H r := by
    rw [response_eq_expectation μX A H hA r]
    have h := fiber_centered_lower n β hβ x μ p hp r (next n β x μ p r)
    have he (z : Inside (G := Q) T) :
        fiberResponse n β (outgoingLinks n x) x μ p r z = F (r,z) :=
      retained_response_eq n β x μ p r z
    simp_rw [he] at h
    exact h
  letI := marginal_probability μB μX A hA
  have hi := (response_continuous μX A H hA hH).integrable_of_hasCompactSupport
    (μ := marginal μB μX A) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (varianceFloor β)) hi hcond
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
    response_expectation μB μX A H hA hH] at h
  exact h

theorem additive_contraction (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (next n β x μ p) (nextLaw n β x μ p) ≤
      variance (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
        (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) -
          varianceFloor β := by
  have htotal := GibbsResponseContraction.total_variance
    (outsideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
    (insideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
    (action n β x μ p) (input n β x μ p)
    (action_continuous n β x μ p) (input_continuous n β x μ p)
  have hv := block_source_variance n Q character character_continuous β 2
    (outgoingLinks n x) (block n (outgoingLinks n x) x μ p)
    (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
    (first_continuous n β (outgoingLinks n x) (backward n x (transverse μ p),p))
  change variance (input n β x μ p)
    (CompactGibbsContinuity.law
      ((outsideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q)).prod
        (insideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q)))
      (action n β x μ p)) = _ at hv
  rw [hv] at htotal
  have hl := removed_lower n β hβ x μ p hp
  change _ = _ + variance (next n β x μ p) (nextLaw n β x μ p) at htotal
  linarith

omit [Fact (2 < n)] in
theorem retained_variance_upper (β : ℝ) (x : Vertex n) (p : PlaquetteIndex n) :
    variance (first n β (outgoingLinks n x) p)
      (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) ≤ 4 := by
  letI := wilsonLaw_probability n Q character character_continuous β 2
  have h := SU2PlaquetteResponseContraction.plaquette_variance_upper n p β
  rw [WilsonSingletonResponseBridge.covariance_self_eq_variance _ _
    (SU2RetainedCovariance.source_continuous n (WilsonBlockNoiseKernel.basis n p))] at h
  exact (first_variance_le_original n β (outgoingLinks n x) p).trans h

/-- A common polynomial fractional loss after the four-link integration. -/
theorem fractional_contraction (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (next n β x μ p) (nextLaw n β x μ p) ≤
      (1-varianceFloor β/4)*
        variance (first n β (outgoingLinks n x) (backward n x (transverse μ p),p))
        (WilsonCrossCovariance.retainedLaw n Q character β 2 (outgoingLinks n x)) := by
  have ha := additive_contraction n β hβ x μ p hp
  have hu := retained_variance_upper n β x (backward n x (transverse μ p),p)
  have hv := (varianceFloor_pos β (by linarith : 0 < β)).le
  have hm := mul_le_mul_of_nonneg_left hu hv
  nlinarith

theorem factor_range (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    0 ≤ 1-varianceFloor β/4 ∧ 1-varianceFloor β/4 < 1 := by
  have ha := additive_contraction n β hβ x μ p hp
  have hu := retained_variance_upper n β x (backward n x (transverse μ p),p)
  have hn := variance_nonneg (next n β x μ p) (nextLaw n β x μ p)
  have hv := varianceFloor_pos β (by linarith : 0 < β)
  constructor <;> linarith

/-- A finite-block contraction against the original plaquette variance. -/
theorem source_contraction (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (next n β x μ p) (nextLaw n β x μ p) ≤
      (1-varianceFloor β/4)*
        variance (WilsonBlockNoiseKernel.source n
          (WilsonBlockNoiseKernel.basis n (backward n x (transverse μ p),p)))
          (wilsonLaw n Q character β 2) := by
  have h1 := first_variance_le_original n β (outgoingLinks n x)
    (backward n x (transverse μ p),p)
  have h2 := fractional_contraction n β hβ x μ p hp
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (factor_range n β hβ x μ p hp).1)

end
end UnifiedTheory.Clay.YangMills.WilsonStarContraction
