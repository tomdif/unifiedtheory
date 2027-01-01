/- A second polynomial contraction of the genuine nonlinear Wilson response.
The first step integrates the selected central link. The second integrates
three controlling transverse links under the actual retained law. The rate
is volume-independent but weakens like beta^(-206). This is a two-step result,
not a closed class under arbitrary iteration or a physical spectral gap. -/
import UnifiedTheory.Clay.YangMills.WilsonSpokeVariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonPolynomialResponseContraction
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonLatticeResponseWitness
open WilsonSpokeFiber WilsonSpokeVariance WilsonWitnessMarginalCost WilsonBlockMarginal
open WilsonRetainedBlockContraction WilsonSecondResponseContraction
open GibbsMarginalTower

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def action (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) :=
  blockAction n Q character β 2 {selectedLink n x μ} (block n {selectedLink n x μ} s x μ)

def input (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (z : Outside (G := Q) (block n {selectedLink n x μ} s x μ) ×
      Inside (G := Q) (block n {selectedLink n x μ} s x μ)) : ℝ :=
  first n β {selectedLink n x μ} (target n s x μ p)
    (assemble (block n {selectedLink n x μ} s x μ) z)

def next (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) :=
  response (insideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q))
    (action n β s x μ) (input n β s x μ p)

def nextLaw (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) :=
  marginal (outsideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q))
    (insideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q)) (action n β s x μ)

omit [Fact (1 < n)] in
theorem action_continuous (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) :
    Continuous (action n β s x μ) := blockAction_continuous n Q character character_continuous β 2
      {selectedLink n x μ} (block n {selectedLink n x μ} s x μ)

omit [Fact (1 < n)] in
theorem input_continuous (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) :
    Continuous (input n β s x μ p) :=
  (first_continuous n β {selectedLink n x μ} (target n s x μ p)).comp
    (assemble_continuous (block n {selectedLink n x μ} s x μ))

omit [Fact (1 < n)] in
/-- The second law is a pushforward of the original interacting Wilson law. -/
theorem nextLaw_eq_map (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) :
    nextLaw n β s x μ = (wilsonLaw n Q character β 2).map
      (fun U => ((assemble (block n {selectedLink n x μ} s x μ)).symm
        ((assemble {selectedLink n x μ}).symm U).1).1) := by
  unfold nextLaw action
  rw [block_marginal_eq_map n Q character character_continuous β 2,
    WilsonRetainedLawComparison.retainedLaw_eq_map n Q character character_continuous β 2,
    Measure.map_map]
  · rfl
  · exact measurable_fst.comp (assemble (block n {selectedLink n x μ} s x μ)).symm.measurable
  · exact measurable_fst.comp (assemble {selectedLink n x μ}).symm.measurable

/-- The polynomial conditional fluctuation survives averaging over the true
exterior law. No independence assumption on retained links is used. -/
theorem removed_lower (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    varianceFloor β ≤ GibbsResponseContraction.removedSquare
      (outsideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q))
      (insideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q))
      (action n β s x μ) (input n β s x μ p) := by
  let T := block n {selectedLink n x μ} s x μ
  let μB := outsideMeasure T (compactHaar Q)
  let μX := insideMeasure T (compactHaar Q)
  let A := action n β s x μ
  let F := input n β s x μ p
  let H := fun z : Outside (G := Q) T × Inside (G := Q) T => (F z-next n β s x μ p z.1)^2
  have hA : Continuous A := action_continuous n β s x μ
  have hF : Continuous F := input_continuous n β s x μ p
  have hR : Continuous (next n β s x μ p) := response_continuous μX A F hA hF
  have hH : Continuous H := (hF.sub (hR.comp continuous_fst)).pow 2
  have hcond (r : Outside (G := Q) T) : varianceFloor β ≤ response μX A H r := by
    rw [response_eq_expectation μX A H hA r]
    have h := fiber_centered_lower n β hβ {selectedLink n x μ} s x μ p hp
      (singleton_spokes_retained n s x μ) r (next n β s x μ p r)
    have he (z : Inside (G := Q) T) :
        fiberResponse n β {selectedLink n x μ} s x μ p r z = F (r,z) :=
      singleton_response_eq n β s x μ p hp r z
    simp_rw [he] at h
    exact h
  letI := marginal_probability μB μX A hA
  have hi := (response_continuous μX A H hA hH).integrable_of_hasCompactSupport
    (μ := marginal μB μX A) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (varianceFloor β)) hi hcond
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
    response_expectation μB μX A H hA hH] at h
  exact h

theorem additive_contraction (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (next n β s x μ p) (nextLaw n β s x μ) ≤
      variance (first n β {selectedLink n x μ} (target n s x μ p))
        (WilsonCrossCovariance.retainedLaw n Q character β 2 {selectedLink n x μ}) -
          varianceFloor β := by
  have htotal := GibbsResponseContraction.total_variance
    (outsideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q))
    (insideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q))
    (action n β s x μ) (input n β s x μ p)
    (action_continuous n β s x μ) (input_continuous n β s x μ p)
  have hv := block_source_variance n Q character character_continuous β 2
    {selectedLink n x μ} (block n {selectedLink n x μ} s x μ)
    (first n β {selectedLink n x μ} (target n s x μ p))
    (first_continuous n β {selectedLink n x μ} (target n s x μ p))
  change variance (input n β s x μ p)
    (CompactGibbsContinuity.law
      ((outsideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q)).prod
        (insideMeasure (block n {selectedLink n x μ} s x μ) (compactHaar Q)))
      (action n β s x μ)) = _ at hv
  rw [hv] at htotal
  have hl := removed_lower n β hβ s x μ p hp
  change _ = _ + variance (next n β s x μ p) (nextLaw n β s x μ) at htotal
  linarith

omit [Fact (1 < n)] in
theorem first_variance_upper (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n) :
    variance (first n β {selectedLink n x μ} p)
      (WilsonCrossCovariance.retainedLaw n Q character β 2 {selectedLink n x μ}) ≤ 4 := by
  letI := wilsonLaw_probability n Q character character_continuous β 2
  have h := SU2PlaquetteResponseContraction.plaquette_variance_upper n p β
  rw [WilsonSingletonResponseBridge.covariance_self_eq_variance _ _
    (SU2RetainedCovariance.source_continuous n (WilsonBlockNoiseKernel.basis n p))] at h
  exact (first_variance_le_original n β {selectedLink n x μ} p).trans h

/-- A common polynomial fractional loss for this second, nonlinear step. -/
theorem fractional_contraction (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (next n β s x μ p) (nextLaw n β s x μ) ≤
      (1-varianceFloor β/4)*variance (first n β {selectedLink n x μ} (target n s x μ p))
        (WilsonCrossCovariance.retainedLaw n Q character β 2 {selectedLink n x μ}) := by
  have ha := additive_contraction n β hβ s x μ p hp
  have hu := first_variance_upper n β x μ (target n s x μ p)
  have hv := (varianceFloor_pos β (by linarith : 0 < β)).le
  have hm := mul_le_mul_of_nonneg_left hu hv
  nlinarith

theorem factor_range (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    0 ≤ 1-varianceFloor β/4 ∧ 1-varianceFloor β/4 < 1 := by
  have ha := additive_contraction n β hβ s x μ p hp
  have hu := first_variance_upper n β x μ (target n s x μ p)
  have hn := variance_nonneg (next n β s x μ p) (nextLaw n β s x μ)
  have hv := varianceFloor_pos β (by linarith : 0 < β)
  constructor <;> linarith

/-- Both integrations are now compounded with polynomial coupling losses. -/
theorem two_step_polynomial (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) :
    variance (next n β s x μ p) (nextLaw n β s x μ) ≤
      ((1-varianceFloor β/4)*(1-Real.exp (-100)/(4*(1+12*β)^2)))*
        variance (WilsonBlockNoiseKernel.source n
          (WilsonBlockNoiseKernel.basis n (target n s x μ p)))
          (wilsonLaw n Q character β 2) := by
  have h1 := WilsonSingletonResponseBridge.first_singleton_contraction n β (by linarith)
    x μ (target n s x μ p) (target_mem n s x μ p hp)
  have h2 := fractional_contraction n β hβ s x μ p hp
  have hn := (factor_range n β hβ s x μ p hp).1
  have hm := mul_le_mul_of_nonneg_left h1 hn
  exact h2.trans (by simpa only [mul_assoc] using hm)

end
end UnifiedTheory.Clay.YangMills.WilsonPolynomialResponseContraction
