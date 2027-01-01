/- The actual lattice response witnesses have bounded cost under the
true evolved Wilson action, whenever the three controlling spokes remain.
The singleton first elimination automatically satisfies this condition.
Pointwise density ratios do not by themselves give neighborhood mass. -/
import UnifiedTheory.Clay.YangMills.WilsonLatticeResponseWitness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonWitnessMarginalCost
noncomputable section
open RegulatedGauge PeriodicLattice4 WilsonUniformVariance WilsonIndependentBlocks
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonStapleSpokes
open WilsonLatticeResponseWitness SU2PairedResponseWitness WilsonBlockMarginal
open WilsonRetainedLawComparison
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- The three actual links used by the witnesses. -/
def spokeSet (s : Bool) (x : Vertex n) (μ : Fin 4) : Finset (Edge (Vertex n)) :=
  (planes μ).image (fun p => selectedLink n (spokeBase n s x (transverse μ p)) (transverse μ p))

omit [NeZero n] [Fact (1 < n)] in
theorem spokeSet_card (s : Bool) (x : Vertex n) (μ : Fin 4) :
    (spokeSet n s x μ).card = 3 := by
  rw [spokeSet, Finset.card_image_iff.mpr]
  · exact planes_card μ
  · intro p hp q hq he
    exact transverse_injective μ p q hp hq (congrArg (fun e => (edgeCoord n e).2) he)

omit [NeZero n] [Fact (1 < n)] in
theorem central_not_spokeSet (s : Bool) (x : Vertex n) (μ : Fin 4) :
    selectedLink n x μ ∉ spokeSet n s x μ := by
  intro he
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp he
  exact transverse_ne μ p hp (congrArg (fun e => (edgeCoord n e).2) he).symm

omit [NeZero n] [Fact (1 < n)] in
theorem step_outside_spokeSet (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ)
    (U W : Configuration (Vertex n) Q) (h : Step n s x μ t U W)
    (e : Edge (Vertex n)) (he : e ∉ spokeSet n s x μ) : W e = U e := by
  obtain ⟨p,hp,q,_,rfl⟩ := h
  apply change_other
  intro heq
  exact he (Finset.mem_image.mpr ⟨p,hp,heq.symm⟩)

omit [NeZero n] [Fact (1 < n)] in
theorem short_path_outside_spokeSet (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ)
    (U W : Configuration (Vertex n) Q) (h : ShortPath n s x μ t U W)
    (e : Edge (Vertex n)) (he : e ∉ spokeSet n s x μ) : W e = U e := by
  obtain ⟨M,hM,hW⟩ := h
  rcases hW with rfl | hW
  · exact step_outside_spokeSet n s x μ t U _ hM e he
  · rw [step_outside_spokeSet n s x μ t M W hW e he,
      step_outside_spokeSet n s x μ t U M hM e he]

/-- Coordinates retained after an arbitrary finite elimination. -/
def retainedOf (S : Finset (Edge (Vertex n))) (U : Configuration (Vertex n) Q) :
    Outside (G := Q) S := fun e => U e.val

omit [NeZero n] [Fact (1 < n)] in
/-- All three spokes are available after the first central-link elimination. -/
theorem singleton_spokes_retained (s : Bool) (x : Vertex n) (μ : Fin 4) :
    Disjoint (spokeSet n s x μ) {selectedLink n x μ} := by
  simpa only [Finset.disjoint_singleton_right] using central_not_spokeSet n s x μ

theorem step_evolved_cost (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ)
    (S : Finset (Edge (Vertex n))) (hS : Disjoint (spokeSet n s x μ) S)
    (U W : Configuration (Vertex n) Q) (h : Step n s x μ t U W) :
    |evolvedAction n Q character β 2 S (retainedOf n S W) -
      evolvedAction n Q character β 2 S (retainedOf n S U)| ≤ 24 * |β| * t := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  let e := selectedLink n (spokeBase n s x (transverse μ p)) (transverse μ p)
  have he : e ∈ spokeSet n s x μ := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have heS : e ∉ S := fun h => Finset.disjoint_left.mp hS he h
  have hc := WilsonRetainedSmallRotation.evolvedAction_chord n β S ⟨e,heS⟩
    (retainedOf n S (change n s U x μ (transverse μ p) q)) (retainedOf n S U) (by
      intro j hj
      apply change_other
      intro heq
      exact hj (Subtype.ext heq))
  dsimp only [retainedOf] at hc
  rw [change_chord] at hc
  have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 12 * |β| by positivity)
  nlinarith

theorem short_path_evolved_cost (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (t : ℝ) (ht : 0 ≤ t) (S : Finset (Edge (Vertex n)))
    (hS : Disjoint (spokeSet n s x μ) S)
    (U W : Configuration (Vertex n) Q) (h : ShortPath n s x μ t U W) :
    |evolvedAction n Q character β 2 S (retainedOf n S W) -
      evolvedAction n Q character β 2 S (retainedOf n S U)| ≤ 48 * |β| * t := by
  obtain ⟨M,hM,hW⟩ := h
  have hc := step_evolved_cost n β s x μ t S hS U M hM
  rcases hW with rfl | hW
  · nlinarith [abs_nonneg β]
  · have hd := step_evolved_cost n β s x μ t S hS M W hW
    have htri := abs_sub_le
      (evolvedAction n Q character β 2 S (retainedOf n S W))
      (evolvedAction n Q character β 2 S (retainedOf n S M))
      (evolvedAction n Q character β 2 S (retainedOf n S U))
    linarith

/-- A witness of the original first response stays at bounded action cost
under any later marginal retaining the controlling links. This does not
assert that the response itself is unchanged by later integrations. -/
theorem evolved_witness (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (S : Finset (Edge (Vertex n)))
    (hS : Disjoint (spokeSet n s x μ) S) (U : Configuration (Vertex n) Q) :
    ∃ W, ShortPath n s x μ (scale β) U W ∧
      amplitude β ≤ |latticeResponse n β s x μ p W-latticeResponse n β s x μ p U| ∧
      |evolvedAction n Q character β 2 S (retainedOf n S W) -
        evolvedAction n Q character β 2 S (retainedOf n S U)| ≤ 48 := by
  obtain ⟨W,hpath,hs⟩ := lattice_witness n β hβ s x μ p hp U
  refine ⟨W,hpath,hs,?_⟩
  have hc := short_path_evolved_cost n β s x μ (scale β) (scale_conditions β hβ).1.le S hS U W hpath
  rw [abs_of_nonneg (by linarith : 0 ≤ β)] at hc
  have ht := scale_coupling_bound β (by linarith : 0 < β)
  nlinarith

omit [Fact (1 < n)] in
theorem weight_ratio (β : ℝ) (S : Finset (Edge (Vertex n)))
    (U W : Configuration (Vertex n) Q)
    (hcost : |evolvedAction n Q character β 2 S (retainedOf n S W) -
      evolvedAction n Q character β 2 S (retainedOf n S U)| ≤ 48) :
    Real.exp (-48) * integratedWeight n Q character β 2 S (retainedOf n S U) ≤
      integratedWeight n Q character β 2 S (retainedOf n S W) := by
  have hU := integratedWeight_positive n Q character character_continuous β 2 S (retainedOf n S U)
  have hW := integratedWeight_positive n Q character character_continuous β 2 S (retainedOf n S W)
  change |-Real.log (integratedWeight n Q character β 2 S (retainedOf n S W)) -
    -Real.log (integratedWeight n Q character β 2 S (retainedOf n S U))| ≤ 48 at hcost
  have he := Real.exp_le_exp.mpr (show -48 +
      Real.log (integratedWeight n Q character β 2 S (retainedOf n S U)) ≤
      Real.log (integratedWeight n Q character β 2 S (retainedOf n S W)) by
    have h := (abs_le.mp hcost).2
    linarith)
  simpa only [Real.exp_add,Real.exp_log hU,Real.exp_log hW] using he

/-- The density cost for the first nonlinear response is genuine:
the central link has already been integrated in this weight. -/
theorem singleton_weight_witness (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (U : Configuration (Vertex n) Q) :
    ∃ W, ShortPath n s x μ (scale β) U W ∧
      amplitude β ≤ |latticeResponse n β s x μ p W-latticeResponse n β s x μ p U| ∧
      Real.exp (-48) * integratedWeight n Q character β 2 {selectedLink n x μ}
        (retainedOf n {selectedLink n x μ} U) ≤
      integratedWeight n Q character β 2 {selectedLink n x μ}
        (retainedOf n {selectedLink n x μ} W) := by
  obtain ⟨W,hpath,hs,hc⟩ := evolved_witness n β hβ s x μ p hp {selectedLink n x μ}
    (singleton_spokes_retained n s x μ) U
  exact ⟨W,hpath,hs,weight_ratio n β {selectedLink n x μ} U W hc⟩

/-- A single endpoint combines every incident target, the normalized
conditional source, actual link moves, and the true first marginal weight. -/
theorem conditional_weight_witness (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n)
    (μ : Fin 4) (p : PlaquetteIndex n) (hp : p ∈ affected n x μ)
    (r : Exterior n Q x μ) :
    ∃ s : Bool, ∃ r' : Exterior n Q x μ,
      ShortPath n s x μ (scale β) (exteriorConfig n x μ r) (exteriorConfig n x μ r') ∧
      amplitude β ≤ |SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n p) r' -
        SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n p) r| ∧
      Real.exp (-48) * integratedWeight n Q character β 2 {selectedLink n x μ}
        (retainedOf n {selectedLink n x μ} (exteriorConfig n x μ r)) ≤
      integratedWeight n Q character β 2 {selectedLink n x μ}
        (retainedOf n {selectedLink n x μ} (exteriorConfig n x μ r')) := by
  obtain ⟨s,r',hpath,hs,_⟩ := conditional_witness_incident n β hβ x μ p hp r
  refine ⟨s,r',hpath,hs,?_⟩
  apply weight_ratio
  have hc := short_path_evolved_cost n β s x μ (scale β) (scale_conditions β hβ).1.le
    {selectedLink n x μ} (singleton_spokes_retained n s x μ)
    (exteriorConfig n x μ r) (exteriorConfig n x μ r') hpath
  rw [abs_of_nonneg (by linarith : 0 ≤ β)] at hc
  have ht := scale_coupling_bound β (by linarith : 0 < β)
  nlinarith

end
end UnifiedTheory.Clay.YangMills.WilsonWitnessMarginalCost
