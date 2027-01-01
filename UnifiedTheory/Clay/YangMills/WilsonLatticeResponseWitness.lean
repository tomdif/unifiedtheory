/- Uniform response witnesses on actual Wilson lattice configurations.
The polynomial six-staple witness is realized by at most two transverse
link replacements, for every incident target and every exterior. This is
still pointwise; probability of neighborhoods and iteration remain open. -/
import UnifiedTheory.Clay.YangMills.WilsonStapleSpokes
import UnifiedTheory.Clay.YangMills.SU2PairedResponseWitness
import UnifiedTheory.Clay.YangMills.SU2ResponseAlignment

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonLatticeResponseWitness
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection
open WilsonUniformVariance WilsonIndependentBlocks SingleLinkWilsonOscillation
open WilsonSingleLinkStaples WilsonStapleSpokes SU2PairedResponseWitness
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- The target is opposite to the side on which spokes are moved. -/
def target (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) : PlaquetteIndex n :=
  (spokeBase n (!s) x (transverse μ p),p)

omit [Fact (1 < n)] in
theorem target_mem (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    target n s x μ p ∈ affected n x μ := by
  have hplane : p.1.1 = μ ∨ p.1.2 = μ := by simpa [planes] using hp
  cases s
  · exact base_mem n x μ p hplane
  · exact shifted_mem n x μ p hplane

omit [NeZero n] in
theorem target_staple (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) :
    staple n Q U x μ (target n s x μ p) = active n (!s) U x μ (transverse μ p) := by
  cases s
  · simp only [target, spokeBase, Bool.not_false, ↓reduceIte, staple, active]
  · simp only [target, spokeBase, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      staple, backward_ne n x (transverse μ p), active]

/-- Exact Haar response of the target plaquette after the central link is integrated. -/
def latticeResponse (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (U : Configuration (Vertex n) Q) : ℝ :=
  response β (active n (!s) U x μ (transverse μ p)) (stapleSum n U x μ)

/-- One small, explicitly realized link move. -/
def Step (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ)
    (U W : Configuration (Vertex n) Q) : Prop :=
  ∃ p : Plane, p ∈ planes μ ∧ ∃ q : Q,
    ‖(q : ℍ)-(active n s U x μ (transverse μ p) : ℍ)‖ ≤ 2*t ∧
    W = change n s U x μ (transverse μ p) q

/-- A path containing one or two such moves. -/
def ShortPath (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ)
    (U W : Configuration (Vertex n) Q) : Prop :=
  ∃ M, Step n s x μ t U M ∧ (W = M ∨ Step n s x μ t M W)

omit [NeZero n] in
theorem response_change (β : ℝ) (s : Bool) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) (p a : Plane) (hp : p ∈ planes μ)
    (ha : a ∈ planes μ) (q : Q) :
    latticeResponse n β s x μ p (change n s U x μ (transverse μ a) q) =
      response β (active n (!s) U x μ (transverse μ p))
        (stapleSum n U x μ + ((q : ℍ)-(active n s U x μ (transverse μ a) : ℍ))) := by
  unfold latticeResponse
  rw [passive_change n s U x μ (transverse μ a) (transverse μ p)
    (transverse_ne μ a ha) (transverse_ne μ p hp), stapleSum_change n s U x μ a ha]

omit [NeZero n] in
/-- The independent-staple witness now gives actual lattice configurations. -/
theorem lattice_witness (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (U : Configuration (Vertex n) Q) :
    ∃ W, ShortPath n s x μ (scale β) U W ∧
      amplitude β ≤ |latticeResponse n β s x μ p W-latticeResponse n β s x μ p U| := by
  let E := planeEnum μ
  let V := fun i : Fin 3 => active n s U x μ (transverse μ (E i).val)
  have h := unit_response_witness β hβ (stapleSum n U x μ)
    (active n (!s) U x μ (transverse μ p)) (stapleSum_norm_le_six n U x μ) V
  rcases h with ⟨i,q,hq,hs⟩ | ⟨i,j,hij,q,r,hq,hr,hs⟩
  · let W := change n s U x μ (transverse μ (E i).val) q
    refine ⟨W,⟨W,⟨(E i).val,(E i).property,q,hq,rfl⟩,Or.inl rfl⟩,?_⟩
    rw [show W = change n s U x μ (transverse μ (E i).val) q from rfl,
      response_change n β s U x μ p (E i).val hp (E i).property]
    exact hs
  · let M := change n s U x μ (transverse μ (E i).val) q
    let W := change n s M x μ (transverse μ (E j).val) r
    have hji : transverse μ (E j).val ≠ transverse μ (E i).val := by
      intro he
      have hplane := transverse_injective μ (E j).val (E i).val
        (E j).property (E i).property he
      exact hij (E.injective (Subtype.ext hplane)).symm
    have hV : active n s M x μ (transverse μ (E j).val) = V j := by
      dsimp only [M,V]
      rw [active_change n s U x μ (transverse μ (E i).val) (transverse μ (E j).val)
        (transverse_ne μ (E i).val (E i).property), if_neg hji]
    have hB : active n (!s) M x μ (transverse μ p) =
        active n (!s) U x μ (transverse μ p) :=
      passive_change n s U x μ (transverse μ (E i).val) (transverse μ p)
        (transverse_ne μ (E i).val (E i).property) (transverse_ne μ p hp) q
    have hA : stapleSum n M x μ = stapleSum n U x μ + ((q : ℍ)-(V i : ℍ)) :=
      stapleSum_change n s U x μ (E i).val (E i).property q
    refine ⟨W,⟨M,⟨(E i).val,(E i).property,q,hq,rfl⟩,
      Or.inr ⟨(E j).val,(E j).property,r,by simpa only [hV] using hr,rfl⟩⟩,?_⟩
    rw [show W = change n s M x μ (transverse μ (E j).val) r from rfl,
      response_change n β s M x μ p (E j).val hp (E j).property, hB, hV, hA, add_assoc]
    exact hs

omit [NeZero n] [Fact (1 < n)] in
theorem step_local (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ) (ht : 0 ≤ t)
    (U W : Configuration (Vertex n) Q) (h : Step n s x μ t U W) :
    ∃ e : Edge (Vertex n), e ≠ selectedLink n x μ ∧
      (∀ j, j ≠ e → W j = U j) ∧ (∀ j, ‖(W j : ℍ)-(U j : ℍ)‖ ≤ 2*t) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  let e := selectedLink n (spokeBase n s x (transverse μ p)) (transverse μ p)
  refine ⟨e,?_,change_other n s U x μ (transverse μ p) q,?_⟩
  · intro he
    exact transverse_ne μ p hp (congrArg (fun j => (edgeCoord n j).2) he).symm
  · intro j
    by_cases hj : j = e
    · subst j
      rwa [change_chord]
    · rw [change_other n s U x μ (transverse μ p) q j hj, sub_self, norm_zero]
      positivity

omit [NeZero n] [Fact (1 < n)] in
/-- At most two links change, and the central link is excluded. -/
theorem short_path_local (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ) (ht : 0 ≤ t)
    (U W : Configuration (Vertex n) Q) (h : ShortPath n s x μ t U W) :
    ∃ D : Finset (Edge (Vertex n)), D.card ≤ 2 ∧ selectedLink n x μ ∉ D ∧
      (∀ j, j ∉ D → W j = U j) ∧ (∀ j, ‖(W j : ℍ)-(U j : ℍ)‖ ≤ 4*t) := by
  obtain ⟨M,hM,hW⟩ := h
  obtain ⟨e,he,hMe,hMd⟩ := step_local n s x μ t ht U M hM
  rcases hW with rfl | hW
  · refine ⟨{e},by simp,by simpa using he.symm,?_,?_⟩
    · intro j hj
      exact hMe j (by simpa only [Finset.mem_singleton] using hj)
    · intro j
      exact (hMd j).trans (by linarith)
  · obtain ⟨f,hf,hWf,hWd⟩ := step_local n s x μ t ht M W hW
    refine ⟨{e,f},Finset.card_le_two,by simp [he.symm,hf.symm],?_,?_⟩
    · intro j hj
      have hne : j ≠ e ∧ j ≠ f := by simpa only [Finset.mem_insert,
        Finset.mem_singleton, not_or] using hj
      rw [hWf j hne.2, hMe j hne.1]
    · intro j
      have hn := norm_add_le ((W j : ℍ)-(M j : ℍ)) ((M j : ℍ)-(U j : ℍ))
      rw [sub_add_sub_cancel] at hn
      linarith [hMd j,hWd j]

theorem step_action_cost (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4) (t : ℝ)
    (U W : Configuration (Vertex n) Q) (h : Step n s x μ t U W) :
    |orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 W -
      orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 U| ≤ 24*|β| * t := by
  obtain ⟨p,_,q,hq,rfl⟩ := h
  have hcost := change_action_cost n s U x μ (transverse μ p) q β
  have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 12*|β| from by positivity)
  nlinarith

theorem short_path_action_cost (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (t : ℝ) (ht : 0 ≤ t) (U W : Configuration (Vertex n) Q)
    (h : ShortPath n s x μ t U W) :
    |orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 W -
      orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 U| ≤ 48*|β| * t := by
  obtain ⟨M,hM,hW⟩ := h
  have hc := step_action_cost n β s x μ t U M hM
  rcases hW with rfl | hW
  · nlinarith [abs_nonneg β]
  · have hd := step_action_cost n β s x μ t M W hW
    have htriangle := abs_sub_le
      (orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 W)
      (orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 M)
      (orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 U)
    linarith

/-- The new lattice formula is the existing normalized Wilson conditional source. -/
theorem response_eq_conditional (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ) (r : Exterior n Q x μ) :
    latticeResponse n β s x μ p (exteriorConfig n x μ r) =
      SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n (target n s x μ p)) r := by
  rw [SU2WilsonConditionalSource.conditionalSource_eq_tiltMean,
    SU2ResponseAlignment.basis_source_constant n x μ _ (target_mem n s x μ p hp)]
  have hB : exteriorWeightedStaple n x μ r
      (WilsonBlockNoiseKernel.basis n (target n s x μ p)) =
        (active n (!s) (exteriorConfig n x μ r) x μ (transverse μ p) : ℍ) := by
    unfold exteriorWeightedStaple weightedStaple WilsonBlockNoiseKernel.basis
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', target_mem n s x μ p hp,
      if_true, target_staple]
  rw [hB]
  rfl

/-- Restrict a full configuration to the exterior of the selected link. -/
def exteriorOf (x : Vertex n) (μ : Fin 4) (U : Configuration (Vertex n) Q) :
    Exterior n Q x μ := fun e => U e.val

omit [Fact (1 < n)] in
theorem exteriorConfig_exteriorOf (x : Vertex n) (μ : Fin 4)
    (U : Configuration (Vertex n) Q) (hU : U (selectedLink n x μ) = 1) :
    exteriorConfig n x μ (exteriorOf n x μ U) = U := by
  funext e
  by_cases he : e = selectedLink n x μ
  · subst e
    simp only [exteriorConfig, SingleCoordinateProduct.assemble_self, hU]
  · simp only [exteriorConfig, SingleCoordinateProduct.assemble_other _ _ he, exteriorOf]

/-- Every true exterior admits a small actual-link response witness, with
bounded Wilson action cost independent of lattice volume and beta >= 1. -/
theorem conditional_witness (β : ℝ) (hβ : 1 ≤ β) (s : Bool) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (r : Exterior n Q x μ) :
    ∃ r' : Exterior n Q x μ,
      ShortPath n s x μ (scale β) (exteriorConfig n x μ r) (exteriorConfig n x μ r') ∧
      amplitude β ≤ |SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n (target n s x μ p)) r' -
        SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n (target n s x μ p)) r| ∧
      |orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2
        (exteriorConfig n x μ r') -
        orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2
        (exteriorConfig n x μ r)| ≤ 48 := by
  obtain ⟨W,hpath,hs⟩ := lattice_witness n β hβ s x μ p hp (exteriorConfig n x μ r)
  have ht := (scale_conditions β hβ).1.le
  obtain ⟨D,_,hc,he,_⟩ := short_path_local n s x μ (scale β) ht _ W hpath
  have hW : W (selectedLink n x μ) = 1 := by
    rw [he _ hc]
    exact SingleCoordinateProduct.assemble_self _ _
  refine ⟨exteriorOf n x μ W,?_,?_,?_⟩
  · rwa [exteriorConfig_exteriorOf n x μ W hW]
  · rw [← response_eq_conditional n β s x μ p hp,
      ← response_eq_conditional n β s x μ p hp, exteriorConfig_exteriorOf n x μ W hW]
    exact hs
  · rw [exteriorConfig_exteriorOf n x μ W hW]
    have hcost := short_path_action_cost n β s x μ (scale β) ht _ W hpath
    rw [abs_of_nonneg (by linarith : 0 ≤ β)] at hcost
    have hscale := scale_coupling_bound β (by linarith : 0 < β)
    nlinarith

omit [NeZero n] [Fact (1 < n)] in
/-- Both orientation choices cover every one of the six incident targets. -/
theorem incident_target (x : Vertex n) (μ : Fin 4) (p : PlaquetteIndex n)
    (hp : p ∈ affected n x μ) :
    p.2 ∈ planes μ ∧ ∃ s : Bool, p = target n s x μ p.2 := by
  obtain ⟨hplane,hbase⟩ := (mem_affected_iff n x μ p).mp hp
  refine ⟨hplane,?_⟩
  rcases hbase with hbase | hbase
  · exact ⟨false,Prod.ext hbase rfl⟩
  · exact ⟨true,Prod.ext hbase rfl⟩

theorem conditional_witness_incident (β : ℝ) (hβ : 1 ≤ β) (x : Vertex n)
    (μ : Fin 4) (p : PlaquetteIndex n) (hp : p ∈ affected n x μ)
    (r : Exterior n Q x μ) :
    ∃ s : Bool, ∃ r' : Exterior n Q x μ,
      ShortPath n s x μ (scale β) (exteriorConfig n x μ r) (exteriorConfig n x μ r') ∧
      amplitude β ≤ |SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n p) r' -
        SU2WilsonConditionalSource.conditionalSource n x μ β
        (WilsonBlockNoiseKernel.basis n p) r| ∧
      |orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2
        (exteriorConfig n x μ r') -
        orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2
        (exteriorConfig n x μ r)| ≤ 48 := by
  obtain ⟨hplane,s,he⟩ := incident_target n x μ p hp
  refine ⟨s,?_⟩
  simpa only [← he] using conditional_witness n β hβ s x μ p.2 hplane r

end
end UnifiedTheory.Clay.YangMills.WilsonLatticeResponseWitness
