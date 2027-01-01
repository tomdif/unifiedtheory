/- Polynomial response witnesses under the true four-link Wilson marginal.
Two exterior links suffice and the exact evolved action costs at most 96.
This is the local witness needed for a subsequent conditional patch integral. -/
import UnifiedTheory.Clay.YangMills.WilsonStarConditionalBridge
import UnifiedTheory.Clay.YangMills.WilsonWitnessMarginalCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarWitnessCost
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection WilsonUniformVariance
open WilsonSingleLinkStaples WilsonMiddleBoundary WilsonStarResponse
open WilsonStarConditionalBridge WilsonBlockMarginal WilsonRetainedLawComparison
open SingleLinkWilsonOscillation
open WilsonStapleSpokes (transverse_ne transverse_injective)
open WilsonWitnessMarginalCost (retainedOf)
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

omit [NeZero n] [Fact (2 < n)] in
theorem change_other (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4)
    (q : Q) (e : Edge (Vertex n)) (he : e ≠ selectedLink n (backward n x ν) μ) :
    change n U x μ ν q e = U e := Function.update_of_ne he _ _

omit [NeZero n] [Fact (2 < n)] in
theorem change_chord (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4) (q : Q) :
    ‖(change n U x μ ν q (selectedLink n (backward n x ν) μ) : ℍ) -
      (U (selectedLink n (backward n x ν) μ) : ℍ)‖ =
      ‖(q : ℍ) - (backwardStaple n Q U x μ ν : ℍ)‖ := by
  change ‖(linkValue n Q (change n U x μ ν q) (backward n x ν) μ : ℍ) -
    (linkValue n Q U (backward n x ν) μ : ℍ)‖ = _
  rw [change, link_replace_self, replacement_chord]

omit [NeZero n] in
theorem middle_survives (x : Vertex n) (μ ν : Fin 4) :
    selectedLink n (backward n x ν) μ ∉ outgoingLinks n x := by
  rw [mem_outgoingLinks]
  exact backward_ne n x ν

omit n [NeZero n] [Fact (2 < n)] in
theorem controlling_planes (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    ∃ a b : Plane, a ∈ planes μ ∧ b ∈ planes μ ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b := by
  classical
  have hc : ((planes μ).erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, planes_card]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ (planes μ).erase p := by rw [he]; simp
  have hb : b ∈ (planes μ).erase p := by rw [he]; simp
  exact ⟨a, b, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2,
    (Finset.mem_erase.mp ha).1.symm, (Finset.mem_erase.mp hb).1.symm, hab⟩

theorem change_evolved_cost (β : ℝ) (S : Finset (Edge (Vertex n)))
    (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4)
    (he : selectedLink n (backward n x ν) μ ∉ S) (q : Q) :
    |evolvedAction n Q character β 2 S (retainedOf n S (change n U x μ ν q)) -
      evolvedAction n Q character β 2 S (retainedOf n S U)| ≤
      12 * |β| * ‖(q : ℍ) - (backwardStaple n Q U x μ ν : ℍ)‖ := by
  have h := WilsonRetainedSmallRotation.evolvedAction_chord n β S
    ⟨selectedLink n (backward n x ν) μ, he⟩
    (retainedOf n S (change n U x μ ν q)) (retainedOf n S U) (by
      intro j hj
      apply change_other
      intro heq
      exact hj (Subtype.ext heq))
  dsimp only [retainedOf] at h
  rwa [change_chord] at h

theorem two_changes_evolved_cost (β t : ℝ) (S : Finset (Edge (Vertex n)))
    (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) (a b : Plane)
    (hb : b ∈ planes μ) (ha : a ∈ planes μ) (hab : a ≠ b)
    (heA : selectedLink n (backward n x (transverse μ a)) μ ∉ S)
    (heB : selectedLink n (backward n x (transverse μ b)) μ ∉ S) (q r : Q)
    (hq : ‖(q : ℍ) - (backwardStaple n Q U x μ (transverse μ a) : ℍ)‖ ≤ 4 * t)
    (hr : ‖(r : ℍ) - (backwardStaple n Q U x μ (transverse μ b) : ℍ)‖ ≤ 4 * t) :
    |evolvedAction n Q character β 2 S
        (retainedOf n S (change n (change n U x μ (transverse μ a) q) x μ (transverse μ b) r)) -
      evolvedAction n Q character β 2 S (retainedOf n S U)| ≤ 96 * |β| * t := by
  have ht : transverse μ b ≠ transverse μ a :=
    fun h => hab (transverse_injective μ b a hb ha h).symm
  have h1 := change_evolved_cost n β S U x μ _ heA q
  have h2 := change_evolved_cost n β S (change n U x μ (transverse μ a) q) x μ _ heB r
  rw [backward_change n U x μ _ _ (transverse_ne μ b hb) q, if_neg ht] at h2
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 12 * |β| by positivity)
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 12 * |β| by positivity)
  have htri := abs_sub_le
    (evolvedAction n Q character β 2 S
      (retainedOf n S (change n (change n U x μ (transverse μ a) q) x μ (transverse μ b) r)))
    (evolvedAction n Q character β 2 S (retainedOf n S (change n U x μ (transverse μ a) q)))
    (evolvedAction n Q character β 2 S (retainedOf n S U))
  nlinarith

omit [NeZero n] [Fact (2 < n)] in
theorem two_changes_outside (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (q r : Q) (e : Edge (Vertex n))
    (hν : e ≠ selectedLink n (backward n x ν) μ)
    (hκ : e ≠ selectedLink n (backward n x κ) μ) :
    change n (change n U x μ ν q) x μ κ r e = U e := by
  rw [change_other n _ x μ κ r e hκ, change_other n U x μ ν q e hν]

/-- Every backward target has two available middle links. Both remain
outside the integrated four-link star, and the true marginal cost is bounded. -/
theorem retained_witness (β : ℝ) (hβ : 1 ≤ β) (U : Configuration (Vertex n) Q)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    ∃ a b : Plane, a ∈ planes μ ∧ b ∈ planes μ ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b ∧
      ∃ W : Configuration (Vertex n) Q,
        (∀ e, e ≠ selectedLink n (backward n x (transverse μ a)) μ →
          e ≠ selectedLink n (backward n x (transverse μ b)) μ → W e = U e) ∧
        SU2TwoResponseWitness.amplitude β ≤ |response n β W x μ p - response n β U x μ p| ∧
        |evolvedAction n Q character β 2 (outgoingLinks n x) (retainedOf n (outgoingLinks n x) W) -
          evolvedAction n Q character β 2 (outgoingLinks n x)
            (retainedOf n (outgoingLinks n x) U)| ≤ 96 := by
  obtain ⟨a, b, ha, hb, hpa, hpb, hab⟩ := controlling_planes μ p hp
  obtain ⟨q, r, hq, hr, hf⟩ := two_link_witness n β hβ U x μ p a b hp ha hb hpa hpb hab
  refine ⟨a, b, ha, hb, hpa, hpb, hab,
    change n (change n U x μ (transverse μ a) q) x μ (transverse μ b) r,
    (fun e h1 h2 => two_changes_outside n U x μ _ _ q r e h1 h2), hf, ?_⟩
  have hc := two_changes_evolved_cost n β (SU2PairedResponseWitness.scale β)
    (outgoingLinks n x) U x μ a b hb ha hab (middle_survives n x μ _) (middle_survives n x μ _)
    q r hq hr
  rw [abs_of_nonneg (by linarith : 0 ≤ β)] at hc
  have ht := SU2PairedResponseWitness.scale_coupling_bound β (by linarith : 0 < β)
  nlinarith

end
end UnifiedTheory.Clay.YangMills.WilsonStarWitnessCost
