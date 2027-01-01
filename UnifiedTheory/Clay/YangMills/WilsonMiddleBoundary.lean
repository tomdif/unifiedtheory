/- Backward middle parallel links control the central field of a four-link
outgoing star. For n > 2 they share no plaquette with its other three links.
The size restriction rules out the genuine periodic overlap at n = 2. -/
import UnifiedTheory.Clay.YangMills.WilsonStapleSpokes
import UnifiedTheory.Clay.YangMills.WilsonInducedSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonMiddleBoundary
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection
open WilsonUniformVariance WilsonIndependentBlocks
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonStapleSpokes
open SU2WilsonAlignedRealization
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : Fact (1 < n) := ⟨by have h : 2 < n := Fact.out; omega⟩
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

def level (x : Vertex n) : ZMod n := ∑ i : Fin 4, x i

omit [NeZero n] [Fact (2 < n)] in
theorem level_backward (x : Vertex n) (ν : Fin 4) :
    level n (backward n x ν) = level n x - 1 := by
  simp [level, backward, Finset.sum_sub_distrib, Pi.single_apply]

omit [NeZero n] [Fact (2 < n)] in
theorem level_step (x : Vertex n) (ν : Fin 4) :
    level n (step n x ν) = level n x + 1 := by
  simp [level, step, Finset.sum_add_distrib, Pi.single_apply]

omit [NeZero n] in
theorem two_ne_zero : (2 : ZMod n) ≠ 0 := by
  intro h
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h)
  have hn := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hgt : 2 < n := Fact.out
  omega

omit [NeZero n] in
theorem backward_ne_step (x : Vertex n) (ν κ : Fin 4) :
    backward n x ν ≠ step n x κ := by
  intro h
  have he := congrArg (level n) h
  rw [level_backward, level_step] at he
  have hz : (2 : ZMod n) = 0 := by linear_combination -he
  exact two_ne_zero n hz

omit [NeZero n] in
theorem double_backward_ne (x : Vertex n) (ν κ : Fin 4) :
    backward n (backward n x ν) κ ≠ x := by
  intro h
  have he := congrArg (level n) h
  rw [level_backward, level_backward] at he
  have hz : (2 : ZMod n) = 0 := by linear_combination -he
  exact two_ne_zero n hz

omit [NeZero n] in
theorem double_backward_ne_backward (x : Vertex n) (ν κ η : Fin 4) :
    backward n (backward n x ν) κ ≠ backward n x η := by
  intro h
  have he := congrArg (level n) h
  rw [level_backward, level_backward, level_backward] at he
  have hz : (1 : ZMod n) = 0 := by linear_combination -he
  exact one_ne_zero hz

omit [NeZero n] in
theorem backward_injective (x : Vertex n) : Function.Injective (backward n x) := by
  intro ν κ h
  by_contra hn
  have he := congrArg (fun z : Vertex n => z ν) h
  change x ν - (Pi.single ν (1 : ZMod n) : Vertex n) ν =
    x ν - (Pi.single κ (1 : ZMod n) : Vertex n) ν at he
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hn, sub_zero] at he
  exact one_ne_zero (sub_eq_self.mp he)

omit [NeZero n] [Fact (2 < n)] in
theorem plane_same_transverse (μ κ : Fin 4) (p : Plane)
    (hμ : p ∈ planes μ) (hκ : p ∈ planes κ)
    (ht : transverse κ p ≠ μ) : κ = μ := by
  revert ht hκ hμ p κ μ
  decide

omit [NeZero n] in
/-- A plaquette involving the proposed middle link can touch the outgoing
star only through its central link. The common plaquette is backward. -/
theorem central_only (x : Vertex n) (μ ν κ : Fin 4) (hμν : μ ≠ ν)
    (p : PlaquetteIndex n) (hp : p ∈ affected n (backward n x ν) μ)
    (hs : p ∈ affected n x κ) :
    κ = μ ∧ p.1 = backward n x ν ∧ transverse μ p.2 = ν := by
  obtain ⟨hμ, hb⟩ := (mem_affected_iff n (backward n x ν) μ p).mp hp
  obtain ⟨hκ, hs⟩ := (mem_affected_iff n x κ p).mp hs
  rcases hb with hb | hb
  · rcases hs with hs | hs
    · exact (backward_ne n x ν (hb.symm.trans hs)).elim
    · have he : backward n x ν = backward n x (transverse κ p.2) := hb.symm.trans hs
      have ht := backward_injective n x he
      have hk := plane_same_transverse μ κ p.2 hμ hκ (by rw [← ht]; exact hμν.symm)
      exact ⟨hk, hb, by simpa only [hk] using ht.symm⟩
  · have hb' : p.1 = backward n (backward n x ν) (transverse μ p.2) := hb
    rcases hs with hs | hs
    · exact (double_backward_ne n x ν _ (hb'.symm.trans hs)).elim
    · exact (double_backward_ne_backward n x ν _ _ (hb'.symm.trans hs)).elim

theorem middle_star_excludes (x : Vertex n) (μ ν κ : Fin 4)
    (hμν : μ ≠ ν) (hκ : κ ≠ μ) :
    selectedLink n x κ ∉ WilsonInducedSupport.star n (selectedLink n (backward n x ν) μ) := by
  intro h
  obtain ⟨p, hp, hs⟩ := (WilsonInducedSupport.mem_star n _ _).mp h
  have hp' := (WilsonInducedSupport.mem_plaquetteEdges n p _).mp hp
  have hs' := (WilsonInducedSupport.mem_plaquetteEdges n p _).mp hs
  exact hκ (central_only n x μ ν κ hμν p hp' hs').1

def replacement (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4) (q : Q) : Q :=
  linkValue n Q U (backward n x ν) ν * q *
    (linkValue n Q U (step n (backward n x ν) μ) ν)⁻¹

def change (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4) (q : Q) :
    Configuration (Vertex n) Q :=
  replaceLink n Q U (backward n x ν) μ (replacement n U x μ ν q)

omit [NeZero n] [Fact (2 < n)] in
private theorem dir_ne {x y : Vertex n} {μ ν : Fin 4} (h : μ ≠ ν) :
    (x, μ) ≠ (y, ν) := fun he => h (congrArg Prod.snd he)

omit [NeZero n] in
theorem forward_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμκ : μ ≠ κ) (q : Q) :
    forwardStaple n Q (change n U x μ ν q) x μ κ = forwardStaple n Q U x μ κ := by
  unfold change forwardStaple
  rw [link_replace_other n Q U (backward n x ν) x μ κ _ (dir_ne n hμκ.symm),
    link_replace_other n Q U (backward n x ν) (step n x κ) μ μ _
      (fun h => backward_ne_step n x ν κ (congrArg Prod.fst h).symm),
    link_replace_other n Q U (backward n x ν) (step n x μ) μ κ _ (dir_ne n hμκ.symm)]

omit [NeZero n] in
theorem backward_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμκ : μ ≠ κ) (q : Q) :
    backwardStaple n Q (change n U x μ ν q) x μ κ =
      if κ = ν then q else backwardStaple n Q U x μ κ := by
  unfold change backwardStaple
  rw [link_replace_other n Q U (backward n x ν) (backward n x κ) μ κ _ (dir_ne n hμκ.symm),
    link_replace_other n Q U (backward n x ν) (step n (backward n x κ) μ) μ κ _ (dir_ne n hμκ.symm)]
  by_cases hκ : κ = ν
  · subst κ
    rw [link_replace_self, if_pos rfl]
    unfold replacement
    group
  · rw [link_replace_other n Q U (backward n x ν) (backward n x κ) μ μ _
      (fun h => hκ (backward_injective n x (congrArg Prod.fst h))), if_neg hκ]

omit [NeZero n] in
theorem stapleSum_change (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (q : Q) :
    stapleSum n (change n U x μ (transverse μ p) q) x μ =
      stapleSum n U x μ + ((q : ℍ) - (backwardStaple n Q U x μ (transverse μ p) : ℍ)) := by
  rw [stapleSum_eq_planes_sum, stapleSum_eq_planes_sum]
  have he (a : Plane) (ha : a ∈ planes μ) :
      (forwardStaple n Q (change n U x μ (transverse μ p) q) x μ (transverse μ a) : ℍ) +
        (backwardStaple n Q (change n U x μ (transverse μ p) q) x μ (transverse μ a) : ℍ) =
      ((forwardStaple n Q U x μ (transverse μ a) : ℍ) +
        (backwardStaple n Q U x μ (transverse μ a) : ℍ)) +
      if a = p then ((q : ℍ) - (backwardStaple n Q U x μ (transverse μ p) : ℍ)) else 0 := by
    rw [forward_change n U x μ _ _ (transverse_ne μ a ha) q,
      backward_change n U x μ _ _ (transverse_ne μ a ha) q]
    by_cases hap : a = p
    · subst a
      simp only [↓reduceIte]
      module
    · have ht : transverse μ a ≠ transverse μ p :=
        fun h => hap (transverse_injective μ a p ha hp h)
      simp only [if_neg hap, if_neg ht, add_zero]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hp, if_true]

omit [NeZero n] [Fact (2 < n)] in
theorem replacement_chord (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) :
    ‖(replacement n U x μ ν q : ℍ) - (linkValue n Q U (backward n x ν) μ : ℍ)‖ =
      ‖(q : ℍ) - (backwardStaple n Q U x μ ν : ℍ)‖ := by
  have he : replacement n U x μ ν (backwardStaple n Q U x μ ν) =
      linkValue n Q U (backward n x ν) μ := by unfold replacement backwardStaple; group
  rw [← he]
  unfold replacement
  rw [chord_mul_right, chord_mul_left]

end
end UnifiedTheory.Clay.YangMills.WilsonMiddleBoundary
