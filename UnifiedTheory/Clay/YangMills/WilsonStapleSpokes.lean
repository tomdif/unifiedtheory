/- Independent control of three staples by actual transverse lattice links.
All directions and both orientations are covered, including periodic side
length two. Opposite staples and the selected central link are unchanged. -/
import UnifiedTheory.Clay.YangMills.SU2WilsonAlignedRealization
import UnifiedTheory.Clay.YangMills.WilsonRetainedSmallRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStapleSpokes
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection
open WilsonUniformVariance WilsonIndependentBlocks
open SingleLinkWilsonOscillation WilsonSingleLinkStaples SU2WilsonAlignedRealization
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

omit [NeZero n] [Fact (1 < n)] in
theorem transverse_ne (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) :
    μ ≠ transverse μ p := by
  revert hp p μ
  decide

omit [NeZero n] [Fact (1 < n)] in
theorem transverse_injective (μ : Fin 4) (p q : Plane)
    (hp : p ∈ planes μ) (hq : q ∈ planes μ)
    (he : transverse μ p = transverse μ q) : p = q := by
  classical
  have hp' : p.1.1 = μ ∨ p.1.2 = μ := by simpa [planes] using hp
  have hq' : q.1.1 = μ ∨ q.1.2 = μ := by simpa [planes] using hq
  have hpl := p.property
  have hql := q.property
  apply Subtype.ext
  apply Prod.ext
  all_goals
    unfold transverse at he
    split_ifs at he <;> omega

/-- True selects the forward staple and its leftmost transverse link;
false selects the backward staple and its leftmost transverse link. -/
def active (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ ν : Fin 4) : Q :=
  if s then forwardStaple n Q U x μ ν else backwardStaple n Q U x μ ν

def spokeBase (s : Bool) (x : Vertex n) (ν : Fin 4) : Vertex n :=
  if s then x else backward n x ν

def replacement (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) : Q :=
  if s then q * (active n s U x μ ν)⁻¹ * linkValue n Q U (spokeBase n s x ν) ν
  else linkValue n Q U (spokeBase n s x ν) ν * active n s U x μ ν * q⁻¹

def change (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) : Configuration (Vertex n) Q :=
  replaceLink n Q U (spokeBase n s x ν) ν (replacement n s U x μ ν q)

omit [NeZero n] [Fact (1 < n)] in
private theorem dir_ne {x y : Vertex n} {μ ν : Fin 4} (h : μ ≠ ν) :
    (x,μ) ≠ (y,ν) := fun he => h (congrArg Prod.snd he)

omit [NeZero n] in
theorem forward_change_forward (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμν : μ ≠ ν) (q : Q) :
    forwardStaple n Q (change n true U x μ ν q) x μ κ =
      if κ = ν then q else forwardStaple n Q U x μ κ := by
  unfold change replacement spokeBase active
  simp only [↓reduceIte]
  unfold forwardStaple
  rw [link_replace_other n Q _ x (step n x κ) ν μ _ (dir_ne n hμν),
    link_replace_other n Q _ x (step n x μ) ν κ _
      (fun h => PeriodicPlaquetteNontriviality.step_ne n x μ (congrArg Prod.fst h))]
  by_cases hκ : κ = ν
  · subst κ
    rw [link_replace_self, if_pos rfl]
    group
  · rw [link_replace_other n Q _ x x ν κ _ (dir_ne n hκ), if_neg hκ]

omit [NeZero n] in
theorem backward_change_forward (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμν : μ ≠ ν) (hμκ : μ ≠ κ) (q : Q) :
    backwardStaple n Q (change n true U x μ ν q) x μ κ = backwardStaple n Q U x μ κ := by
  unfold change replacement spokeBase active
  simp only [↓reduceIte]
  unfold backwardStaple
  rw [link_replace_other n Q _ x (backward n x κ) ν κ _
      (fun h => backward_ne n x κ (congrArg Prod.fst h)),
    link_replace_other n Q _ x (backward n x κ) ν μ _ (dir_ne n hμν),
    link_replace_other n Q _ x (step n (backward n x κ) μ) ν κ _
      (fun h => step_backward_ne n x μ κ hμκ (congrArg Prod.fst h))]

omit [NeZero n] in
theorem backward_change_backward (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμν : μ ≠ ν) (q : Q) :
    backwardStaple n Q (change n false U x μ ν q) x μ κ =
      if κ = ν then q else backwardStaple n Q U x μ κ := by
  unfold change replacement spokeBase active
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold backwardStaple
  rw [link_replace_other n Q _ (backward n x ν) (backward n x κ) ν μ _ (dir_ne n hμν)]
  by_cases hκ : κ = ν
  · subst κ
    rw [link_replace_self, if_pos rfl,
      link_replace_other n Q _ (backward n x ν) (step n (backward n x ν) μ) ν ν _
        (fun h => PeriodicPlaquetteNontriviality.step_ne n (backward n x ν) μ
          (congrArg Prod.fst h))]
    group
  · rw [link_replace_other n Q _ (backward n x ν) (backward n x κ) ν κ _ (dir_ne n hκ),
      link_replace_other n Q _ (backward n x ν) (step n (backward n x κ) μ) ν κ _ (dir_ne n hκ),
      if_neg hκ]

omit [NeZero n] in
theorem forward_change_backward (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμν : μ ≠ ν) (q : Q) :
    forwardStaple n Q (change n false U x μ ν q) x μ κ = forwardStaple n Q U x μ κ := by
  unfold change replacement spokeBase active
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold forwardStaple
  rw [link_replace_other n Q _ (backward n x ν) x ν κ _
      (fun h => backward_ne n x ν (congrArg Prod.fst h).symm),
    link_replace_other n Q _ (backward n x ν) (step n x κ) ν μ _ (dir_ne n hμν)]
  apply congrArg _
  apply congrArg Inv.inv
  apply link_replace_other
  intro h
  have he := congrArg (fun z : Vertex n => z μ) (congrArg Prod.fst h)
  change x μ + (Pi.single μ (1 : ZMod n) : Vertex n) μ =
    x μ - (Pi.single ν (1 : ZMod n) : Vertex n) μ at he
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hμν, sub_zero, add_eq_left] at he
  exact one_ne_zero he

omit [NeZero n] in
theorem active_change (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμν : μ ≠ ν) (q : Q) :
    active n s (change n s U x μ ν q) x μ κ =
      if κ = ν then q else active n s U x μ κ := by
  cases s
  · exact backward_change_backward n U x μ ν κ hμν q
  · exact forward_change_forward n U x μ ν κ hμν q

omit [NeZero n] in
theorem passive_change (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν κ : Fin 4) (hμν : μ ≠ ν) (hμκ : μ ≠ κ) (q : Q) :
    active n (!s) (change n s U x μ ν q) x μ κ = active n (!s) U x μ κ := by
  cases s
  · exact forward_change_backward n U x μ ν κ hμν q
  · exact backward_change_forward n U x μ ν κ hμν hμκ q

omit [NeZero n] in
theorem stapleSum_active (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4) :
    stapleSum n U x μ = ∑ p ∈ planes μ,
      ((active n s U x μ (transverse μ p) : ℍ) +
       (active n (!s) U x μ (transverse μ p) : ℍ)) := by
  rw [stapleSum_eq_planes_sum]
  cases s
  · simp only [active, Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_comm]
  · rfl

omit [NeZero n] in
theorem stapleSum_change (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ) (q : Q) :
    stapleSum n (change n s U x μ (transverse μ p) q) x μ =
      stapleSum n U x μ + ((q : ℍ) - (active n s U x μ (transverse μ p) : ℍ)) := by
  rw [stapleSum_active n s, stapleSum_active n s]
  have hμp := transverse_ne μ p hp
  have he (a : Plane) (ha : a ∈ planes μ) :
      (active n s (change n s U x μ (transverse μ p) q) x μ (transverse μ a) : ℍ) +
      (active n (!s) (change n s U x μ (transverse μ p) q) x μ (transverse μ a) : ℍ) =
      ((active n s U x μ (transverse μ a) : ℍ) + (active n (!s) U x μ (transverse μ a) : ℍ)) +
      if a = p then ((q : ℍ) - (active n s U x μ (transverse μ p) : ℍ)) else 0 := by
    rw [active_change n s U x μ (transverse μ p) (transverse μ a) hμp q,
      passive_change n s U x μ (transverse μ p) (transverse μ a) hμp (transverse_ne μ a ha) q]
    by_cases hap : a = p
    · subst a
      simp only [↓reduceIte]
      module
    · have ht : transverse μ a ≠ transverse μ p :=
        fun h => hap (transverse_injective μ a p ha hp h)
      simp only [if_neg hap, if_neg ht, add_zero]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hp, if_true]

omit [NeZero n] [Fact (1 < n)] in
theorem change_other (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) (e : Edge (Vertex n))
    (he : e ≠ selectedLink n (spokeBase n s x ν) ν) :
    change n s U x μ ν q e = U e := Function.update_of_ne he _ _

omit [NeZero n] [Fact (1 < n)] in
theorem change_central (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (hμν : μ ≠ ν) (q : Q) :
    change n s U x μ ν q (selectedLink n x μ) = U (selectedLink n x μ) := by
  apply change_other
  intro h
  exact hμν (congrArg (fun e => (edgeCoord n e).2) h)

omit n [NeZero n] [Fact (1 < n)] in
theorem chord_mul_right (a b c : Q) :
    ‖((a*c : Q) : ℍ)-((b*c : Q) : ℍ)‖ = ‖(a : ℍ)-(b : ℍ)‖ := by
  change ‖(a : ℍ)*(c : ℍ)-(b : ℍ)*(c : ℍ)‖ = _
  rw [← sub_mul, norm_mul, CStarRing.norm_of_mem_unitary c.property, mul_one]

omit n [NeZero n] [Fact (1 < n)] in
theorem chord_mul_left (a b c : Q) :
    ‖((c*a : Q) : ℍ)-((c*b : Q) : ℍ)‖ = ‖(a : ℍ)-(b : ℍ)‖ := by
  change ‖(c : ℍ)*(a : ℍ)-(c : ℍ)*(b : ℍ)‖ = _
  rw [← mul_sub, norm_mul, CStarRing.norm_of_mem_unitary c.property, one_mul]

omit [NeZero n] [Fact (1 < n)] in
/-- The link displacement is exactly the intended staple displacement. -/
theorem replacement_chord (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) :
    ‖(replacement n s U x μ ν q : ℍ)-(linkValue n Q U (spokeBase n s x ν) ν : ℍ)‖ =
      ‖(q : ℍ)-(active n s U x μ ν : ℍ)‖ := by
  cases s
  · simp only [replacement, Bool.false_eq_true, ↓reduceIte]
    have h := chord_mul_right
      (linkValue n Q U (spokeBase n false x ν) ν * active n false U x μ ν)
      (linkValue n Q U (spokeBase n false x ν) ν * q) q⁻¹
    simp only [mul_inv_cancel_right] at h
    rw [h, chord_mul_left, norm_sub_rev]
  · dsimp only [replacement, ↓reduceIte]
    have h := chord_mul_right q (active n true U x μ ν)
      ((active n true U x μ ν)⁻¹ * linkValue n Q U (spokeBase n true x ν) ν)
    simpa only [mul_assoc, mul_inv_cancel_left] using h

omit [NeZero n] [Fact (1 < n)] in
theorem change_chord (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) :
    ‖(change n s U x μ ν q (selectedLink n (spokeBase n s x ν) ν) : ℍ)-
      (U (selectedLink n (spokeBase n s x ν) ν) : ℍ)‖ =
      ‖(q : ℍ)-(active n s U x μ ν : ℍ)‖ := by
  change ‖(linkValue n Q (change n s U x μ ν q) (spokeBase n s x ν) ν : ℍ)-
    (linkValue n Q U (spokeBase n s x ν) ν : ℍ)‖ = _
  rw [change, link_replace_self, replacement_chord]

/-- The actual Wilson action pays only the proved small chord cost. -/
theorem change_action_cost (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (q : Q) (β : ℝ) :
    |orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2
        (change n s U x μ ν q) -
      orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 U| ≤
      12 * |β| * ‖(q : ℍ)-(active n s U x μ ν : ℍ)‖ := by
  have h := WilsonRetainedSmallRotation.action_chord n β (spokeBase n s x ν) ν
    (change n s U x μ ν q) U (change_other n s U x μ ν q)
  rwa [change_chord] at h

/-- The three planes are enumerated without privileging a spatial direction. -/
def planeEnum (μ : Fin 4) : Fin 3 ≃ {p : Plane // p ∈ planes μ} :=
  Fintype.equivOfCardEq (by simp [planes_card])

end
end UnifiedTheory.Clay.YangMills.WilsonStapleSpokes
