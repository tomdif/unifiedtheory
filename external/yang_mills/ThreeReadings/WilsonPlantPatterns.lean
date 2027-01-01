import WilsonPlant
import WilsonAtomicGlue

/-!
The three reflected pairs and the fixed repeat can all use the same
one-plant observable. The half-distance shift acts on the test centers
before lattice sampling, so no parity restriction on the mesh appears.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer
open scoped BigOperators Topology NNReal

variable {G : YM.Gauge} {L : YM.Register G}

def pairShift (n : ℕ) : E4 := ((n : ℝ)/2) • basis timeAxis
def repeatShift (W : ℕ) : E4 := (2*(W : ℝ)) • basis timeAxis

theorem advance_carry (w : Future L timeAxis) (n : ℕ) :
    (WilsonPhaseTransfer.advance w n).val = Word.carry w.val (pairShift n) := by
  induction n with
  | zero => simp [WilsonPhaseTransfer.advance, pairShift]
  | succ n ih =>
    rw [WilsonPhaseTransfer.advance]
    simp only [YM.OS.travel, ih, paths]
    congr 1
    simp only [pairShift, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ← add_smul, Nat.cast_succ, add_div]

theorem pairWord_carry (w : Future L timeAxis) (n : ℕ) :
    Word.carry (pairWord w n) (pairShift n) = Word.reflect w.val timeAxis ++
      Word.carry w.val ((n : ℝ) • basis timeAxis) := by
  have h : Ortho.move (Signed.reflect timeAxis) (pairShift n) = -pairShift n := by
    ext i
    by_cases hi : i = timeAxis <;> simp [pairShift, Signed.mirrored, hi]
  have hs : pairShift n + pairShift n = (n : ℝ) • basis timeAxis := by
    rw [pairShift, ← add_smul, add_halves]
  rw [pairWord, advance_carry, distribute, refl_over, paths, paths,
    h, neg_add_cancel, rest, hs]

def reflectedPair (w : Future L timeAxis) : L.Word := Word.reflect w.val timeAxis ++ w.val

def repeatWord (w : Future L timeAxis) (W : ℕ) : L.Word :=
  reflectedPair w ++ Word.carry (reflectedPair w) (repeatShift W)

theorem reflectedPair_inside (w : Future L timeAxis) (W : ℕ)
    (hW : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ))
    {a : L.Plant} (ha : a ∈ reflectedPair w) :
    -(W : ℝ) < a.1 timeAxis ∧ a.1 timeAxis < (W : ℝ) := by
  rcases List.mem_append.mp ha with h | h
  · rw [Word.reflectedPoint, List.mem_map] at h
    obtain ⟨b, hb, rfl⟩ := h
    have hb' : b ∈ w.val := List.mem_reverse.mp hb
    simp only [Signed.mirrored, ↓reduceIte]
    constructor <;> linarith [w.property.2 b hb', hW b hb']
  · exact ⟨by linarith [w.property.2 a h, hW a h], hW a h⟩

theorem repeatWord_distinct (w : Future L timeAxis) (W : ℕ)
    (hW : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ)) :
    Word.distinct (repeatWord w W) := by
  have hp : Word.distinct (reflectedPair w) := Word.twoSides w.property w.property
  rw [Word.locations, repeatWord, List.map_append, List.nodup_append]
  refine ⟨Word.locations.mp hp, Word.locations.mp (Word.still hp _), ?_⟩
  intro x
  simp only [List.mem_map, Word.carry]
  rintro ⟨a, ha, rfl⟩ y ⟨b, ⟨c, hc, rfl⟩, rfl⟩ he
  have ht := congrArg (fun z : E4 => z timeAxis) he
  change a.1 timeAxis = (c.1 + repeatShift W) timeAxis at ht
  simp [repeatShift] at ht
  linarith [(reflectedPair_inside w W hW ha).2, (reflectedPair_inside w W hW hc).1]

variable (C : Family G) (w : Future C.book timeAxis) (W : ℕ)
    (hW : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ))

def plantPatterns (hW : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ)) : Patterns C w where
  move := pairShift
  pairs n := productWindow (Points.across_in (pairShift n) (separated w n))
  four := repeatWord w W
  copies := productWindow (repeatWord_distinct w W hW)

theorem plantPatterns_pair (n : ℕ) :
    ∀ᶠ j in atTop, ∀ (N p : ℕ) (U : YM.Wilson.Config G (C.side N p)),
      smearObservable C N p (Word.tokens (pairWord w n))
        (((plantPatterns C w W hW).pairs n).test j) U =
      wordObs C N p j (Word.reflect w.val timeAxis) U *
        wordObs C N p j (Word.carry w.val ((n : ℝ) • basis timeAxis)) U := by
  filter_upwards [smearObservable_productWindow C (pairWord w n) (pairShift n) (separated w n)]
    with j hj
  intro N p U
  refine (hj N p U).trans ?_
  rw [pairWord_carry, wordObs_append]

theorem plantPatterns_four :
    ∀ᶠ j in atTop, ∀ (N p : ℕ) (U : YM.Wilson.Config G (C.side N p)),
      smearObservable C N p (Word.tokens (plantPatterns C w W hW).four)
        ((plantPatterns C w W hW).copies.test j) U =
      (wordObs C N p j (Word.reflect w.val timeAxis) U * wordObs C N p j w.val U) *
        (wordObs C N p j (Word.carry (Word.reflect w.val timeAxis) (repeatShift W)) U *
          wordObs C N p j (Word.carry w.val (repeatShift W)) U) := by
  filter_upwards [smearObservable_productWindow_zero C (repeatWord w W)
    (repeatWord_distinct w W hW)] with j hj
  intro N p U
  refine (hj N p U).trans ?_
  simp only [repeatWord, reflectedPair, distribute, wordObs_append]

/-- One localization tail for all four tests and all lattice fields. -/
theorem plantPatterns_all :
    ∀ᶠ u in orderedTail, ∀ (N p : ℕ) (U : YM.Wilson.Config G (C.side N p)),
      (smearObservable C N p (Word.tokens (plantPatterns C w W hW).four)
        ((plantPatterns C w W hW).copies.test u.1) U =
      (wordObs C N p u.1 (Word.reflect w.val timeAxis) U * wordObs C N p u.1 w.val U) *
        (wordObs C N p u.1 (Word.carry (Word.reflect w.val timeAxis) (repeatShift W)) U *
          wordObs C N p u.1 (Word.carry w.val (repeatShift W)) U)) ∧
      ∀ n, n ≤ 2 →
        smearObservable C N p (Word.tokens (pairWord w n))
          (((plantPatterns C w W hW).pairs n).test u.1) U =
        wordObs C N p u.1 (Word.reflect w.val timeAxis) U *
          wordObs C N p u.1 (Word.carry w.val ((n : ℝ) • basis timeAxis)) U := by
  rw [orderedTail, eventually_curry_iff]
  filter_upwards [plantPatterns_four C w W hW, plantPatterns_pair C w W hW 0,
    plantPatterns_pair C w W hW 1, plantPatterns_pair C w W hW 2] with j h h₀ h₁ h₂
  refine Eventually.of_forall fun _ N p U => ⟨h N p U, ?_⟩
  intro n hn
  interval_cases n
  · exact h₀ N p U
  · exact h₁ N p U
  · exact h₂ N p U

/-- Positive slab width exists even for the empty word. -/
theorem exists_plantWidth (w : Future L timeAxis) :
    ∃ W : ℕ, 0 < W ∧ ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ) := by
  have ht : ∀ᶠ W : ℕ in atTop, ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ) := by
    apply (eventually_all_finite w.val.finite_toSet).mpr
    intro a _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (a.1 timeAxis))
  exact ((eventually_gt_atTop (0 : ℕ)).and ht).exists

theorem plantCollar (w : Future L timeAxis) (W : ℕ)
    (hW : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ w.val, δ < a.1 timeAxis ∧ a.1 timeAxis < (W : ℝ) - δ := by
  have ht : ∀ᶠ j in atTop, ∀ a ∈ w.val,
      localRadius j < a.1 timeAxis ∧ a.1 timeAxis < (W : ℝ) - localRadius j := by
    apply (eventually_all_finite w.val.finite_toSet).mpr
    intro a ha
    filter_upwards [localRadius_limit.eventually (gt_mem_nhds (w.property.2 a ha)),
      localRadius_limit.eventually (gt_mem_nhds (sub_pos.mpr (hW a ha)))] with j hj hk
    exact ⟨hj, lt_sub_comm.mp hk⟩
  obtain ⟨j, hj⟩ := ht.exists
  exact ⟨localRadius j, localRadius_pos j, hj⟩

theorem plantCollar_support (w : Future L timeAxis) (W : ℕ)
    (hW : ∀ a ∈ w.val, a.1 timeAxis < (W : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ w.val, ∀ y : E4, localBump j a.1 y ≠ 0 →
      δ < y timeAxis ∧ y timeAxis < (W : ℝ) - δ := by
  obtain ⟨δ, hδ, hd⟩ := plantCollar w W hW
  refine ⟨δ/2, half_pos hδ, ?_⟩
  filter_upwards [localBump_coord_eventually (half_pos hδ)] with j hj
  intro a ha y hy
  have hv := abs_lt.mp (hj a.1 y hy timeAxis)
  constructor <;> linarith [(hd a ha).1, (hd a ha).2, hv.1, hv.2]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
