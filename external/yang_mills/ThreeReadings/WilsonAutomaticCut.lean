import WilsonExactSlab
import WilsonPlantPatterns
import WilsonWordSymmetry
import WilsonWordSupport
import WilsonRectGap

/-!
Closing the common-slab construction for the actual refining Wilson family.
The pressure statements below require no separate observable hypotheses.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

theorem finite_eventually {ι : Type} {l : Filter ι} {P : ℕ → ι → Prop}
    (K : ℕ) (h : ∀ r : ℕ, ∀ᶠ u in l, P r u) :
    ∀ᶠ u in l, ∀ r, r ≤ K → P r u :=
  (eventually_all_finite (Set.finite_Iic K)).mpr fun r _ => h r

theorem moment_cut (h : C.Makes) (w : Future C.book timeAxis) :
    ∃ (W : ℕ) (T : Patterns C w), ∀ K : ℕ, ∀ᶠ u in orderedTail, ∀ k : ℕ,
      4*W+K < 2*halfPeriod C f u.2.1 ∧
      OnStrip (measurement C f u k) W (2*halfPeriod C f u.2.1) K
        (numerator C f T.copies (Word.tokens T.four) u k)
        (fun r => numerator C f (T.pairs r) (Word.tokens (pairWord w r)) u k) := by
  obtain ⟨W,_,hW⟩ := exists_plantWidth w
  let T := plantPatterns C w W hW
  refine ⟨W,T,?_⟩
  intro K
  have pairs : ∀ᶠ u in orderedTail, ∀ r, r ≤ K → ∀ (N p : ℕ)
      (U : YM.Wilson.Config G (C.side N p)),
      smearObservable C N p (Word.tokens (pairWord w r)) ((T.pairs r).test u.1) U =
        wordObs C N p u.1 (Word.reflect w.val timeAxis) U *
          wordObs C N p u.1 (Word.carry w.val ((r : ℝ) • basis timeAxis)) U := by
    apply finite_eventually
    intro r
    rw [orderedTail, eventually_curry_iff]
    filter_upwards [plantPatterns_pair C w W hW r] with j hj
    exact Eventually.of_forall fun _ => hj
  have he : repeatShift W = (((2*W : ℕ) : ℝ) • basis timeAxis) := by simp [repeatShift]
  have shifts : ∀ᶠ u in orderedTail, ∀ r : ℕ, r ≤ K → ∀ U,
      wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1
        (Word.carry w.val ((r : ℝ) • basis timeAxis)) U =
      wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1 w.val
        (translatedField G (C.side (f.mesh u.2.2) (f.per u.2.1))
          ((C.S.denominator (f.mesh u.2.2)).val*r) U) :=
    finite_eventually K (fun r => wordObs_shift C f w.val r)
  filter_upwards [plantPatterns_all C w W hW, wordObs_local C f w W hW,
    wordObs_reflect C f h w.val, wordObs_shift C f w.val (2*W),
    wordObs_shift C f (Word.reflect w.val timeAxis) (2*W), shifts, pairs,
    large C f (4*W+K+1)]
    with u hall hl href hshift hback hs hpairs hp
  intro k
  have hw : 4*W+K < 2*halfPeriod C f u.2.1 := by omega
  have hS : OnStrip (measurement C f u k) W (2*halfPeriod C f u.2.1) K
      (numerator C f T.copies (Word.tokens T.four) u k)
      (fun r => numerator C f (T.pairs r) (Word.tokens (pairWord w r)) u k) := by
    rw [measurement_eq]
    unfold numerator
    dsimp only
    refine stack_slab G k _ _ _ _ W K (side_clock C f _ _) hw
      (wordObs C (f.mesh u.2.2) (f.per u.2.1) u.1 w.val) hl _ _ ?_ ?_
    · intro U
      unfold T
      rw [(hall _ _ U).1, he, hback U, hshift U, href, href,
        show (C.S.denominator (f.mesh u.2.2)).val * (2*W) =
          2*((C.S.denominator (f.mesh u.2.2)).val*W) by ring]
      rfl
    · intro r hr U
      rw [hpairs r hr _ _ U, href, hs r hr U]
      rfl
  exact ⟨hw,hS⟩

theorem automatic_cut (h : C.Makes) : Cut C f := by
  intro w
  obtain ⟨W,T,ht⟩ := moment_cut C f h w
  refine ⟨T,?_⟩
  filter_upwards [ht 2] with u hu
  intro k
  obtain ⟨hw,S,h₄,h₂⟩ := hu k
  exact ⟨W,S,hw,h₄,h₂⟩

theorem automatic_glue (h : C.Makes) (R : Side) : Glue C f R :=
  glue_of_cut C f R (automatic_cut C f h)

variable (B : Row) (R : Side) {S : YM.Table C.book} (F : Spec.Final C f S)

include F in
theorem pressure_compare (h : RectStarts B R C f) : Compare C f (mass B R.val) :=
  rect_compare B R C f F (automatic_cut C f F.room.cutoff) h

theorem pressure_gap (hs : G.Simple) (h : RectStarts B R C f) :
    0 < mass B R.val ∧ Gapped F.action (mass B R.val) ∧ Excited F.action (mass B R.val) :=
  rect_gap B R C f F hs (automatic_cut C f F.room.cutoff) h

theorem pressure_all_phases (L : EveryPhase.Almanac F) (h : RectStarts B R C f)
    (i : F.α.space.X) : Gapped (L.actors i) (mass B R.val) :=
  rect_phases B R C f F L (automatic_cut C f F.room.cutoff) h i

theorem pressure_floor (x : F.action.operators.H) {p : E4}
    (hp : p ∈ (F.action.momentum.diagonal x).support) (hn : p ≠ 0) :
    f.late (fun N b => B.size * shrink (Real.sqrt (Mink.m p)) R.val ≤
      rectLoss G (C.beta N b) (C.S.denominator N) R) :=
  rect_floor B R C f F (automatic_cut C f F.room.cutoff) x hp hn

end UnifiedTheory.Clay.YangMills.WilsonBox
end
