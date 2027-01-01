import WilsonAutomaticCut

/-!
Common finite approximants for all moments through any fixed order.
The bound on the four-copy norm is independent of that order.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)
    {S : YM.Table C.book} (F : Spec.Final C f S)

def wordSequence (w : Future C.book timeAxis) :=
  raw (WilsonPhaseTransfer.step F.α.room) (F.α.room.GNS.plant w)

theorem smooth_moment (w : Future C.book timeAxis) (T : Patterns C w)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in orderedTail, ∀ᶠ l : ℕ in atTop,
      |smoothed C f (T.pairs n) (Word.tokens (pairWord w n)) u l - wordSequence C f F w n| < ε := by
  let v := Word.tokens (pairWord w n)
  let t := fun u => (windowSample C f (T.pairs n) v u).re
  have h₀ := actual_limit C f F.α.room F.room.ordered F.room.kernel.smooth w n
  have h₁ := h₀.sub (translated C f F w n _ (T.pairs n))
  simp only [sub_zero, sub_sub_cancel] at h₁
  have ht : Tendsto t orderedTail (𝓝 (wordSequence C f F w n)) := h₁
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos he)] with u hu
  have hs : Tendsto (smoothed C f (T.pairs n) v u) atTop (𝓝 (t u)) :=
    smoothed_limit C f (T.pairs n) v u
  filter_upwards [Metric.tendsto_nhds.mp hs _ (half_pos he)] with l hl
  rw [← Real.dist_eq]
  exact (dist_triangle _ (t u) _).trans_lt ((add_lt_add hl hu).trans_eq (add_halves ε))

theorem moment_window (w : Future C.book timeAxis) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ u in orderedTail, ∀ᶠ l : ℕ in atTop,
        ∃ A : Marked (comparisons C f u l) (halfPeriod C f u.2.1),
          repeatNorm A ≤ M ∧ ∀ n, n ≤ K → |read A n - wordSequence C f F w n| < ε := by
  obtain ⟨W,T,ht⟩ := moment_cut C f F.room.cutoff w
  let r := (S.expect T.four).re
  let M := Real.sqrt r + 1
  refine ⟨M, by unfold M; positivity, ?_⟩
  intro K ε he
  let s := fun u => (windowSample C f T.copies (Word.tokens T.four) u).re
  have hs : Tendsto (fun u => Real.sqrt (s u)) orderedTail (𝓝 (Real.sqrt r)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (sample_limit C f F.room.ordered F.room.kernel.smooth T.copies (Word.tokens T.four))).sqrt
  have hv : ∀ᶠ u in orderedTail, ∀ᶠ l : ℕ in atTop, ∀ n, n ≤ K →
      |smoothed C f (T.pairs n) (Word.tokens (pairWord w n)) u l - wordSequence C f F w n| < ε := by
    have hp : ∀ᶠ v in orderedTail.curry (atTop : Filter ℕ), ∀ n, n ≤ K →
        |smoothed C f (T.pairs n) (Word.tokens (pairWord w n)) v.1 v.2 -
          wordSequence C f F w n| < ε := by
      apply finite_eventually
      intro n
      rw [eventually_curry_iff]
      exact smooth_moment C f F w T n he
    exact eventually_curry_iff.mp hp
  filter_upwards [ht K,hv,hs.eventually (gt_mem_nhds (lt_add_one _))] with u hu h₁ h₂
  have h₃ := (smoothed_limit C f T.copies (Word.tokens T.four) u).sqrt
  filter_upwards [h₁,h₃.eventually (gt_mem_nhds h₂)] with l hl hm
  obtain ⟨hw,A,h₄,h₂'⟩ := hu l
  refine ⟨insert C f u l W A, ?_, ?_⟩
  · rw [insert_four C f u l W A (by omega), ← h₄, ← smoothed_eq]
    exact hm.le
  · intro n hn
    rw [insert_pair C f u l W A n (by omega), ← h₂' n hn, ← smoothed_eq]
    exact hl n hn

end UnifiedTheory.Clay.YangMills.WilsonBox
end
