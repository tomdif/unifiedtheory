import WilsonBoxApprox
import WilsonBoxWindows
import WilsonBoxSignal

/-!
Reduction to exact identities for a finite link alphabet. No marked norm
or convergence assumption on the refining Wilson law occurs in Glue.
The fixed four-copy pattern is a single separated Wilson word. Its test
and those for the three pairs need only be normalized and localized.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology
variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order) (R : Side)
    {S : YM.Table C.book}

/-- Three pairs, each with a common translation of the whole pair.
The fourth word need not be specified by a formula at this interface.
The exact finite identities below tie it to the same insertion matrix. -/
structure Patterns (w : Future C.book timeAxis) where
  move : ℕ → E4
  pairs : ∀ n, Window (Points.across (move n) (Word.positions (pairWord w n)))
  four : C.book.Word
  copies : Window (Word.positions four)

abbrev Index := ℕ × ℕ × ℕ

def smoothed {n : ℕ} {x : Points n} (W : Window x) (v : Fin n → C.book.Token)
    (u : Index) (k : ℕ) :=
  (finiteSmear C (f.mesh u.2.2) (f.per u.2.1) v (W.test u.1) k).re

theorem smoothed_limit {n : ℕ} {x : Points n} (W : Window x) (v : Fin n → C.book.Token)
    (u : Index) : Tendsto (smoothed C f W v u) atTop (𝓝 (windowSample C f W v u).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (smear_limit C (f.mesh u.2.2) (f.per u.2.1) v (W.test u.1))

def Glue : Prop :=
  ∀ w : Future C.book timeAxis, ∃ T : Patterns C w,
    ∀ᶠ u in orderedTail, ∀ k : ℕ, ∃ (X : Boxes) (A : Marked X (halfPeriod C f u.2.1)),
      16*cube X R.val - cube X (2*R.val) =
        finiteDifference C R (f.mesh u.2.2) (f.per u.2.1) k ∧
      repeatNorm A = Real.sqrt (smoothed C f T.copies (Word.tokens T.four) u k) ∧
      ∀ n, n ≤ 2 → read A n =
        smoothed C f (T.pairs n) (Word.tokens (pairWord w n)) u k

theorem three_eventually {ι : Type} {l : Filter ι} {P : ℕ → ι → Prop}
    (h : ∀ n : ℕ, n ≤ 2 → ∀ᶠ u in l, P n u) :
    ∀ᶠ u in l, ∀ n, n ≤ 2 → P n u := by
  filter_upwards [h 0 (by decide),h 1 (by decide),h 2 (by decide)] with u h₀ h₁ h₂
  intro n hn
  interval_cases n <;> assumption

theorem fits_of_glue (F : Spec.Final C f S) (h : Glue C f R) : Fits C f R := by
  intro w ε he
  obtain ⟨T,ht⟩ := h w
  let r := (S.expect T.four).re
  let M := Real.sqrt r + 1
  let s := fun u => (windowSample C f T.copies (Word.tokens T.four) u).re
  let t := fun n u => (windowSample C f (T.pairs n) (Word.tokens (pairWord w n)) u).re
  have hs : Tendsto (fun u => Real.sqrt (s u)) orderedTail (𝓝 (Real.sqrt r)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (sample_limit C f F.room.ordered F.room.kernel.smooth T.copies (Word.tokens T.four))).sqrt
  have hv : ∀ᶠ u in orderedTail, ∀ n, n ≤ 2 →
      |reading C f w u n - t n u| < ε/2 := by
    apply three_eventually
    intro n _
    have hl := (translated C f F w n _ (T.pairs n)).abs
    rw [abs_zero] at hl
    exact hl.eventually (gt_mem_nhds (half_pos he))
  refine ⟨M,?_⟩
  filter_upwards [ht,hv,hs.eventually (gt_mem_nhds (lt_add_one _))] with u hu h₁ h₂
  intro η hη
  have hd := (difference_limit C R (f.mesh u.2.2) (f.per u.2.1)).sub_const
    (difference C R (f.mesh u.2.2) (f.per u.2.1))
  rw [sub_self] at hd
  have h₃ := hd.abs
  rw [abs_zero] at h₃
  have h₄ := (smoothed_limit C f T.copies (Word.tokens T.four) u).sqrt
  have h₅ : ∀ᶠ k : ℕ in atTop, ∀ n, n ≤ 2 →
      |t n u - smoothed C f (T.pairs n) (Word.tokens (pairWord w n)) u k| < ε/2 := by
    apply three_eventually
    intro n _
    have h₆ := (smoothed_limit C f (T.pairs n) (Word.tokens (pairWord w n)) u).const_sub
      (t n u)
    change Tendsto _ _ (𝓝 (t n u - t n u)) at h₆
    rw [sub_self] at h₆
    have h₇ := h₆.abs
    rw [abs_zero] at h₇
    exact h₇.eventually (gt_mem_nhds (half_pos he))
  obtain ⟨k,hk,hm,hk'⟩ := ((h₃.eventually (gt_mem_nhds hη)).and
    ((h₄.eventually (gt_mem_nhds h₂)).and h₅)).exists
  obtain ⟨X,A,ha,hb,hc⟩ := hu k
  refine ⟨X,A,by rw [ha]; exact hk.le,by rw [hb]; exact hm.le,?_⟩
  intro n hn
  rw [hc n hn]
  refine (abs_sub_le _ (t n u) _).trans ?_
  exact (add_le_add (h₁ n hn).le (hk' n hn).le).trans_eq (add_halves ε)

/-- All ordered limits and spectral arguments after the finite gluing
identities are verified here. The small pressure estimate is separate. -/
theorem atomic_gap (F : Spec.Final C f S) (hs : G.Simple)
    (B : Row) (hg : Glue C f R) (h : Starts C f R B) :
    0 < mass B R.val ∧ Gapped F.action (mass B R.val) ∧ Excited F.action (mass B R.val) :=
  fixed_pair_excited F hs B R (fits_of_glue C f R F hg) h

end UnifiedTheory.Clay.YangMills.WilsonBox
end
