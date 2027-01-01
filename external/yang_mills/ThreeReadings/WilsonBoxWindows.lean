import WilsonBoxGap

/-!
Arbitrary normalized localized smooth tests may replace the original
round tests. In particular the tests can factor into one function of
each insertion coordinate. A fixed common translation is allowed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer MeasureTheory
open scoped Topology

variable {n : ℕ} {x : Points n}

structure Window (x : Points n) where
  inside : x ∈ conf n
  test : ℕ → Test n
  normalized : ∀ᶠ j in atTop, (∫ y, test j y) = 1 ∧ (∫ y, ‖test j y‖) = 1
  localizes : ∀ s ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ y, test j y ≠ 0 → y ∈ s

theorem window_limit (W : Window x) {K : Points n → ℂ} (hK : ContinuousOn K (conf n)) :
    Tendsto (fun j => (W.test j).applyTo K) atTop (𝓝 (K x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hk := (hK x W.inside).continuousAt ((conf_open _).mem_nhds W.inside)
  have hs := hk.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε))
  filter_upwards [W.normalized, W.localizes _ hs] with j hj he
  have ht : Integrable (fun y => W.test j y) :=
    by simpa using (W.test j).smearing (K := fun _ => (1:ℂ)) continuousOn_const
  have hm : (∫ y, W.test j y * K x) = K x := by
    rw [integral_mul_const, hj.1, one_mul]
  rw [dist_eq_norm, Test.applyTo]
  conv_lhs => arg 1; rhs; rw [← hm]
  rw [← integral_sub ((W.test j).smearing hK) (ht.mul_const _)]
  refine (norm_integral_le_of_norm_le (ht.norm.mul_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards with y
    rw [← mul_sub, norm_mul]
    by_cases h : W.test j y = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact he y h
  · rw [integral_mul_const, hj.2, one_mul]
    exact half_lt_self hε

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order) {S : YM.Table C.book}

def windowSample (W : Window x) (v : Fin n → C.book.Token) (u : ℕ × ℕ × ℕ) :=
  Order.smears C (f.mesh u.2.2) (f.per u.2.1) v (W.test u.1)

theorem sample_limit (ho : f.Ordered C S) (hs : S.Smooth) (W : Window x)
    (v : Fin n → C.book.Token) :
    Tendsto (windowSample C f W v) orderedTail (𝓝 (S.read x v)) := by
  have ht := window_limit W (S.smooth_read hs v).continuousOn
  intro s h
  obtain ⟨t,hts,hot,hxt⟩ := _root_.mem_nhds_iff.mp h
  apply mem_curry_iff.mpr
  filter_upwards [ht.eventually (hot.mem_nhds hxt)] with j hj
  exact Order.neighborhood (ho.reads _ v (W.test j)) (mem_of_superset (hot.mem_nhds hj) hts)

theorem translated (F : Spec.Final C f S) (w : Future C.book timeAxis) (d : ℕ)
    (a : E4) (W : Window (Points.across a (Word.positions (pairWord w d)))) :
    Tendsto (fun u => reading C f w u d -
      (windowSample C f W (Word.tokens (pairWord w d)) u).re) orderedTail (𝓝 0) := by
  have h := sample_limit C f F.room.ordered F.room.kernel.smooth W (Word.tokens (pairWord w d))
  rw [F.room.kernel.translations _ _ (separated w d)] at h
  have h₀ := ordered_value C f F.room.ordered F.room.kernel.smooth _ (separated w d)
  have hh := Complex.continuous_re.continuousAt.tendsto.comp (h₀.sub h)
  rw [show S.expect (pairWord w d) - S.read (Word.positions (pairWord w d))
    (Word.tokens (pairWord w d)) = 0 from sub_self _] at hh
  exact hh

end UnifiedTheory.Clay.YangMills.WilsonBox
end
