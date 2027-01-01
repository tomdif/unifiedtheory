import YM.Extraction.Limits
import YM.Euclid.Words
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Order.Filter.Curry

/-!
Recover a separated reading using only the upstream ordered test-function
limit. The radius stays fixed throughout the mesh and volume limits.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.Extraction MeasureTheory Filter Function Metric
open scoped Topology ContDiff

variable {k : ℕ}

def bump (x : Points k) (j : ℕ) : ContDiffBump x :=
  ⟨1 / ((j:ℝ)+1) / 2, 1 / ((j:ℝ)+1), by positivity, by
    exact half_lt_self (by positivity)⟩

theorem bump_support (x : Points k) (j : ℕ) :
    tsupport (Complex.ofRealCLM ∘ (bump x j).normed volume) =
      closedBall x (bump x j).rOut := by
  rw [← (bump x j).tsupport_normed_eq (μ := volume)]
  unfold tsupport
  congr 1
  ext
  simp [support]

/-- For the finitely many radii that could touch another insertion,
use a zero test. For each separated point the tail is normalized. -/
def localTest (x : Points k) (j : ℕ) : Test k := by
  classical
  exact if h : closedBall x (bump x j).rOut ⊆ conf k then
    ⟨Complex.ofRealCLM ∘ (bump x j).normed volume,
      Complex.ofRealCLM.contDiff.comp (bump x j).contDiff_normed,
      by rw [HasCompactSupport, bump_support]; exact isCompact_closedBall ..,
      by rw [bump_support]; exact h⟩ else 0

theorem local_bound {K : Points k → ℂ} (hK : ContinuousOn K (conf k))
    (x : Points k) (j : ℕ) (h : closedBall x (bump x j).rOut ⊆ conf k)
    {ε : ℝ} (he : ∀ y ∈ closedBall x (bump x j).rOut, dist (K y) (K x) ≤ ε) :
    dist ((localTest x j).applyTo K) (K x) ≤ ε := by
  let b := bump x j
  have eq (y : Points k) : localTest x j y = ↑(b.normed volume y) := by
    unfold localTest
    rw [dif_pos h]
    rfl
  have hi : Integrable (fun y => (b.normed volume y : ℂ) * K y) := by
    simpa only [eq] using (localTest x j).smearing hK
  have hb : Integrable (fun y => (b.normed volume y : ℂ)) :=
    b.integrable_normed.ofReal
  have hm : (∫ y, (b.normed volume y : ℂ) * K x) = K x := by
    rw [integral_mul_const, integral_complex_ofReal, b.integral_normed]
    simp
  rw [dist_eq_norm, Test.applyTo]
  simp_rw [eq]
  conv_lhs => arg 1; rhs; rw [← hm]
  rw [← integral_sub hi (hb.mul_const _)]
  have hd : Integrable (fun y => b.normed volume y * ε) :=
    b.integrable_normed.mul_const _
  refine (norm_integral_le_of_norm_le hd ?_).trans ?_
  · filter_upwards with y
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed _)]
    by_cases hy : b.normed volume y = 0
    · simp [hy]
    have hm' : y ∈ support (b.normed volume) := hy
    rw [b.support_normed_eq] at hm'
    apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed y)
    rw [← dist_eq_norm]
    exact he y (ball_subset_closedBall hm')
  · rw [integral_mul_const, b.integral_normed, one_mul]

theorem local_value {K : Points k → ℂ} (hK : ContinuousOn K (conf k))
    {x : Points k} (hx : x ∈ conf k) :
    Tendsto (fun j => (localTest x j).applyTo K) atTop (𝓝 (K x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hk := (hK x hx).continuousAt ((conf_open _).mem_nhds hx)
  have hh := inter_mem ((conf_open _).mem_nhds hx)
    (hk.preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hε)))
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp hh
  have ht : Tendsto (fun j => (bump x j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  have hs := (closedBall_subset_closedBall hj.le).trans hd
  exact (local_bound hK x j (fun _ h => (hs h).1) (ε := ε/2)
    (fun _ h => (hs h).2)).trans_lt (half_lt_self hε)

/-- Outer index is the inverse resolution of the test, then the period,
then the common mesh index. This is an iterated filter. -/
def orderedTail : Filter (ℕ × ℕ × ℕ) :=
  (atTop : Filter ℕ).curry ((atTop : Filter ℕ).curry atTop)

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order) {S : YM.Table C.book}

def sample (w : C.book.Word) (u : ℕ × ℕ × ℕ) : ℂ :=
  Order.smears C (f.mesh u.2.2) (f.per u.2.1) (Word.tokens w)
    (localTest (Word.positions w) u.1)

theorem ordered_value (ho : f.Ordered C S) (hs : S.Smooth)
    (w : C.book.Word) (hw : Word.distinct w) :
    Tendsto (sample C f w) orderedTail (𝓝 (S.expect w)) := by
  have ht := local_value (S.smooth_read hs (Word.tokens w)).continuousOn
    (x := Word.positions w) hw
  intro s h
  obtain ⟨t, hts, hot, hxt⟩ := _root_.mem_nhds_iff.mp h
  apply mem_curry_iff.mpr
  filter_upwards [ht.eventually (hot.mem_nhds hxt)] with j hj
  have hc := Order.neighborhood
    (ho.reads _ (Word.tokens w) (localTest (Word.positions w) j))
    (mem_of_superset (hot.mem_nhds hj) hts)
  exact hc

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
