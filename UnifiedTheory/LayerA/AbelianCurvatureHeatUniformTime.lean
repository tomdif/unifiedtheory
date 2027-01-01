/-
  LayerA/AbelianCurvatureHeatUniformTime.lean — convergence of the grid heat
  series to the continuum series, uniformly on every compact positive-time
  interval `[t0, T]` and uniformly in space.

  `AbelianCurvatureHeatContinuum.series_tendstoUniformly` gives convergence
  uniform in space at each fixed `t > 0`. Here the same hypotheses (bounded
  coefficients, modewise coefficient convergence, mesh → 0) are shown to give
  one threshold `N(ε)` valid for all `t ∈ [t0, T]` simultaneously.

  The proof is quantitative mode by mode,
    |c e^{-δ t} − d e^{-λ t}| ≤ |c − d| + M·T·|δ − λ|,
  and uses the `t0`-Gaussian tail as the dominating series. It does not give
  an explicit `O(h)` rate: that needs a rate for the coefficients themselves.
-/
import UnifiedTheory.LayerA.AbelianCurvatureHeatContinuum

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace UnifiedTheory.LayerA.AbelianCurvatureHeatUniformTime

open UnifiedTheory.LayerA.AbelianCurvatureHeat
open UnifiedTheory.LayerA.AbelianCurvatureHeatContinuum
open Filter Set
open scoped Topology

/-- `x ↦ e^{-x}` is 1-Lipschitz on `[0, ∞)`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm b a] at this
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : -(b - a) + 1 ≤ Real.exp (-(b - a)) := Real.add_one_le_exp _
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : 0 < Real.exp (-a) := Real.exp_pos _
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 h5.le,
    mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hab)]

theorem discreteEigenvalue_nonneg (h : ℝ) (k : ℤ × ℤ) : 0 ≤ discreteEigenvalue h k := by
  unfold discreteEigenvalue spectralSymbol; positivity

theorem continuumEigenvalue_nonneg (k : ℤ × ℤ) : 0 ≤ continuumEigenvalue k := by
  unfold continuumEigenvalue radiusSq; positivity

open Classical in
/-- A time-independent bound for one mode's error on `[0, T]`. -/
def modeEnvelope (c d : ℤ × ℤ → ℂ) (M T h : ℝ) (k : ℤ × ℤ) : ℝ :=
  ‖c k - d k‖ + M * (T * |discreteEigenvalue h k - continuumEigenvalue k|) +
    (if frequencyWindow h k then 0 else M)

theorem modeEnvelope_nonneg (c d : ℤ × ℤ → ℂ) (M T h : ℝ) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (k : ℤ × ℤ) : 0 ≤ modeEnvelope c d M T h k := by
  unfold modeEnvelope
  split_ifs <;> positivity

/-- One mode's error is bounded on all of `[0, T]` by the envelope. -/
theorem coefficientError_le_modeEnvelope (c d : ℤ × ℤ → ℂ) (M T h t : ℝ)
    (hd : ∀ k, ‖d k‖ ≤ M) (ht : 0 ≤ t) (htT : t ≤ T) (k : ℤ × ℤ) :
    coefficientError c d h t k ≤ modeEnvelope c d M T h k := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hd k)
  have hδ := discreteEigenvalue_nonneg h k
  have hl := continuumEigenvalue_nonneg k
  unfold coefficientError modeEnvelope discreteMultiplier continuumMultiplier
  split_ifs with hk
  · set δ := discreteEigenvalue h k
    set l := continuumEigenvalue k
    have e : c k * (Real.exp (-δ * t) : ℂ) - d k * (Real.exp (-l * t) : ℂ)
        = (c k - d k) * (Real.exp (-δ * t) : ℂ)
          + d k * ((Real.exp (-δ * t) - Real.exp (-l * t) : ℝ) : ℂ) := by
      push_cast; ring
    have hE1 : Real.exp (-δ * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hδ ht]
    have hLip : |Real.exp (-δ * t) - Real.exp (-l * t)| ≤ T * |δ - l| := by
      have h1 := abs_exp_neg_sub_exp_neg_le (mul_nonneg hδ ht) (mul_nonneg hl ht)
      rw [← neg_mul, ← neg_mul] at h1
      have h2 : |δ * t - l * t| = t * |δ - l| := by
        rw [← sub_mul, abs_mul, abs_of_nonneg ht, mul_comm]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right htT (abs_nonneg _))
    rw [e]
    calc ‖(c k - d k) * (Real.exp (-δ * t) : ℂ)
            + d k * ((Real.exp (-δ * t) - Real.exp (-l * t) : ℝ) : ℂ)‖
        ≤ ‖(c k - d k) * (Real.exp (-δ * t) : ℂ)‖
            + ‖d k * ((Real.exp (-δ * t) - Real.exp (-l * t) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖c k - d k‖ * Real.exp (-δ * t)
            + ‖d k‖ * |Real.exp (-δ * t) - Real.exp (-l * t)| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ ‖c k - d k‖ * 1 + M * (T * |δ - l|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)
          · exact mul_le_mul (hd k) hLip (abs_nonneg _) hM
      _ = ‖c k - d k‖ + M * (T * |δ - l|) + 0 := by ring
  · have hE2 : Real.exp (-continuumEigenvalue k * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hl ht]
    have hT : 0 ≤ T := ht.trans htT
    have h1 : ‖c k * ((0 : ℝ) : ℂ) - d k * (Real.exp (-continuumEigenvalue k * t) : ℂ)‖
        = ‖d k‖ * Real.exp (-continuumEigenvalue k * t) := by
      rw [Complex.ofReal_zero, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [h1]
    have h2 : ‖d k‖ * Real.exp (-continuumEigenvalue k * t) ≤ M * 1 :=
      mul_le_mul (hd k) hE2 (Real.exp_pos _).le hM
    have h3 : 0 ≤ ‖c k - d k‖
        + M * (T * |discreteEigenvalue h k - continuumEigenvalue k|) := by positivity
    linarith

/-- Modewise, the envelope tends to zero along a mesh sequence. -/
theorem modeEnvelope_tendsto (c : ℕ → ℤ × ℤ → ℂ) (d : ℤ × ℤ → ℂ) (M T : ℝ) (h : ℕ → ℝ)
    (hlim : Tendsto h atTop (𝓝[≠] 0))
    (hcoeff : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k))) (k : ℤ × ℤ) :
    Tendsto (fun n => modeEnvelope (c n) d M T (h n) k) atTop (𝓝 0) := by
  classical
  have p1 : Tendsto (fun n => ‖c n k - d k‖) atTop (𝓝 0) := by
    have := ((hcoeff k).sub (tendsto_const_nhds (x := d k))).norm
    simpa using this
  have p2 : Tendsto (fun n => M * (T * |discreteEigenvalue (h n) k - continuumEigenvalue k|))
      atTop (𝓝 0) := by
    have := ((((discreteEigenvalue_tendsto k).comp hlim).sub
      (tendsto_const_nhds (x := continuumEigenvalue k))).abs.const_mul T).const_mul M
    simpa using this
  have hwin : ∀ᶠ n in atTop, frequencyWindow (h n) k :=
    (hlim.mono_right nhdsWithin_le_nhds).eventually (frequencyWindow_eventually k)
  have p3 : Tendsto (fun n => (if frequencyWindow (h n) k then (0 : ℝ) else M))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hwin] with n hn
    simp [hn]
  have := (p1.add p2).add p3
  simpa [modeEnvelope] using this

/-- **Uniform-in-time coefficient convergence.** One threshold works for every
`t ∈ [t0, T]`. -/
theorem coefficientError_tsum_uniform_time (c : ℕ → ℤ × ℤ → ℂ) (d : ℤ × ℤ → ℂ)
    (M t0 T : ℝ) (h : ℕ → ℝ) (hc : ∀ n k, ‖c n k‖ ≤ M) (hd : ∀ k, ‖d k‖ ≤ M)
    (hh : ∀ n, 0 < h n) (ht0 : 0 < t0) (ht0T : t0 ≤ T)
    (hlim : Tendsto h atTop (𝓝[≠] 0))
    (hcoeff : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc t0 T, ∑' k, coefficientError (c n) d (h n) t k < ε := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hd 0)
  have hT : 0 ≤ T := ht0.le.trans ht0T
  set B : ℤ × ℤ → ℝ := fun k => 2 * M * Real.exp (-(16 * t0) * radiusSq k) with hB
  have hBsum : Summable B := (gaussian_summable (16 * t0) (by positivity)).mul_left (2 * M)
  have hBnn : ∀ k, 0 ≤ B k := fun k => by simp only [hB]; positivity
  set G : ℕ → ℤ × ℤ → ℝ := fun n k => min (modeEnvelope (c n) d M T (h n) k) (B k) with hG
  have hGnn : ∀ n k, 0 ≤ G n k := fun n k =>
    le_min (modeEnvelope_nonneg (c n) d M T (h n) hM hT k) (hBnn k)
  have hGlim : ∀ k, Tendsto (G · k) atTop (𝓝 0) := fun k =>
    squeeze_zero (fun n => hGnn n k) (fun n => min_le_left _ _)
      (modeEnvelope_tendsto c d M T h hlim hcoeff k)
  have hs := tendsto_tsum_of_dominated_convergence hBsum hGlim
    (Eventually.of_forall fun n k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGnn n k)]
      exact min_le_right _ _)
  simp only [tsum_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with n hn t ht
  have htpos : 0 < t := ht0.trans_le ht.1
  have hGsum : Summable (G n) :=
    hBsum.of_nonneg_of_le (hGnn n) (fun k => min_le_right _ _)
  refine lt_of_le_of_lt ?_ hn
  refine (coefficientError_summable (c n) d M (h n) t (hc n) hd (hh n) htpos).tsum_le_tsum
    (fun k => ?_) hGsum
  refine le_min (coefficientError_le_modeEnvelope (c n) d M T (h n) t hd htpos.le ht.2 k) ?_
  refine (coefficientError_bound (c n) d M (h n) t (hc n) hd (hh n) htpos.le k).trans ?_
  simp only [hB]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hr : 0 ≤ radiusSq k := by unfold radiusSq; positivity
  nlinarith [mul_le_mul_of_nonneg_right ht.1 hr]

/-- **Uniform convergence on `[t0, T] × 𝕋²`.** The grid series converges to
the continuum heat series uniformly in space and in `t ∈ [t0, T]`. -/
theorem series_uniform_time (c : ℕ → ℤ × ℤ → ℂ) (d : ℤ × ℤ → ℂ)
    (M t0 T : ℝ) (h : ℕ → ℝ) (hc : ∀ n k, ‖c n k‖ ≤ M) (hd : ∀ k, ‖d k‖ ≤ M)
    (hh : ∀ n, 0 < h n) (ht0 : 0 < t0) (ht0T : t0 ≤ T)
    (hlim : Tendsto h atTop (𝓝[≠] 0))
    (hcoeff : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc t0 T, ∀ z : ℝ × ℝ,
      ‖discreteSeries (c n) (h n) t z - continuumSeries d t z‖ < ε := by
  filter_upwards [coefficientError_tsum_uniform_time c d M t0 T h hc hd hh ht0 ht0T
    hlim hcoeff hε] with n hn t ht z
  exact (series_error_bound (c n) d M (h n) t (hc n) hd (hh n)
    (ht0.trans_le ht.1) z).trans_lt (hn t ht)

/-- The reciprocal-mesh case used for the cell-average grids. -/
theorem series_reciprocal_uniform_time (c : ℕ → ℤ × ℤ → ℂ) (d : ℤ × ℤ → ℂ)
    (M t0 T : ℝ) (hc : ∀ n k, ‖c n k‖ ≤ M) (hd : ∀ k, ‖d k‖ ≤ M)
    (ht0 : 0 < t0) (ht0T : t0 ≤ T)
    (hcoeff : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 (d k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc t0 T, ∀ z : ℝ × ℝ,
      ‖discreteSeries (c n) (1 / ((n : ℝ) + 1)) t z - continuumSeries d t z‖ < ε :=
  series_uniform_time c d M t0 T _ hc hd (fun _ => by positivity) ht0 ht0T
    reciprocal_mesh_tendsto hcoeff hε

end UnifiedTheory.LayerA.AbelianCurvatureHeatUniformTime
