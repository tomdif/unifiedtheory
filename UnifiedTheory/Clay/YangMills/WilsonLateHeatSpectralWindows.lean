import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A regulator-independent comparison for the spectral measure of an actual heat loss. -/

namespace UnifiedTheory.Clay.YangMills.WilsonLateHeatSpectralWindows

open MeasureTheory Set

/-- After normalization by the actual loss, mass below `lo` is exponentially
small in the number of heat steps if the unprepared law charges a higher
interval away from one. Both the original law and the heat time may vary. -/
theorem low_loss_fraction_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : Measurable x)
    (hx0 : ∀ ω, 0 ≤ x ω) (hx1 : ∀ ω, x ω ≤ 1)
    {lo hi cap : ℝ} (hlo : 0 ≤ lo) (hsep : lo < hi)
    (hhi : hi ≤ cap) (hcap : cap < 1) (n l : ℕ) (hl : 0 < l)
    (hband : 0 < μ.real (x ⁻¹' Icc hi cap)) :
    let weight := fun ω => (x ω / hi) ^ n * (1 - x ω ^ l)
    (∫ ω in {ω | x ω ≤ lo}, weight ω ∂μ) / (∫ ω, weight ω ∂μ) ≤
      (lo / hi) ^ n / (μ.real (x ⁻¹' Icc hi cap) * (1 - cap ^ l)) := by
  let weight := fun ω => (x ω / hi) ^ n * (1 - x ω ^ l)
  change (∫ ω in {ω | x ω ≤ lo}, weight ω ∂μ) / (∫ ω, weight ω ∂μ) ≤ _
  have hpos : 0 < hi := lt_of_le_of_lt hlo hsep
  have hcap0 : 0 ≤ cap := hpos.le.trans hhi
  have hcaploss : 0 < 1 - cap ^ l := sub_pos.mpr (pow_lt_one₀ hcap0 hcap hl.ne')
  have xloss (ω : Ω) : 0 ≤ 1 - x ω ^ l := sub_nonneg.mpr (pow_le_one₀ (hx0 ω) (hx1 ω))
  have w0 (ω : Ω) : 0 ≤ weight ω :=
    mul_nonneg (pow_nonneg (div_nonneg (hx0 ω) hpos.le) n) (xloss ω)
  have wbound (ω : Ω) : weight ω ≤ (1 / hi) ^ n := by
    dsimp [weight]
    calc
      _ ≤ (1 / hi) ^ n * 1 := mul_le_mul
        (pow_le_pow_left₀ (div_nonneg (hx0 ω) hpos.le)
          (div_le_div_of_nonneg_right (hx1 ω) hpos.le) n)
        (sub_le_self _ (pow_nonneg (hx0 ω) l)) (xloss ω) (by positivity)
      _ = _ := mul_one _
  have wm : Measurable weight :=
    ((hx.div_const hi).pow_const n).mul (measurable_const.sub (hx.pow_const l))
  have wi : Integrable weight μ := by
    apply (integrable_const ((1 / hi) ^ n)).mono' wm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (w0 ω)] using (wbound ω)
  have low : (∫ ω in {ω | x ω ≤ lo}, weight ω ∂μ) ≤ (lo / hi) ^ n := by
    calc
      _ ≤ ∫ _ in {ω | x ω ≤ lo}, (lo / hi) ^ n ∂μ := by
        apply setIntegral_mono_on wi.integrableOn (integrable_const _).integrableOn
          (measurableSet_le hx measurable_const)
        intro ω hω
        have hle : x ω ≤ lo := hω
        dsimp [weight]
        calc
          _ ≤ (lo / hi) ^ n * 1 := mul_le_mul
            (pow_le_pow_left₀ (div_nonneg (hx0 ω) hpos.le)
              (div_le_div_of_nonneg_right hle hpos.le) n)
            (sub_le_self _ (pow_nonneg (hx0 ω) l)) (xloss ω) (by positivity)
          _ = _ := mul_one _
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (measureReal_le_one (μ := μ))
  have high : μ.real (x ⁻¹' Icc hi cap) * (1 - cap ^ l) ≤ ∫ ω, weight ω ∂μ := by
    calc
      _ = ∫ _ in x ⁻¹' Icc hi cap, (1 - cap ^ l) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in x ⁻¹' Icc hi cap, weight ω ∂μ := by
        apply setIntegral_mono_on (integrable_const _).integrableOn wi.integrableOn
          (hx measurableSet_Icc)
        intro ω hω
        have hmem : hi ≤ x ω ∧ x ω ≤ cap := hω
        have hxpow : 1 ≤ (x ω / hi) ^ n :=
          one_le_pow₀ ((one_le_div hpos).mpr hmem.1)
        dsimp [weight]
        calc
          1 - cap ^ l ≤ 1 - x ω ^ l :=
            sub_le_sub_left (pow_le_pow_left₀ (hx0 ω) hmem.2 l) 1
          _ ≤ _ := le_mul_of_one_le_left (xloss ω) hxpow
      _ ≤ _ := setIntegral_le_integral wi (Filter.Eventually.of_forall w0)
  have denom := mul_pos hband hcaploss
  exact (div_le_div_iff₀ (denom.trans_le high) denom).mpr
    (mul_le_mul low high denom.le (by positivity))

/-- Even if the laws vary and the time indices grow arbitrarily fast, a
fixed higher interval of positive spectral weight forces the fraction of
the actual loss coming from the lower interval to tend to zero. -/
theorem low_loss_fraction_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)]
    (x : Ω → ℝ) (hx : Measurable x) (hx0 : ∀ ω, 0 ≤ x ω) (hx1 : ∀ ω, x ω ≤ 1)
    {lo hi cap p : ℝ} (hlo : 0 ≤ lo) (hsep : lo < hi) (hhi : hi ≤ cap)
    (hcap : cap < 1) (hp : 0 < p)
    (hfloor : ∀ᶠ j in Filter.atTop, p ≤ (μ j).real (x ⁻¹' Icc hi cap))
    (n : ℕ → ℕ) (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (l : ℕ) (hl : 0 < l) :
    Filter.Tendsto (fun j =>
      (∫ ω in {ω | x ω ≤ lo}, x ω ^ n j * (1 - x ω ^ l) ∂μ j) /
        (∫ ω, x ω ^ n j * (1 - x ω ^ l) ∂μ j)) Filter.atTop (nhds 0) := by
  have hpos : 0 < hi := lt_of_le_of_lt hlo hsep
  have hcaploss : 0 < 1 - cap ^ l :=
    sub_pos.mpr (pow_lt_one₀ (hpos.le.trans hhi) hcap hl.ne')
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlo hpos.le)
    ((div_lt_one hpos).mpr hsep)).comp hn
  have hlimit : Filter.Tendsto (fun j => (lo / hi) ^ n j / (p * (1 - cap ^ l)))
      Filter.atTop (nhds 0) := by simpa using hgeom.div_const (p * (1 - cap ^ l))
  apply squeeze_zero' _ _ hlimit
  · apply Filter.Eventually.of_forall
    intro j
    have hw (ω : Ω) : 0 ≤ x ω ^ n j * (1 - x ω ^ l) :=
      mul_nonneg (pow_nonneg (hx0 ω) _) (sub_nonneg.mpr (pow_le_one₀ (hx0 ω) (hx1 ω)))
    exact div_nonneg (integral_nonneg hw) (integral_nonneg hw)
  · filter_upwards [hfloor] with j hj
    have h := low_loss_fraction_le (μ j) x hx hx0 hx1 hlo hsep hhi hcap (n j) l hl
      (hp.trans_le hj)
    have scale (ω : Ω) : (x ω / hi) ^ n j * (1 - x ω ^ l) =
        (x ω ^ n j * (1 - x ω ^ l)) * (hi ^ n j)⁻¹ := by
      rw [div_pow, div_eq_mul_inv]
      ring
    simp only [scale, integral_mul_const, mul_div_mul_right _ _ (inv_ne_zero (pow_ne_zero _ hpos.ne'))] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hp hcaploss) (mul_le_mul_of_nonneg_right hj hcaploss.le))

/-- For a normalized loss law, the response obtained by removing the original
source at each end is close to its value at one whenever the low interval has
small mass. The source overlap can be chosen anew at every regulator. -/
theorem endpoint_window_deficit {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (x : Ω → ℝ) (hx : Measurable x)
    (hx0 : ∀ ω, 0 ≤ x ω) (hx1 : ∀ ω, x ω ≤ 1)
    {c u : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hu : u ≤ 1) :
    let deficit := (1 - c) ^ 2 - ∫ ω, (x ω - c) ^ 2 ∂ν
    0 ≤ deficit ∧ deficit ≤ 2 * ((1 - u) + ν.real {ω | x ω ≤ u}) := by
  let low : Set Ω := {ω | x ω ≤ u}
  have hm : MeasurableSet low := measurableSet_le hx measurable_const
  have hfactor (ω : Ω) : (1 - c) ^ 2 - (x ω - c) ^ 2 =
      (1 - x ω) * (1 + x ω - 2 * c) := by ring
  have hnonneg (ω : Ω) : 0 ≤ (1 - c) ^ 2 - (x ω - c) ^ 2 := by
    rw [hfactor]
    exact mul_nonneg (sub_nonneg.mpr (hx1 ω)) (by linarith [hx0 ω])
  have hpoly : Integrable (fun ω => (x ω - c) ^ 2) ν := by
    apply (integrable_const ((1 - c) ^ 2)).mono' ((hx.sub measurable_const).pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sub_nonneg.mp (hnonneg ω)
  have hd := (integrable_const ((1 - c) ^ 2)).sub hpoly
  have hind : Integrable (low.indicator (fun _ : Ω => (1 : ℝ))) ν :=
    (integrable_const 1).indicator hm
  have hB := ((integrable_const (1 - u)).add hind).const_mul 2
  have upper (ω : Ω) : (1 - c) ^ 2 - (x ω - c) ^ 2 ≤
      2 * ((1 - u) + low.indicator (fun _ : Ω => (1 : ℝ)) ω) := by
    rw [hfactor]
    have h := mul_le_mul_of_nonneg_left (show 1 + x ω - 2 * c ≤ 2 by linarith [hx1 ω])
      (sub_nonneg.mpr (hx1 ω))
    by_cases hmem : ω ∈ low
    · rw [indicator_of_mem hmem]
      linarith [hx0 ω]
    · rw [indicator_of_notMem hmem]
      have hxu : u < x ω := lt_of_not_ge hmem
      linarith
  have hsum := integral_mono hd hB upper
  have hI : 0 ≤ ∫ ω, (1 - c) ^ 2 - (x ω - c) ^ 2 ∂ν := integral_nonneg hnonneg
  change 0 ≤ _ ∧ _ ≤ _
  simpa [Pi.sub_apply, Pi.add_apply, integral_sub, integral_add, integral_const_mul,
    hpoly, integrable_const, hind, integral_indicator hm, setIntegral_const, low] using
    And.intro hI hsum

end UnifiedTheory.Clay.YangMills.WilsonLateHeatSpectralWindows
