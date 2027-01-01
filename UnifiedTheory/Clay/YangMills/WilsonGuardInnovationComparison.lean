import Mathlib

/-! Two-sided comparison for an exterior record with uniform absolute maximal
correlation. The forward heat secant uses times a fixed distance apart even
when the block duration tends to zero. The Wilson correlation and continuum
calibration estimates are inputs to the application. -/

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonGuardInnovationComparison

/-- On one conditional fiber, `v` is mean endpoint variance, `c` is real
cross covariance, and `d` is half the squared difference of the means. -/
theorem fiber_comparison {q r v c d : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q)
    (hq : q < 1) (hv : 0 ≤ v) (hc : |c| ≤ r * v) (hd : 0 ≤ d) :
    (1 - q) / (1 + q) * (v - c + d) ≤ (1 - r) * v + d ∧
      (1 - r) * v + d ≤ v - c + d := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  have hq₀ := hr.trans hrq
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + q)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrq) hv,
      mul_nonneg (sub_nonneg.mpr hq.le) (show 0 ≤ r * v + c by linarith),
      mul_nonneg hq₀ hd]
  · linarith

/-- The integrated comparison allows different covariance bounds on each
fiber and requires no lower bound on conditional variances. -/
theorem expected_comparison {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {q : ℝ} (hq : q < 1) (r v c d : Y → ℝ)
    (hf : ∀ᵐ y ∂μ, 0 ≤ r y ∧ r y ≤ q ∧ 0 ≤ v y ∧
      |c y| ≤ r y * v y ∧ 0 ≤ d y)
    (hJ : Integrable (fun y => (1 - r y) * v y + d y) μ)
    (hL : Integrable (fun y => v y - c y + d y) μ) :
    (1 - q) / (1 + q) * (∫ y, v y - c y + d y ∂μ) ≤
      (∫ y, (1 - r y) * v y + d y ∂μ) ∧
    (∫ y, (1 - r y) * v y + d y ∂μ) ≤ (∫ y, v y - c y + d y ∂μ) := by
  have hboth := hf.mono fun y ⟨hr, hrq, hv, hc, hd⟩ =>
    fiber_comparison hr hrq hq hv hc hd
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (hL.const_mul _) hJ (hboth.mono fun _ h => h.1)
  · exact integral_mono_ae hJ hL (hboth.mono fun _ h => h.2)

/-- A forward secant converts fixed-clock heat data into a lower bound for
the innovation of the very same prepared source. -/
theorem forward_secant_le_innovation {G : ℝ → ℝ} {u h t k J : ℝ}
    (hG : ∀ s > 0, 0 < G s)
    (hc : ConvexOn ℝ (Set.Ioi 0) (fun s => Real.log (G s)))
    (hu : 0 < u) (hh : 0 < h) (hht : h ≤ t) (hk : 0 ≤ k)
    (hJ : k * (G u - G (u + h)) ≤ J) :
    k * (1 - Real.exp (-h * ((Real.log (G u) - Real.log (G (u + t))) / t))) / h
      ≤ J / (h * G u) := by
  have ht := hh.trans_le hht
  have hgu := hG u hu
  have hguh := hG (u+h) (add_pos hu hh)
  have hslope := hc.secant_mono (a := u) (x := u+h) (y := u+t)
    (show u ∈ Set.Ioi 0 from hu) (show u+h ∈ Set.Ioi 0 from add_pos hu hh)
    (show u+t ∈ Set.Ioi 0 from add_pos hu ht) (by linarith) (by linarith) (by linarith)
  simp only [add_sub_cancel_left] at hslope
  have hlog : Real.log (G (u+h)) - Real.log (G u) ≤
      -h * ((Real.log (G u) - Real.log (G (u+t))) / t) := by
    have hs := (div_le_iff₀ hh).mp hslope
    linarith only [hs, show (Real.log (G (u+t)) - Real.log (G u)) / t * h =
      -h * ((Real.log (G u) - Real.log (G (u+t))) / t) by ring]
  have hrat := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hguh, Real.exp_log hgu] at hrat
  have hheat := (div_le_iff₀ hgu).mp hrat
  rw [div_le_div_iff₀ hh (mul_pos hh hgu)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ hh.le)
  have hloss := mul_le_mul_of_nonneg_left
    (sub_le_sub_left hheat (G u)) hk
  nlinarith only [mul_le_mul_of_nonneg_right hloss hh.le]

open Filter
open scoped Topology

/-- An explicit bound for the mean of a nonnegative observable under the
positive heat tilt. A set of positive measure within half the energy
window pays for the denominator. The observable can be unbounded. -/
theorem tilted_excess_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (E F : X → ℝ) (hE : Measurable E) {t a ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hF : Integrable F μ)
    (hW : Integrable (fun x => Real.exp (-t * E x)) μ)
    (hFW : Integrable (fun x => F x * Real.exp (-t * E x)) μ)
    (hnear : ∀ᵐ x ∂μ, 0 ≤ F x ∧ (E x < a → F x ≤ ε))
    (hm : 0 < μ.real {x | E x ≤ a / 2}) :
    (∫ x, F x * Real.exp (-t * E x) ∂μ) / (∫ x, Real.exp (-t * E x) ∂μ) ≤
      ε + ((∫ x, F x ∂μ) / μ.real {x | E x ≤ a / 2}) * Real.exp (-(a/2) * t) := by
  let S := {x | E x ≤ a / 2}
  have hS : MeasurableSet S := measurableSet_le hE measurable_const
  have hlo : μ.real S * Real.exp (-t * (a/2)) ≤ ∫ x, Real.exp (-t * E x) ∂μ := by
    have h := integral_mono_ae
      ((integrable_const (Real.exp (-t * (a/2)))).indicator hS) hW
      (Filter.Eventually.of_forall (fun x => show
        S.indicator (fun _ => Real.exp (-t * (a/2))) x ≤ Real.exp (-t * E x) from by
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr ht))
          · rw [Set.indicator_of_notMem hx]
            exact (Real.exp_pos _).le))
    simpa [integral_indicator_const _ hS, smul_eq_mul] using h
  have hg := (mul_pos hm (Real.exp_pos _)).trans_le hlo
  have hpoint : ∀ᵐ x ∂μ, F x * Real.exp (-t * E x) ≤
      ε * Real.exp (-t * E x) + Real.exp (-t * a) * F x := by
    filter_upwards [hnear] with x hx
    by_cases he : E x < a
    · exact (mul_le_mul_of_nonneg_right (hx.2 he) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hx.1))
    · have hw := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_gt he)
          (neg_nonpos.mpr ht))
      nlinarith only [mul_le_mul_of_nonneg_left hw hx.1,
        mul_nonneg hε (Real.exp_pos (-t * E x)).le]
  have hi := integral_mono_ae hFW ((hW.const_mul ε).add (hF.const_mul _)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hW.const_mul ε) (hF.const_mul _), integral_const_mul,
    integral_const_mul] at hi
  let C := (∫ x, F x ∂μ) / μ.real S * Real.exp (-(a/2) * t)
  have hC : 0 ≤ C := mul_nonneg
    (div_nonneg (integral_nonneg_of_ae (hnear.mono fun _ hx => hx.1)) hm.le)
    (Real.exp_pos _).le
  have hid : C * (μ.real S * Real.exp (-t * (a/2))) =
      Real.exp (-t * a) * ∫ x, F x ∂μ := by
    unfold C
    have he : Real.exp (-(a/2) * t) * Real.exp (-t * (a/2)) = Real.exp (-t*a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (((∫ x, F x ∂μ) / μ.real S) * μ.real S) *
          (Real.exp (-(a/2) * t) * Real.exp (-t * (a/2))) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (show μ.real S ≠ 0 from hm.ne'), he, mul_comm]
  apply (div_le_iff₀ hg).mpr
  change _ ≤ (ε + C) * _
  rw [add_mul]
  have htail := mul_le_mul_of_nonneg_left hlo hC
  rw [hid] at htail
  linarith only [hi, htail]

/-- Edge concentration for a heat-prepared measure. To apply it to the
two-copy shell, use the energy above the shell edge and the excess of
the fourth power of invariant mass above its value at that edge. -/
theorem tilted_excess_tendsto_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (E F : X → ℝ) (hE : Measurable E) (hF : Integrable F μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hW : ∀ t ≥ 0, Integrable (fun x => Real.exp (-t * E x)) μ)
    (hFW : ∀ t ≥ 0, Integrable (fun x => F x * Real.exp (-t * E x)) μ)
    (hedge : ∀ ε > 0, ∃ a > 0, 0 < μ.real {x | E x ≤ a / 2} ∧
      ∀ᵐ x ∂μ, E x < a → F x ≤ ε) :
    Tendsto (fun t => (∫ x, F x * Real.exp (-t * E x) ∂μ) /
      (∫ x, Real.exp (-t * E x) ∂μ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, hm, hnear⟩ := hedge (ε/2) (half_pos hε)
  let C := (∫ x, F x ∂μ) / μ.real {x | E x ≤ a / 2}
  have hdec : Tendsto (fun t : ℝ => C * Real.exp (-(a/2) * t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (half_pos ha)).mpr tendsto_id)
    simpa [Function.comp_def, neg_mul] using h.const_mul C
  filter_upwards [eventually_ge_atTop (0 : ℝ), hdec.eventually_lt_const (half_pos hε)]
    with t ht hsmall
  have hbound := tilted_excess_le μ E F hE ht (half_pos hε).le hF (hW t ht)
    (hFW t ht) (hn.and hnear) hm
  have hpos : 0 ≤ (∫ x, F x * Real.exp (-t * E x) ∂μ) /
      (∫ x, Real.exp (-t * E x) ∂μ) := div_nonneg
    (integral_nonneg_of_ae (hn.mono fun x hx => mul_nonneg hx (Real.exp_pos _).le))
    (integral_nonneg fun _ => (Real.exp_pos _).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  change C * _ < ε/2 at hsmall
  change _ ≤ ε/2 + C * _ at hbound
  linarith

private theorem cubic_tail_kernel {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (t - s) / t^5) (Set.Ioi s) ∧
      (∫ t in Set.Ioi s, (t - s) / t^5) = 1 / (12*s^3) := by
  have h₄ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs
  have h₅ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hs
  have he : Set.EqOn (fun t : ℝ => t ^ (-4 : ℝ) - s * t ^ (-5 : ℝ))
      (fun t : ℝ => (t - s) / t^5) (Set.Ioi s) := by
    intro t ht
    have htn := (hs.trans ht).ne'
    dsimp
    norm_num [Real.rpow_neg_ofNat]
    field_simp [htn]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ) - s * t ^ (-5 : ℝ))
        (Set.Ioi s) := h₄.sub (h₅.const_mul s)
    exact hi.congr_fun he measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi he,
      integral_sub h₄ (h₅.const_mul s), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs,
      integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hs]
    norm_num [Real.rpow_neg_ofNat]
    field_simp [hs.ne']
    ring

/-- A positive cubic-decaying heat with its Volterra representation has
arbitrarily late clocks at which `t² g''(t) / g(t)` exceeds any
prescribed nonnegative constant below 12. -/
theorem cubic_heat_curvature {g g₂ : ℝ → ℝ} {S K c : ℝ} (hS : 0 < S)
    (hpos : 0 < g S) (hc : 0 ≤ c) (hc12 : c < 12)
    (hdec : ∀ s ≥ S, g s ≤ K / s^3)
    (hint : ∀ s ≥ S, IntegrableOn (fun t => (t-s)*g₂ t) (Set.Ioi s))
    (hvol : ∀ s ≥ S, g s = ∫ t in Set.Ioi s, (t-s)*g₂ t) :
    ∃ t ≥ S, c*g t < t^2*g₂ t := by
  by_contra! hbad
  have improve {D : ℝ} (hb : ∀ s ≥ S, g s ≤ D / s^3) :
      ∀ s ≥ S, g s ≤ (c/12*D) / s^3 := by
    intro s hsS
    have hs := hS.trans_le hsS
    obtain ⟨hi, hv⟩ := cubic_tail_kernel hs
    rw [hvol s hsS]
    calc
      _ ≤ ∫ t in Set.Ioi s, (c*D) * ((t-s)/t^5) := by
        apply setIntegral_mono_on (hint s hsS) (hi.const_mul _) measurableSet_Ioi
        intro t ht
        have ht₀ := hs.trans ht
        have htS := hsS.trans (le_of_lt ht)
        have hle := (hbad t htS).trans (mul_le_mul_of_nonneg_left (hb t htS) hc)
        have h2 : g₂ t ≤ (c*D)/t^5 := by
          have h1 : (t^2*g₂ t)*t^3 ≤ c*D := by
            apply (le_div_iff₀ (pow_pos ht₀ 3)).mp
            simpa only [mul_div_assoc] using hle
          apply (le_div_iff₀ (pow_pos ht₀ 5)).mpr
          linarith only [h1, show (t^2*g₂ t)*t^3 = g₂ t * t^5 by ring]
        calc
          _ ≤ (t-s)*((c*D)/t^5) :=
            mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (le_of_lt ht))
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul, hv]; ring
  have hn (n : ℕ) : ∀ s ≥ S, g s ≤ ((c/12)^n*K) / s^3 := by
    induction n with
    | zero => simpa using hdec
    | succ n ih => simpa [pow_succ, mul_left_comm, mul_assoc, mul_comm] using improve ih
  have hc0 : 0 ≤ c/12 := by positivity
  have hc1 : c/12 < 1 := by linarith
  have hz : Tendsto (fun n : ℕ => ((c/12)^n*K) / S^3) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const K).div_const (S^3)
  exact hpos.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hz
    (Eventually.of_forall fun n => hn n S le_rfl))

end UnifiedTheory.Clay.YangMills.WilsonGuardInnovationComparison
