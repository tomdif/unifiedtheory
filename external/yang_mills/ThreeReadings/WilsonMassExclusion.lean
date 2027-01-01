import WilsonLatticeSpectrum
import YM.Fields.Spectrum

/-!
The same estimate excludes low invariant mass in the joint spectrum of
every Wightman field system attached to the selected phase. One explicit
boost treats both timelike and lightlike momenta.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Analysis YM.Word YM.Extraction YM.Boundary YM.Mink
open Filter MeasureTheory
open scoped NNReal Topology InnerProductSpace

/-- Choose rapidity log(a / (E + |p|)). For zero spatial momentum no
boost is necessary. -/
theorem boost_inside {p : E4} (hc : p ∈ cone) (hp : p ≠ 0)
    {a : ℝ} (ha : 0 < a) (hm : Mink.m p < a^2) :
    ∃ g : Lorentz, Lorentz.act g.dual p ∈ band a := by
  have h := (cone_self _).mp hc
  let b := ‖spatial p‖
  by_cases hb : b = 0
  · have he : 0 < time p := h.1.lt_of_ne (by
      intro hz
      apply hp
      have hs : spatial p = 0 := norm_eq_zero.mp hb
      rw [← position_eta p, hs, ← hz]
      simpa using position_eta (0 : E4))
    refine ⟨Lorentz.dual 1, ?_⟩
    rw [Lorentz.dual_involution, Lorentz.act_one]
    change 0 < time p ∧ time p < a
    change time p ^ 2 - b ^ 2 < a ^ 2 at hm
    exact ⟨he, by nlinarith⟩
  have hb' : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
  let e : Ray := ⟨b⁻¹ • spatial p, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb'), inv_mul_cancel₀ hb]⟩
  have hu : e.along p = b := by
    simp only [e, Ray.along, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two]
    change b⁻¹ * (b*b) = b
    field_simp
  let t := Real.log (a / (time p + b))
  have hd := add_pos_of_nonneg_of_pos h.1 hb'
  have ht : Real.exp t = a / (time p + b) := Real.exp_log (div_pos ha hd)
  refine ⟨(e.boost t).dual, ?_⟩
  rw [Lorentz.dual_involution, Ray.boost_at]
  have hv : time (e.shift t p) * (2 * a) = a^2 + Mink.m p := by
    rw [Ray.newClock, hu, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, ht]
    change _ = a^2 + (time p ^ 2 - b ^ 2)
    field_simp
    ring
  change 0 < time (e.shift t p) ∧ time (e.shift t p) < a
  constructor
  · exact pos_of_mul_pos_left (hv.symm ▸ add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) h.2)
      (by positivity : 0 ≤ 2 * a)
  · apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2 * a)
    rw [hv]
    nlinarith

variable {G : YM.Gauge} {L : YM.Register G} {U T : YM.Table L}
    (Y : Chamber T timeAxis) (F : Wightman U) (J : F.operators.H →L[ℂ] Y.H)

/-- Work directly with the translation intertwiner from the attachment.
The PVM specified on the field space is fixed by its characteristic functions. -/
theorem field_measure (hs : F.action.orbit.Spectrum F.momentum) (x : F.operators.H) :
    F.momentum.diagonal x = F.action.μ x := by
  apply Measure.ext_of_charFun
  ext1 b
  exact (hs x b).trans (F.action.orbit.total x b).symm

theorem carried_measure (hJ : F.action.Intervenes (C := Y) J F.operators.vacuum)
    (x : F.operators.H) :
    F.action.μ x = Y.flow.ℚmeasure.diagonal (J x) := by
  apply Measure.ext_of_charFun
  ext1 b
  unfold Action.μ
  rw [F.action.orbit.total, Y.flow.joint, ← ContinuousLinearMap.comp_apply _ J,
    ← hJ.across b]
  exact (LinearIsometry.inner_map_map
    (⟨J.toLinearMap, hJ.scale⟩ : F.operators.H →ₗᵢ[ℂ] Y.H) _ _).symm

theorem mass_support (hJ : F.action.Intervenes (C := Y) J F.operators.vacuum)
    (hs : F.action.orbit.Spectrum F.momentum)
    {a : ℝ} (ha : 0 < a) (hg : Y.flow.ℚmeasure.region (band a) = 0)
    (x : F.operators.H) {p : E4} (hp : p ∈ (F.momentum.diagonal x).support) :
    p ∈ cone ∧ (p = 0 ∨ a^2 ≤ Mink.m p) := by
  rw [field_measure F hs] at hp
  have hc : p ∈ cone := by
    by_contra hn
    have hh := (Measure.mem_support_iff_forall p).mp hp _ (closed_cone.isOpen_compl.mem_nhds hn)
    have hn' := (F.action.orbit.P.null_pair closed_cone.isOpen_compl.measurableSet x).mpr
      (by rw [F.action.spectrum hJ]; rfl)
    exact hh.ne' hn'
  refine ⟨hc, or_iff_not_imp_left.mpr fun hn => ?_⟩
  by_contra! hm
  obtain ⟨g,hg'⟩ := boost_inside hc hn ha hm
  have hb : IsOpen (band a) := by
    have ht : Continuous (fun p : E4 => p timeAxis) := by fun_prop
    exact (isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)
  have hpos := (Measure.mem_support_iff_forall p).mp hp _
    ((hb.preimage (Lorentz.act g.dual).continuous).mem_nhds hg')
  let z := F.action.V (Poincare.motion g) x
  have hz : F.action.μ z (band a) = 0 := by
    rw [carried_measure Y F J hJ, Y.flow.ℚmeasure.null_pair (band_m a), hg]
    rfl
  unfold z at hz
  rw [F.action.placed, Measure.map_apply (Lorentz.act g.dual).continuous.measurable (band_m a)] at hz
  exact hpos.ne' hz

/-- The nonzero joint spectrum is restricted to invariant mass at least a.
The field hypotheses are the spectral identity and the actual translation
intertwiner used by the upstream reconstruction. -/
theorem wilson_mass_exclusion (C : Family G) (f : Extraction.Order)
    {S S' : YM.Table C.book} (V : Chamber S timeAxis)
    (P : Spread V) (R : P.Resolution) (i : R.X) (Y : Chamber S' timeAxis)
    (F : Wightman S) (J : F.operators.H →L[ℂ] Y.H)
    (ho : f.Ordered C S) (hs : S.Smooth) (hom : S.Homogeneous) (hi : R.receives S' i)
    (hJ : F.action.Intervenes (C := Y) J F.operators.vacuum)
    (hF : F.action.orbit.Spectrum F.momentum)
    {a : ℝ} (ha : 0 < a) (ht : Compare C f a) :
    F.momentum.region {p : E4 | p ≠ 0 ∧ Mink.m p < a^2} = 0 := by
  have hg := ordered_spectrum C f V P R i Y ho hs hom hi ha ht
  have hb : MeasurableSet {p : E4 | p ≠ 0 ∧ Mink.m p < a^2} :=
    (measurableSet_singleton (0 : E4)).compl.inter (isOpen_lt cont_m continuous_const).measurableSet
  apply ContinuousLinearMap.ext
  intro x
  apply (F.momentum.null_pair hb x).mp
  apply measure_mono_null _ (Measure.measure_compl_support (μ := F.momentum.diagonal x))
  intro p hp h
  have he := (mass_support Y F J hJ hF ha hg x h).2
  exact hp.2.not_ge (he.resolve_left hp.1)

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
