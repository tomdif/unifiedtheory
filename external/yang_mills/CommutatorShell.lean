/-
Derived from YM/EveryPhase/Light.lean, theorem annulus, in OpenAI's October
2026 Yang--Mills source distribution, upstream revision
55ba9fc36293b3f4d52c6b1f813169a0be76ee98. Apache-2.0; see LICENSE.upstream and
NOTICE.upstream. Modified here: replace the support-volume times sup-norm
estimate by the actual spatial L1 norm of the averaged commutator.
-/
import Infrared
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalInfrared
open Function Filter Set YM YM.Spec YM.Boundary YM.Next.BOUNDARY YM.Spectral
open YM.Mink Probe MeasureTheory Measure YM.EveryPhase Metric
open scoped Topology NNReal ENNReal InnerProductSpace ComplexConjugate Interval

/-- Fourier bump cost after keeping the true spatial L1 commutator norm. -/
def l1Fee (M : ℝ) := M * (2^3 * volume.real (closedBall (0 : YM.Space3) 1))

variable {μ ν : Measure YM.E4} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
local notation "A" => (fun p => charFun μ p - charFun ν (-p))

/-- Locality and the finite spectral measures already give integrability;
no quantitative mass-gap input is used here. -/
theorem averaged_integrable_of_localized
    (hc : ∀ᵐ p ∂μ, p ∈ cone) (hd : ∀ᵐ p ∂ν, p ∈ cone) (R : ℝ)
    (hR : ∀ x : Space3, R < ‖x‖ → averaged A x = 0) :
    Integrable (averaged A) := by
  have hμ : ∀ᵐ p ∂μ, 0 ≤ p timeAxis := hc.mono fun _ hp => ((cone_self _).mp hp).1
  have hν : ∀ᵐ p ∂ν, 0 ≤ p timeAxis := hd.mono fun _ hp => ((cone_self _).mp hp).1
  have hm : AEStronglyMeasurable (averaged A) := by
    have he : averaged A = fun x => charFun ((weighted μ).map spatial) x +
        charFun ((weighted ν).map (fun p => -spatial p)) x :=
      funext fun x => two_average μ ν x hμ hν
    rw [he]
    exact stronglyMeasurable_charFun.aestronglyMeasurable.add
      stronglyMeasurable_charFun.aestronglyMeasurable
  have hi : IntegrableOn (averaged A) (closedBall (0 : Space3) R) := by
    haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : Space3) R)) :=
      isFiniteMeasure_restrict.mpr ((isCompact_closedBall _ _).measure_lt_top (μ := volume)).ne
    exact (integrable_const (μ.real univ + ν.real univ)).mono' hm.restrict
      (ae_of_all _ fun x => averaged_bound μ ν _ le_rfl x)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx =>
    hR x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)

theorem annulus_of_l1 {M : ℝ} (hc : ∀ᵐ p ∂μ, p ∈ cone) (hd : ∀ᵐ p ∂ν, p∈cone)
    (hA : Integrable (averaged A)) (hM : (∫ x, ‖averaged A x‖) ≤ M)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    μ.real (ringE u) ≤ l1Fee M * (Probe.pref Space3)⁻¹ * (2*Real.pi) * u^2 := by
  have he := hu.1
  let B : ContDiffBump (0:Space3) := ⟨u,2*u,he,by linarith⟩
  let f : Probe Space3 := (B.hasCompactSupport.comp_left (show Complex.ofReal 0=0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp B.contDiff)
  -- Uniform pointwise bound in position space, exploiting spatial dimension three
  let K := volume.real (closedBall (0:Space3) (2*u))
  haveI : ∀ u : ℝ, IsFiniteMeasure (volume.restrict (closedBall (0:Space3) u)) := fun u =>
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall _ _).measure_lt_top (μ:=volume)).ne
  have hx (x : Space3) : ‖hat f x‖ ≤ K := by
    rw [hat_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=closedBall 0 (2*u))]; swap
    · intro p hp; change _ * (↑(B p):ℂ)=0
      have HH : p ∉ tsupport B := by rw [B.tsupport_eq]; exact hp
      simp [image_eq_zero_of_notMem_tsupport HH]
    have hB p : ‖plane p (-x) * f p‖ ≤ 1 := by
      rw [norm_mul,plane_norm,one_mul]
      change ‖Complex.ofReal (B p)‖ ≤ (1:ℝ)
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg B.nonneg] using (B.le_one (x:=p))
    exact le_trans (norm_integral_le_of_norm_le (μ:=volume.restrict (closedBall 0 (2*u)))
      (integrable_const 1) (ae_of_all _ hB)) (by simp [K])
  have hI : ‖∫ x, averaged A x * hat f x‖ ≤ l1Fee M * u^3 := by
    calc
      _ ≤ ∫ x, ‖averaged A x * hat f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖averaged A x‖ * K :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          (hA.norm.mul_const K) (ae_of_all _ fun x => by
            dsimp only
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hx x) (norm_nonneg _))
      _ = (∫ x, ‖averaged A x‖) * K := integral_mul_const K _
      _ ≤ M * K := mul_le_mul_of_nonneg_right hM measureReal_nonneg
      _ = _ := by
        dsimp only [l1Fee, K]
        rw [Measure.addHaar_real_closedBall' volume _ (show 0 ≤ (2*u : ℝ) by positivity),
          show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin]
        ring
  have hμ : ∀ᵐ p ∂μ, 0 ≤ p timeAxis := hc.mono fun _ hp => ((cone_self _).mp hp).1
  have hν : ∀ᵐ p ∂ν, 0 ≤ p timeAxis := hd.mono fun _ hp => ((cone_self _).mp hp).1
  let U := (weighted μ).map spatial
  let V := (weighted ν).map fun p => -spatial p
  let r : ℝ := ∫ x, B x ∂U
  let s : ℝ := ∫ x, B x ∂V
  have hr : 0 ≤ r := integral_nonneg fun _ => B.nonneg
  have hs : 0 ≤ s := integral_nonneg fun _ => B.nonneg
  have hP := Probe.prepos (V:=Space3)
  have hh : (Probe.pref Space3) * r ≤ l1Fee M * u^3 := by
    have hw : (∫ x, averaged A x * hat f x) = ↑((Probe.pref Space3)*(r+s)) := by
      simp_rw [fun x => two_average μ ν x hμ hν,add_mul]
      rw [integral_add (char_int U f) (char_int V f), wave_integral, wave_integral]
      change (pref Space3) • (∫ x, (↑(B x):ℂ) ∂U) + (pref Space3) • (∫ x,(↑(B x):ℂ) ∂V) = _
      rw [integral_complex_ofReal,integral_complex_ofReal]; simp only [Complex.real_smul]
      dsimp only [r,s]; push_cast; ring
    rw [hw, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hI
    exact le_trans (by gcongr; simp [hs]) hI
  have hi : r = ∫ p : E4, (up p:ℝ) * B (spatial p) ∂μ := by
    unfold r U; rw [integral_map rest_cont.measurable.aemeasurable B.continuous.aestronglyMeasurable,
      weighted, integral_withDensity_eq_integral_smul up_measurable]; rfl
  rw [hi] at hh
  let g := fun p : E4 => (up p:ℝ) * B (spatial p)
  have hn (p) : 0 ≤ g p := mul_nonneg (by simp) B.nonneg
  have hb : Integrable g μ := by
    apply (integrable_const 1).mono'
    · exact up_measurable.coe_nnreal_real.aestronglyMeasurable.mul
        (B.continuous.comp rest_cont).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact mul_le_one₀ (up_limit _) B.nonneg B.le_one
  let v : ℝ := u/(2 * Real.pi)
  have hm : μ.real (ringE u)*v ≤ ∫ p, g p ∂μ := by
    have hV : (∫ p in ringE u, v ∂μ) = μ.real (ringE u)*v := by simp
    rw [← hV]; apply le_trans _ (setIntegral_le_integral (s:=ringE u) hb (ae_of_all _ hn))
    apply integral_mono_ae (integrable_const _) hb.integrableOn
    filter_upwards [ae_restrict_mem (μ:=μ) (measurable_ring u),ae_restrict_of_ae hc]
      with p hp hc
    obtain ⟨hT,hU⟩ := hp
    have hK : 0 ≤ time p := le_trans (by positivity : 0≤u/2) hT.le
    have hs : spatial p ∈ closedBall (0:Space3) u := mem_closedBall.mpr
      (by simpa using (le_trans hc hU))
    dsimp only [g,up]; rw [B.one_of_mem_closedBall hs,mul_one,Real.coe_toNNReal _ (pulse_positive hK)]
    apply le_trans _ (pulse_lower ⟨hK,hU.trans hu.2⟩); unfold v; rw [← div_div]; gcongr
  let c : ℝ := μ.real (ringE u)
  have hC : pref Space3*(c*v) ≤ _ := (mul_le_mul_of_nonneg_left hm hP.le).trans hh
  change c ≤ _
  apply (mul_le_mul_iff_of_pos_right (show 0<v by unfold v; positivity)).mp
  apply (mul_le_mul_iff_of_pos_left hP).mp
  apply hC.trans_eq
  unfold v; field_simp

/-- A polynomial low-energy estimate with no explicit localization-radius or
adjoint-norm factor. Its input is a bound on the actual averaged commutator. -/
theorem low_energy_of_l1 (M : ℝ) (hM0 : 0 ≤ M)
    (hc : ∀ᵐ p ∂μ, p ∈ cone) (hd : ∀ᵐ p ∂ν, p ∈ cone)
    (hA : Integrable (averaged A)) (hM : (∫ x, ‖averaged A x‖) ≤ M)
    (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    μ.real (lowE u) ≤ (2 * (l1Fee M * (Probe.pref YM.Space3)⁻¹ *
      (2 * Real.pi))) * u ^ 2 := by
  apply YM.EveryPhase.dyadic μ (l1Fee M * (Probe.pref YM.Space3)⁻¹ * (2 * Real.pi)) ?_ ?_ u hu
  · unfold l1Fee
    have hp := Probe.prepos (V := YM.Space3)
    positivity
  · intro v hv
    exact annulus_of_l1 hc hd hA hM hv

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}
  {f : YM.Extraction.Order} {F : YM.Spec.Final C f S} (L : YM.EveryPhase.Almanac F)

/-- Here `finite` means that every test function in the polynomial has compact
spacetime support. It is stronger than merely being a finite list of words. -/
theorem finite_commutator_integrable (i : F.α.space.X) (w : SumOfWords S)
    (hw : finite w) : Integrable (averaged (delta (L.actors i) w)) := by
  obtain ⟨R, hR⟩ := YM.EveryPhase.late L w hw
  have hr := hR i
  unfold delta at hr ⊢
  rw [L.letters] at hr ⊢
  exact averaged_integrable_of_localized (YM.EveryPhase.cave (L.cores i) _)
    (YM.EveryPhase.cave (L.cores i) _) R hr

/-- Apply the improved estimate to the actual reconstructed phase. All
observable dependence is retained in the integral of its commutator. -/
theorem commutator_light_bound (i : F.α.space.X) (w : SumOfWords S)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hA : Integrable (averaged (delta (L.actors i) w)))
    (hM : (∫ x, ‖averaged (delta (L.actors i) w) x‖) ≤ M)
    (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (νletter L i w).real (lowE u) ≤
      (2 * (l1Fee M * (Probe.pref YM.Space3)⁻¹ * (2 * Real.pi))) * u ^ 2 := by
  apply low_energy_of_l1 (ν := νletter L i (reverseP F.action.J w)) M hM0
    (YM.EveryPhase.cave (L.cores i) _) (YM.EveryPhase.cave (L.cores i) _)
    ?_ ?_ u hu
  · unfold YM.EveryPhase.delta at hA
    rw [L.letters] at hA
    exact hA
  · unfold YM.EveryPhase.delta at hM
    rw [L.letters] at hM
    exact hM

/-- The improved shell estimate is unconditional for compactly supported word
polynomials in the constructed phase. Uniform control of its right-hand side
over normalized low-energy approximants remains open. -/
theorem finite_commutator_light_bound (i : F.α.space.X) (w : SumOfWords S)
    (hw : finite w) (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (νletter L i w).real (lowE u) ≤
      (2 * (l1Fee (∫ x, ‖averaged (delta (L.actors i) w) x‖) *
        (Probe.pref YM.Space3)⁻¹ * (2 * Real.pi))) * u ^ 2 :=
  commutator_light_bound L i w _ (integral_nonneg fun _ => norm_nonneg _)
    (finite_commutator_integrable L i w hw) le_rfl u hu

/-- The remaining dynamical estimate can be sought only for approximants of
soft states. It need not hold for arbitrary badly conditioned observables. -/
def CommutatorLocalization (i : F.α.space.X) (ε : ℝ) : Prop :=
  ∀ x : (L.actors i).operators.H, (L.actors i).momentum.region (lowE ε) x = x →
    ∃ w : SumOfWords S,
      Integrable (averaged (delta (L.actors i) w)) ∧
      ‖x - stands (L.actors i).operators w‖ ≤ (1 / 4 : ℝ) * ‖x‖ ∧
      (2 * (l1Fee (∫ y, ‖averaged (delta (L.actors i) w) y‖) *
        (Probe.pref YM.Space3)⁻¹ * (2 * Real.pi))) * ε ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2

/-- A sufficient gap criterion directly for the constructed phase's PVM.
CommutatorLocalization is an explicit unproved analytic input. -/
theorem no_low_energy_of_commutator_localization (i : F.α.space.X) (ε : ℝ)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hloc : CommutatorLocalization L i ε) :
    (L.actors i).momentum.region (lowE ε) = 0 := by
  let P := (L.actors i).momentum.region (lowE ε)
  change P = 0
  ext y
  have hid x : P (P x) = P x := (L.actors i).momentum.idempotent (measurable_low ε) x
  obtain ⟨w, hA, ha, hb⟩ := hloc (P y) (hid y)
  let v := stands (L.actors i).operators w
  have hs := commutator_light_bound L i w _ (integral_nonneg fun _ => norm_nonneg _)
    hA le_rfl ε hε
  rw [νletter, (L.actors i).momentum.same (measurable_low ε)] at hs
  have hv : ‖P v‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖P y‖ ^ 2 := hs.trans hb
  have he : P y = P (P y - v) + P v := by rw [map_sub, hid, sub_add_cancel]
  have ht : ‖P y‖ ≤ (1 / 4 : ℝ) * ‖P y‖ + ‖P v‖ := by
    calc
      _ = ‖P (P y - v) + P v‖ := congrArg norm he
      _ ≤ ‖P (P y - v)‖ + ‖P v‖ := norm_add_le _ _
      _ ≤ ‖P y - v‖ + ‖P v‖ := add_le_add (low_projection_norm_le L i ε _) le_rfl
      _ ≤ _ := add_le_add ha le_rfl
  have hn : ‖P v‖ ≤ (1 / 2 : ℝ) * ‖P y‖ := by
    nlinarith [norm_nonneg (P v), norm_nonneg (P y)]
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (P y)]

end UnifiedTheory.Clay.YangMills.ExternalInfrared
