import SeparatedPlaquetteContraction
import YM.Next.UV_STRESS.Insides

/- Bounded measurable closure, locality, and variance contraction for the
actual blocking kernel. These statements do not identify RG steps with
physical time, or supply a uniform contraction over growing supports. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalBoundedKernelTransfer
open YM YM.Lattice YM.Wilson YM.RG YM.Cells MeasureTheory Set Filter
open ExternalPushedLaw ExternalLocalKernelNoise ExternalKernelVarianceContraction

section Envelopes
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem envelope_comp {F : Y → ℝ} (hF : Envelope F) {g : X → Y} (hg : Measurable g) :
    Envelope (fun x => F (g x)) :=
  ⟨hF.meas.comp hg, hF.cost.choose, fun x => hF.cost.choose_spec (g x)⟩

theorem envelope_square {F : X → ℝ} (hF : Envelope F) : Envelope (fun x => F x^2) := by
  simpa only [sq] using hF.mul hF

theorem envelope_center {F : X → ℝ} (hF : Envelope F) (a : ℝ) : Envelope (fun x => F x-a) := by
  simpa only [sub_eq_add_neg] using hF.add (Envelope.const (-a))

theorem envelope_memLp {F : X → ℝ} (hF : Envelope F) (μ : Measure X) [IsFiniteMeasure μ] :
    MemLp F 2 μ := MemLp.of_bound hF.meas.aestronglyMeasurable hF.cost.choose
      (Eventually.of_forall hF.cost.choose_spec)

theorem envelope_ofReal {F : X → ℝ} (hF : Envelope F) : Envelope (fun x => (F x : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp hF.meas, hF.cost.choose, fun x => ?_⟩
  simpa only [Complex.norm_real] using hF.cost.choose_spec x
end Envelopes

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance (n : Side) : IsFiniteMeasure (prior G n) := ⟨by simp⟩
local instance (n : Side) : IsFiniteMeasureOnCompacts (prior G n) := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance (n : Side) : SigmaFinite (prior G n) := IsFiniteMeasure.toSigmaFinite _
local instance (n : Side) : SFinite (prior G n) := by infer_instance
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasureOnCompacts (productPrior G ι) :=
  ⟨fun {_} _ => measure_lt_top _ _⟩

theorem back_ofReal (β : ℝ) (F : Config G c → ℝ) :
    YM.Next.UVStress.back S β (fun V => (F V : ℂ)) =
      fun U => (kernelMean G S β F U : ℂ) := by
  funext U
  unfold YM.Next.UVStress.back kernelMean
  simp only [Complex.real_smul, ← Complex.ofReal_mul]
  exact integral_ofReal

theorem kernelMean_envelope (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Envelope F) : Envelope (kernelMean G S β F) := by
  have hh := YM.Next.UVStress.pulled S (envelope_ofReal hF) h β
  rw [back_ofReal G S β F] at hh
  refine ⟨?_, hh.cost.choose, fun U => ?_⟩
  · simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.measurable.comp hh.meas
  simpa only [Complex.norm_real] using hh.cost.choose_spec U

theorem density_observable_integrable (β : ℝ) (U : Config G f)
    (F : Config G c → ℝ) (hF : Envelope F) :
    Integrable (fun V => S.density β U V*F V) (prior G c) := by
  have hd : Continuous (fun V : Config G c => S.density β U V) := by
    unfold StepData.density
    apply continuous_finsetSum
    intro t _
    exact ((S.noise_cont β).comp (continuous_const.prodMk continuous_id)).const_mul _
  obtain ⟨C,hC⟩ := (isCompact_range hd.norm).bddAbove
  have hi := (hF.integrable (prior G c)).bdd_smul C hd.aestronglyMeasurable
    (Eventually.of_forall (fun V => hC ⟨V,rfl⟩))
  simpa only [smul_eq_mul, Pi.mul_def] using hi

theorem kernelMean_centered (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Envelope F) (U : Config G f) (a : ℝ) :
    kernelMean G S β (fun V => (F V-a)^2) U =
      kernelMean G S β (fun V => F V^2) U-2*a*kernelMean G S β F U+a^2 := by
  have h0 := S.density_integrable (G := G) β U
  have h1 := density_observable_integrable G S β U F hF
  have h2 := density_observable_integrable G S β U (fun V => F V^2) (envelope_square hF)
  have he (V : Config G c) : S.density β U V*(F V-a)^2 =
      S.density β U V*F V^2 - (2*a)*(S.density β U V*F V) + a^2*S.density β U V := by ring
  unfold kernelMean
  simp_rw [he]
  have hi : Integrable (fun V => S.density β U V*F V^2-(2*a)*(S.density β U V*F V)) (prior G c) :=
    h2.sub (h1.const_mul (2*a))
  rw [integral_add hi (h0.const_mul (a^2)),
    integral_sub h2 (h1.const_mul (2*a)), integral_const_mul, integral_const_mul,
    S.density_total h, mul_one]

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

theorem kernelMean_memLp (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Envelope F) : MemLp (kernelMean G S β F) 2 μ :=
  envelope_memLp (kernelMean_envelope G S h β F hF) μ

theorem kernelMean_integrable (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Envelope F) : Integrable (kernelMean G S β F) μ :=
  (kernelMean_envelope G S h β F hF).integrable μ

theorem joint_observable_integrable (β : ℝ) (h : S.IsKernel β G)
    (F : Config G c → ℝ) (hF : Envelope F) :
    Integrable (fun z : Config G f × Config G c => S.density β z.1 z.2*F z.2) (μ.prod (prior G c)) := by
  obtain ⟨C,hC⟩ := h.bound
  have hi := ((hF.integrable (prior G c)).comp_snd μ).bdd_smul C h.meas.aestronglyMeasurable
    (Eventually.of_forall (fun z => (Real.norm_of_nonneg (h.positive z.1 z.2)).trans_le (hC z.1 z.2)))
  simpa only [smul_eq_mul, Pi.mul_def] using hi

theorem pushedLaw_integral (β : ℝ) (h : S.IsKernel β G) (F : Config G c → ℝ) (hF : Envelope F) :
    (∫ V, F V ∂pushedLaw G S μ β) = ∫ U, ∫ V, S.density β U V*F V ∂prior G c ∂μ := by
  unfold pushedLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (pushedDensity_stronglyMeasurable G S μ β h).measurable.ennreal_ofReal]
  · have he (V : Config G c) : (ENNReal.ofReal (pushedDensity G S μ β V)).toReal • F V =
        ∫ U, S.density β U V*F V ∂μ := by
      rw [ENNReal.toReal_ofReal (pushedDensity_nonneg G S μ β V), smul_eq_mul, integral_mul_const]
      rfl
    simp_rw [he]
    exact (integral_integral_swap (joint_observable_integrable G S μ β h F hF)).symm
  exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

omit μ [IsProbabilityMeasure μ] in
theorem density_restrict (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f)
    (F : (A → G.El) → ℝ) (hF : Envelope F) :
    (∫ V, S.density β U V*F (fun i => V i) ∂prior G c) =
      ∫ v, localDensity G S A β U v*F v ∂productPrior G A := by
  have hLift : Envelope (fun V : Config G c => F (fun i : A => V i)) :=
    envelope_comp hF (by fun_prop)
  have hi {ι : Type} [Fintype ι] (Q : ι → G.El) (J : (ι → G.El) → ℝ) (hJ : Envelope J) :
      Integrable (fun v => productNoise G S β Q v*J v) (productPrior G ι) := by
    have hc : Continuous (fun v => productNoise G S β Q v) := by
      unfold productNoise ExternalWilsonKernelNoise.penaltyDensity StepData.penaltyWeight
      fun_prop
    obtain ⟨C,hC⟩ := (isCompact_range hc.norm).bddAbove
    have hh := (hJ.integrable (productPrior G ι)).bdd_smul C hc.aestronglyMeasurable
      (Eventually.of_forall (fun v => hC ⟨v,rfl⟩))
    simpa only [smul_eq_mul, Pi.mul_def] using hh
  unfold StepData.density localDensity
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _, integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro t _
    rw [integral_const_mul, integral_const_mul]
    simp_rw [noise_eq_productNoise]
    exact congrArg (fun z => S.likelihood U t*z) (productNoise_restrict G S A β (S.prediction U t) F)
  · intro t _
    exact (hi (fun i : A => S.prediction U t i) F hF).const_mul _
  · intro t _
    simpa only [noise_eq_productNoise, productPrior, prior] using
      (hi (S.prediction U t) _ hLift).const_mul (S.likelihood U t)

omit μ [IsProbabilityMeasure μ] in
theorem localDensity_observable_integrable (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f)
    (F : (A → G.El) → ℝ) (hF : Envelope F) :
    Integrable (fun v => localDensity G S A β U v*F v) (productPrior G A) := by
  have hc := localDensity_continuous G S A β U
  obtain ⟨C,hC⟩ := (isCompact_range hc.norm).bddAbove
  have hh := (hF.integrable (productPrior G A)).bdd_smul C hc.aestronglyMeasurable
    (Eventually.of_forall (fun v => hC ⟨v,rfl⟩))
  simpa only [smul_eq_mul, Pi.mul_def] using hh

omit μ [IsProbabilityMeasure μ] in
theorem localMean_compare (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (hF0 : ∀ v, 0 ≤ F v) (U W : Config G f) :
    retention β S.kernel.penalty A.card*kernelMean G S β (fun V => F (fun i => V i)) W ≤
      kernelMean G S β (fun V => F (fun i => V i)) U := by
  unfold kernelMean
  rw [density_restrict G S A β W F hF, density_restrict G S A β U F hF, ← integral_const_mul]
  have hi (X : Config G f) : Integrable (fun v => localDensity G S A β X v*F v) (productPrior G A) :=
    localDensity_observable_integrable G S A β X F hF
  apply integral_mono ((hi W).const_mul _) (hi U)
  intro v
  have hh := mul_le_mul_of_nonneg_right (localDensity_compare G S A β hβ h U W v) (hF0 v)
  simpa only [mul_assoc] using hh

theorem local_centered_comparison (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F)
    (U : Config G f) (a : ℝ) :
    retention β S.kernel.penalty A.card*
      (∫ V, (F (fun i => V i)-a)^2 ∂pushedLaw G S μ β) ≤
      kernelMean G S β (fun V => (F (fun i => V i)-a)^2) U := by
  have hLc : Envelope (fun V : Config G c => (F (fun i : A => V i)-a)^2) :=
    envelope_comp (envelope_square (envelope_center hF a)) (by fun_prop)
  rw [pushedLaw_integral G S μ β (S.isKernel h β) _ hLc]
  have hh := integral_mono
    ((kernelMean_integrable G S μ h β _ hLc).const_mul (retention β S.kernel.penalty A.card))
    (integrable_const (kernelMean G S β (fun V => (F (fun i => V i)-a)^2) U))
    (fun W => localMean_compare G S A β hβ h (fun v => (F v-a)^2) (envelope_square (envelope_center hF a))
      (fun v => sq_nonneg _) U W)
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at hh
  exact hh

/-- Strict variance contraction on each fixed finite support. The two sides
use their own actual input/output measures and their actual common mean.
The coefficient deteriorates as beta, penalty, or support size grows. -/
theorem local_variance_contraction (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Envelope F) :
    (∫ U, (kernelMean G S β (fun V => F (fun i => V i)) U -
      (∫ V, F (fun i => V i) ∂pushedLaw G S μ β))^2 ∂μ) ≤
      (1-retention β S.kernel.penalty A.card)*
      (∫ V, (F (fun i => V i)-(∫ W, F (fun i => W i) ∂pushedLaw G S μ β))^2 ∂pushedLaw G S μ β) := by
  let L : Config G c → ℝ := fun V => F (fun i => V i)
  have hL : Envelope L := envelope_comp hF (by fun_prop)
  let ν := pushedLaw G S μ β
  letI : IsProbabilityMeasure ν := pushedLaw_probability G S μ β (S.isKernel h β)
  have h1 : Integrable L ν := hL.integrable ν
  have h2 : Integrable (fun V => L V^2) ν :=
    (envelope_square hL).integrable ν
  let v := ∫ V, (L V-(∫ W, L W ∂ν))^2 ∂ν
  let η := retention β S.kernel.penalty A.card
  have hp (U : Config G f) : η*v ≤ kernelMean G S β (fun V => L V^2) U-(kernelMean G S β L U)^2 := by
    have hm := mean_minimizes_square ν L h1 h2 (kernelMean G S β L U)
    have hc := local_centered_comparison G S μ A β hβ h F hF U (kernelMean G S β L U)
    have hx := (mul_le_mul_of_nonneg_left hm (retention_pos β S.kernel.penalty A.card).le).trans hc
    rw [kernelMean_centered G S h β L hL] at hx
    change η*v ≤ _ at hx
    nlinarith
  have hi := kernelMean_integrable G S μ h β L hL
  have hi2 := (kernelMean_memLp G S μ h β L hL).integrable_sq
  have hiS := kernelMean_integrable G S μ h β (fun V => L V^2) (envelope_square hL)
  have hh := integral_mono (integrable_const (η*v)) (hiS.sub hi2) hp
  simp only [Pi.sub_apply] at hh
  rw [integral_const, probReal_univ, one_smul, integral_sub hiS hi2] at hh
  have hm : (∫ V, L V ∂ν) = ∫ U, kernelMean G S β L U ∂μ :=
    pushedLaw_integral G S μ β (S.isKernel h β) L hL
  have hs : (∫ V, L V^2 ∂ν) = ∫ U, kernelMean G S β (fun V => L V^2) U ∂μ :=
    pushedLaw_integral G S μ β (S.isKernel h β) _ (envelope_square hL)
  have hv : v = (∫ U, kernelMean G S β (fun V => L V^2) U ∂μ) - (∫ V, L V ∂ν)^2 := by
    dsimp [v]
    rw [centered_integral ν L h1 h2, hs]
    ring
  change (∫ U, (kernelMean G S β L U-(∫ V, L V ∂ν))^2 ∂μ) ≤ (1-η)*v
  rw [centered_integral μ _ hi hi2]
  rw [← hm]
  nlinarith

/-- The residual conditional covariance is retained exactly. Variance
contraction of the conditional means alone does not remove this term. -/
theorem covariance_decomposition (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F H : Config G c → ℝ) (hF : Envelope F) (hH : Envelope H) :
    (∫ V, (F V-(∫ W, F W ∂pushedLaw G S μ β))*(H V-(∫ W, H W ∂pushedLaw G S μ β))
      ∂pushedLaw G S μ β) =
    (∫ U, (kernelMean G S β F U-(∫ W, kernelMean G S β F W ∂μ))*
      (kernelMean G S β H U-(∫ W, kernelMean G S β H W ∂μ)) ∂μ) +
    (∫ U, kernelMean G S β (fun V => F V*H V) U-kernelMean G S β F U*kernelMean G S β H U ∂μ) := by
  let ν := pushedLaw G S μ β
  letI : IsProbabilityMeasure ν := pushedLaw_probability G S μ β (S.isKernel h β)
  have hνF : Integrable F ν := hF.integrable ν
  have hνH : Integrable H ν := hH.integrable ν
  have hνFH : Integrable (fun V => F V*H V) ν :=
    (hF.mul hH).integrable ν
  have hiF := kernelMean_integrable G S μ h β F hF
  have hiH := kernelMean_integrable G S μ h β H hH
  have hiFH : Integrable (fun U => kernelMean G S β F U*kernelMean G S β H U) μ :=
    (kernelMean_memLp G S μ h β F hF).integrable_mul (kernelMean_memLp G S μ h β H hH)
  have hiS := kernelMean_integrable G S μ h β (fun V => F V*H V) (hF.mul hH)
  rw [centered_product_integral ν F H hνF hνH hνFH,
    centered_product_integral μ _ _ hiF hiH hiFH, integral_sub hiS hiFH,
    pushedLaw_integral G S μ β (S.isKernel h β) F hF,
    pushedLaw_integral G S μ β (S.isKernel h β) H hH,
    pushedLaw_integral G S μ β (S.isKernel h β) (fun V => F V*H V) (hF.mul hH)]
  change _ = _ + ((∫ U, kernelMean G S β (fun V => F V*H V) U ∂μ)-_)
  unfold kernelMean
  ring

omit μ [IsProbabilityMeasure μ] in
theorem kernelMean_interior (h : S.patch.Branches S.kernel G) (β : ℝ)
    (A : Set (Site c)) (F : Config G c → ℝ) (hF : Interior A (fun V => (F V : ℂ))) :
    Interior (YM.Next.UVStress.shadow S A) (fun U => (kernelMean G S β F U : ℂ)) := by
  have hh := YM.Next.UVStress.through S h β hF
  rw [back_ofReal G S β F] at hh
  exact hh

omit μ [IsProbabilityMeasure μ] in
theorem kernelMean_separated_product (h : S.patch.Branches S.kernel G) (β : ℝ)
    (A B : Set (Site c)) (hAB : Disjoint A B) (F H : Config G c → ℝ)
    (hF : Interior A (fun V => (F V : ℂ))) (hH : Interior B (fun V => (H V : ℂ))) :
    kernelMean G S β (fun V => F V*H V) = fun U => kernelMean G S β F U*kernelMean G S β H U := by
  have hh := YM.Next.UVStress.back_product S h β hAB hF hH
  have he : (fun V => (F V : ℂ)) * (fun V => (H V : ℂ)) = fun V => ((F V*H V : ℝ) : ℂ) := by
    funext V
    simp only [Pi.mul_apply, Complex.ofReal_mul]
  rw [he, back_ofReal G S β (fun V => F V*H V), back_ofReal G S β F, back_ofReal G S β H] at hh
  funext U
  apply Complex.ofReal_injective
  simpa only [Pi.mul_apply, Complex.ofReal_mul] using congrFun hh U

end UnifiedTheory.Clay.YangMills.ExternalBoundedKernelTransfer
