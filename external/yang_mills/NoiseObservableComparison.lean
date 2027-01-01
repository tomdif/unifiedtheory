import QuadraticNoiseComparison

/- Convert the quadratic noise comparison into a variance-weighted bound
for bounded measurable observables, retaining the reference law explicitly.
This is not yet an input-law covariance contraction. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalNoiseObservableComparison
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalQuadraticNoiseComparison ExternalLocalKernelNoise ExternalBoundedKernelTransfer
open ExternalProductNoiseSeparation ExternalSeparatedPlaquetteContraction

section DensityComparison
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem continuous_envelope (F : X → ℝ) (hF : Continuous F) : Envelope F := by
  obtain ⟨C,hC⟩ := (isCompact_range hF.norm).bddAbove
  exact ⟨hF.measurable,C,fun x => hC ⟨x,rfl⟩⟩

theorem density_expectation_comparison (μ : Measure X) [IsFiniteMeasure μ]
    (p r : X → ℝ) (hp : Continuous p) (hr : Continuous r) (hr0 : ∀ x, 0 < r x)
    (hpm : (∫ x, p x ∂μ)=1) (hrm : (∫ x, r x ∂μ)=1)
    (F : X → ℝ) (hF : Envelope F) (a : ℝ) :
    ((∫ x, p x*F x ∂μ)-(∫ x, r x*F x ∂μ))^2 ≤
      (∫ x, (p x-r x)^2/r x ∂μ)*(∫ x, r x*(F x-a)^2 ∂μ) := by
  let f : X → ℝ := fun x => (p x-r x)/Real.sqrt (r x)
  let g : X → ℝ := fun x => Real.sqrt (r x)*(F x-a)
  have hf : Envelope f := continuous_envelope f
    ((hp.sub hr).div (Real.continuous_sqrt.comp hr) (fun x => (Real.sqrt_pos.mpr (hr0 x)).ne'))
  have hg : Envelope g := (continuous_envelope _ (Real.continuous_sqrt.comp hr)).mul (envelope_center hF a)
  have hcs := covariance_cauchy_square μ f g (envelope_memLp hf μ) (envelope_memLp hg μ)
  have he (x : X) : f x*g x = p x*F x-r x*F x-a*p x+a*r x := by
    dsimp [f,g]
    field_simp [(Real.sqrt_pos.mpr (hr0 x)).ne']
    ring
  have hpf : Integrable (fun x => p x*F x) μ := ((continuous_envelope p hp).mul hF).integrable μ
  have hrf : Integrable (fun x => r x*F x) μ := ((continuous_envelope r hr).mul hF).integrable μ
  have hpi := (continuous_envelope p hp).integrable μ
  have hri := (continuous_envelope r hr).integrable μ
  have hsub : Integrable (fun x => p x*F x-r x*F x) μ := hpf.sub hrf
  have hsub2 : Integrable (fun x => p x*F x-r x*F x-a*p x) μ := hsub.sub (hpi.const_mul a)
  have hmean : (∫ x, f x*g x ∂μ) = (∫ x, p x*F x ∂μ)-(∫ x, r x*F x ∂μ) := by
    simp_rw [he]
    rw [integral_add hsub2 (hri.const_mul a), integral_sub hsub (hpi.const_mul a), integral_sub hpf hrf,
      integral_const_mul, integral_const_mul, hpm, hrm]
    ring
  have hf2 (x : X) : f x^2 = (p x-r x)^2/r x := by
    dsimp [f]
    rw [div_pow, Real.sq_sqrt (hr0 x).le]
  have hg2 (x : X) : g x^2 = r x*(F x-a)^2 := by
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hr0 x).le]
  rw [hmean] at hcs
  simpa only [hf2,hg2] using hcs
end DensityComparison

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩

theorem noiseMean_difference_bound {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 ≤ β)
    (Q R : ι → G.El) (F : (ι → G.El) → ℝ) (hF : Envelope F) (a : ℝ) :
    (noiseMean G S β Q F-noiseMean G S β R F)^2 ≤
      (Real.exp ((β*S.kernel.penalty)*shiftEnergy G Q R)-1)*
        (∫ V, productNoise G S β R V*(F V-a)^2 ∂productPrior G ι) := by
  have hh := density_expectation_comparison (productPrior G ι)
    (productNoise G S β Q) (productNoise G S β R)
    (productNoise_right_continuous G S β Q) (productNoise_right_continuous G S β R)
    (productNoise_pos G S β R) (productNoise_mass G S β Q) (productNoise_mass G S β R) F hF a
  exact hh.trans (mul_le_mul_of_nonneg_right (chiSquare_bound G S β hβ Q R)
    (integral_nonneg (fun V => mul_nonneg (productNoise_pos G S β R V).le (sq_nonneg _))))

theorem localMean_difference_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (R : A → G.El)
    (F : (A → G.El) → ℝ) (hF : Envelope F) (a : ℝ) :
    (ExternalKernelVarianceContraction.kernelMean G S β (fun V => F (fun i => V i)) U-
      noiseMean G S β R F)^2 ≤
      ((∑ t, S.likelihood U t*Real.exp ((β*S.kernel.penalty)*shiftEnergy G (fun i : A => S.prediction U t i) R))-1)*
        (∫ v, productNoise G S β R v*(F v-a)^2 ∂productPrior G A) := by
  have hh := density_expectation_comparison (productPrior G A)
    (localDensity G S A β U) (productNoise G S β R)
    (localDensity_continuous G S A β U) (productNoise_right_continuous G S β R)
    (productNoise_pos G S β R) (localDensity_mass G S A β h U) (productNoise_mass G S β R) F hF a
  have hb := hh.trans (mul_le_mul_of_nonneg_right (localChiSquare_bound G S A β hβ h U R)
    (integral_nonneg (fun v => mul_nonneg (productNoise_pos G S β R v).le (sq_nonneg _))))
  unfold ExternalKernelVarianceContraction.kernelMean
  rw [ExternalBoundedKernelTransfer.density_restrict G S A β U F hF]
  exact hb

end UnifiedTheory.Clay.YangMills.ExternalNoiseObservableComparison
