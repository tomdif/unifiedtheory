import KernelConditionalSeparation

/- A normalized covariance bound for endpoint-separated plaquettes after one
actual blocking step. Its coefficient depends on beta and penalty, and does
not improve with separation. No uniform iteration or mass gap is concluded. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalSeparatedPlaquetteContraction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalKernelConditionalSeparation ExternalKernelVarianceContraction
open ExternalPushedLaw ExternalLocalKernelNoise

section CauchySchwarz
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem real_inner_toLp (F H : X → ℝ) (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    inner ℝ (hF.toLp F) (hH.toLp H) = ∫ x, F x*H x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hH.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem covariance_cauchy_square (F H : X → ℝ) (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    (∫ x, F x*H x ∂μ)^2 ≤ (∫ x, F x^2 ∂μ)*(∫ x, H x^2 ∂μ) := by
  let x := hF.toLp F
  let y := hH.toLp H
  have hh := (sq_le_sq₀ (norm_nonneg (inner ℝ x y))
    (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr (norm_inner_le_norm x y)
  rw [Real.norm_eq_abs, sq_abs, mul_pow, ← real_inner_self_eq_norm_sq x, ← real_inner_self_eq_norm_sq y] at hh
  rw [real_inner_toLp μ F H hF hH, real_inner_toLp μ F F hF hF, real_inner_toLp μ H H hH hH] at hh
  simpa only [pow_two] using hh
end CauchySchwarz

variable (G : Gauge) {c f : Side} (S : StepData c f)

omit S in
theorem plaquette_depends (p : Face (Per c)) :
    DependsOn (fun V : Config G c => G.price (faceValue V p)) (faceSupport p : Set (Edge (Site c))) := by
  intro U V h
  change G.price (faceValue U p) = G.price (faceValue V p)
  rw [← faceFunction_lift G p U, ← faceFunction_lift G p V]
  exact congrArg (faceFunction G p) (funext (fun i => h i i.property))

/-- A squared form avoids division by zero variances. When both output
variances are positive it bounds the absolute correlation by
1-exp(-8*beta*penalty), uniformly in ambient volume. -/
theorem separated_plaquette_covariance (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (h : S.patch.Branches S.kernel G) (β : ℝ) (hβ : 0 ≤ β) (p q : Face (Per c))
    (hpq : Disjoint (endpoints (faceSupport p)) (endpoints (faceSupport q))) :
    (∫ V, (G.price (faceValue V p)-(∫ W, G.price (faceValue W p) ∂pushedLaw G S μ β))*
      (G.price (faceValue V q)-(∫ W, G.price (faceValue W q) ∂pushedLaw G S μ β)) ∂pushedLaw G S μ β)^2 ≤
    (1-retention β S.kernel.penalty 4)^2*
      (∫ V, (G.price (faceValue V p)-(∫ W, G.price (faceValue W p) ∂pushedLaw G S μ β))^2 ∂pushedLaw G S μ β)*
      (∫ V, (G.price (faceValue V q)-(∫ W, G.price (faceValue W q) ∂pushedLaw G S μ β))^2 ∂pushedLaw G S μ β) := by
  let F : Config G c → ℝ := fun V => G.price (faceValue V p)
  let H : Config G c → ℝ := fun V => G.price (faceValue V q)
  have hF : Continuous F := by unfold F faceValue; fun_prop
  have hH : Continuous H := by unfold H faceValue; fun_prop
  let ν := pushedLaw G S μ β
  let a := ∫ V, F V ∂ν
  let b := ∫ V, H V ∂ν
  let TF := fun U => kernelMean G S β F U-a
  let TH := fun U => kernelMean G S β H U-b
  have hiF : MemLp TF 2 μ := (kernelMean_memLp G S μ h β F hF).sub (memLp_const a)
  have hiH : MemLp TH 2 μ := (kernelMean_memLp G S μ h β H hH).sub (memLp_const b)
  have he := separated_covariance_transport G S μ (faceSupport p) (faceSupport q) hpq h β F H hF hH
    (plaquette_depends G p) (plaquette_depends G q)
  have ha : a = ∫ U, kernelMean G S β F U ∂μ := pushedLaw_integral G S μ β (S.isKernel h β) F hF
  have hb : b = ∫ U, kernelMean G S β H U ∂μ := pushedLaw_integral G S μ β (S.isKernel h β) H hH
  rw [← ha, ← hb] at he
  have hcs := covariance_cauchy_square μ TF TH hiF hiH
  have hp := plaquette_variance_contraction G S μ β hβ h p
  have hq := plaquette_variance_contraction G S μ β hβ h q
  let vp := ∫ V, (F V-a)^2 ∂ν
  let vq := ∫ V, (H V-b)^2 ∂ν
  let r := 1-retention β S.kernel.penalty 4
  have hpn : 0 ≤ vp := integral_nonneg (fun _ => sq_nonneg _)
  have hr : 0 ≤ r := (contraction_range β S.kernel.penalty hβ S.kernel.penalty_pos.le 4).1
  have hq0 : 0 ≤ ∫ U, TH U^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hp' : (∫ U, TF U^2 ∂μ) ≤ r*vp := hp
  have hq' : (∫ U, TH U^2 ∂μ) ≤ r*vq := hq
  have hm := mul_le_mul hp' hq' hq0 (mul_nonneg hr hpn)
  have hc : (∫ V, (F V-a)*(H V-b) ∂ν) = ∫ U, TF U*TH U ∂μ := he
  change (∫ V, (F V-a)*(H V-b) ∂ν)^2 ≤ r^2*vp*vq
  rw [hc]
  exact hcs.trans (hm.trans_eq (by ring))

end UnifiedTheory.Clay.YangMills.ExternalSeparatedPlaquetteContraction
