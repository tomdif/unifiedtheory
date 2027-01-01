import LocalKernelNoise
import Mathlib.MeasureTheory.Function.L2Space

/- A support-dependent variance contraction for the actual normalized kernel.
The observable may be gauge invariant (for example a plaquette observable).
This is contraction of conditional expectation across one blocking channel;
spatial covariance decay and a physical-time mass gap are not concluded. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalKernelVarianceContraction
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalPushedLaw ExternalLocalKernelNoise

section Centering
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem centered_integral (F : X → ℝ) (hF : Integrable F ν)
    (hF2 : Integrable (fun v => F v^2) ν) (a : ℝ) :
    (∫ v, (F v-a)^2 ∂ν) = (∫ v, F v^2 ∂ν)-2*a*(∫ v, F v ∂ν)+a^2 := by
  simp_rw [sub_sq]
  have hi : Integrable (fun v => F v^2-2*F v*a) ν := hF2.sub ((hF.const_mul 2).mul_const a)
  rw [integral_add hi (integrable_const _),
    integral_sub hF2 ((hF.const_mul 2).mul_const a), integral_mul_const, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  ring

theorem mean_minimizes_square (F : X → ℝ) (hF : Integrable F ν)
    (hF2 : Integrable (fun v => F v^2) ν) (a : ℝ) :
    (∫ v, (F v-(∫ w, F w ∂ν))^2 ∂ν) ≤ ∫ v, (F v-a)^2 ∂ν := by
  rw [centered_integral ν F hF hF2, centered_integral ν F hF hF2]
  nlinarith [sq_nonneg ((∫ w, F w ∂ν)-a)]

theorem centered_product_integral (F H : X → ℝ) (hF : Integrable F ν) (hH : Integrable H ν)
    (hFH : Integrable (fun v => F v*H v) ν) :
    (∫ v, (F v-(∫ w, F w ∂ν))*(H v-(∫ w, H w ∂ν)) ∂ν) =
      (∫ v, F v*H v ∂ν)-(∫ v, F v ∂ν)*(∫ v, H v ∂ν) := by
  let a := ∫ v, F v ∂ν
  let b := ∫ v, H v ∂ν
  have he (v : X) : (F v-a)*(H v-b) = F v*H v-b*F v-a*H v+a*b := by ring
  change (∫ v, (F v-a)*(H v-b) ∂ν) = _
  simp_rw [he]
  have hi1 : Integrable (fun v => F v*H v-b*F v) ν := hFH.sub (hF.const_mul b)
  have hi2 : Integrable (fun v => F v*H v-b*F v-a*H v) ν := hi1.sub (hH.const_mul a)
  rw [integral_add hi2 (integrable_const _), integral_sub hi1 (hH.const_mul a),
    integral_sub hFH (hF.const_mul b), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  dsimp [a,b]
  ring
end Centering

variable (G : Gauge) {c f : Side} (S : StepData c f)
local instance : IsFiniteMeasure (prior G c) := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts (prior G c) := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite (prior G c) := by infer_instance
local instance (A : Finset (Edge (Site c))) : IsFiniteMeasure (productPrior G A) := ⟨by simp⟩
local instance (A : Finset (Edge (Site c))) : IsFiniteMeasureOnCompacts (productPrior G A) :=
  ⟨fun {_} _ => measure_lt_top _ _⟩

def kernelMean (β : ℝ) (F : Config G c → ℝ) (U : Config G f) : ℝ :=
  ∫ V, S.density β U V*F V ∂prior G c

theorem kernelMean_centered (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Continuous F) (U : Config G f) (a : ℝ) :
    kernelMean G S β (fun V => (F V-a)^2) U =
      kernelMean G S β (fun V => F V^2) U-2*a*kernelMean G S β F U+a^2 := by
  have h0 := S.density_integrable (G := G) β U
  have h1 := density_observable_integrable G S β U F hF
  have h2 := density_observable_integrable G S β U (fun V => F V^2) (hF.pow 2)
  have he (V : Config G c) : S.density β U V*(F V-a)^2 =
      S.density β U V*F V^2 - (2*a)*(S.density β U V*F V) + a^2*S.density β U V := by ring
  unfold kernelMean
  simp_rw [he]
  have hi : Integrable (fun V => S.density β U V*F V^2-(2*a)*(S.density β U V*F V)) (prior G c) :=
    h2.sub (h1.const_mul (2*a))
  rw [integral_add hi (h0.const_mul (a^2)),
    integral_sub h2 (h1.const_mul (2*a)), integral_const_mul, integral_const_mul,
    S.density_total h, mul_one]

theorem kernelMean_stronglyMeasurable (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Continuous F) : StronglyMeasurable (kernelMean G S β F) := by
  have hm := (S.density_meas h β).mul (hF.measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'

theorem kernelMean_bound (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ V, ‖F V‖ ≤ C) (U : Config G f) :
    ‖kernelMean G S β F U‖ ≤ C := by
  have hi := density_observable_integrable G S β U F hF
  calc
    _ ≤ ∫ V, ‖S.density β U V*F V‖ ∂prior G c := norm_integral_le_integral_norm _
    _ ≤ ∫ V, C*S.density β U V ∂prior G c := by
      apply integral_mono hi.norm ((S.density_integrable β U).const_mul C)
      intro V
      change ‖S.density β U V*F V‖ ≤ C*S.density β U V
      rw [norm_mul, Real.norm_of_nonneg (S.density_positive β U V)]
      exact (mul_le_mul_of_nonneg_left (hC V) (S.density_positive β U V)).trans_eq (mul_comm _ _)
    _ = C := by rw [integral_const_mul, S.density_total h, mul_one]

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩
local instance : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite μ := by infer_instance

theorem kernelMean_memLp (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Continuous F) : MemLp (kernelMean G S β F) 2 μ := by
  obtain ⟨C,hC⟩ := (isCompact_range hF.norm).bddAbove
  exact MemLp.of_bound (kernelMean_stronglyMeasurable G S h β F hF).aestronglyMeasurable C
    (Eventually.of_forall (kernelMean_bound G S h β F hF C (fun V => hC ⟨V,rfl⟩)))

theorem kernelMean_integrable (h : S.patch.Branches S.kernel G) (β : ℝ)
    (F : Config G c → ℝ) (hF : Continuous F) : Integrable (kernelMean G S β F) μ :=
  (kernelMean_memLp G S μ h β F hF).integrable (by norm_num)

omit μ [IsProbabilityMeasure μ] in
theorem localMean_compare (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Continuous F)
    (hF0 : ∀ v, 0 ≤ F v) (U W : Config G f) :
    retention β S.kernel.penalty A.card*kernelMean G S β (fun V => F (fun i => V i)) W ≤
      kernelMean G S β (fun V => F (fun i => V i)) U := by
  unfold kernelMean
  rw [density_restrict G S A β W F hF, density_restrict G S A β U F hF, ← integral_const_mul]
  have hi (X : Config G f) : Integrable (fun v => localDensity G S A β X v*F v) (productPrior G A) :=
    ((localDensity_continuous G S A β X).mul hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply integral_mono ((hi W).const_mul _) (hi U)
  intro v
  have hh := mul_le_mul_of_nonneg_right (localDensity_compare G S A β hβ h U W v) (hF0 v)
  simpa only [mul_assoc] using hh

theorem local_centered_comparison (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Continuous F)
    (U : Config G f) (a : ℝ) :
    retention β S.kernel.penalty A.card*
      (∫ V, (F (fun i => V i)-a)^2 ∂pushedLaw G S μ β) ≤
      kernelMean G S β (fun V => (F (fun i => V i)-a)^2) U := by
  have hLc : Continuous (fun V : Config G c => (F (fun i : A => V i)-a)^2) := by fun_prop
  rw [pushedLaw_integral G S μ β (S.isKernel h β) _ hLc]
  have hh := integral_mono
    ((kernelMean_integrable G S μ h β _ hLc).const_mul (retention β S.kernel.penalty A.card))
    (integrable_const (kernelMean G S β (fun V => (F (fun i => V i)-a)^2) U))
    (fun W => localMean_compare G S A β hβ h (fun v => (F v-a)^2) (by fun_prop)
      (fun v => sq_nonneg _) U W)
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at hh
  exact hh

/-- Strict variance contraction on each fixed finite support. The two sides
use their own actual input/output measures and their actual common mean.
The coefficient deteriorates as beta, penalty, or support size grows. -/
theorem local_variance_contraction (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (F : (A → G.El) → ℝ) (hF : Continuous F) :
    (∫ U, (kernelMean G S β (fun V => F (fun i => V i)) U -
      (∫ V, F (fun i => V i) ∂pushedLaw G S μ β))^2 ∂μ) ≤
      (1-retention β S.kernel.penalty A.card)*
      (∫ V, (F (fun i => V i)-(∫ W, F (fun i => W i) ∂pushedLaw G S μ β))^2 ∂pushedLaw G S μ β) := by
  let L : Config G c → ℝ := fun V => F (fun i => V i)
  have hL : Continuous L := hF.comp (by fun_prop)
  let ν := pushedLaw G S μ β
  letI : IsProbabilityMeasure ν := pushedLaw_probability G S μ β (S.isKernel h β)
  have h1 : Integrable L ν := pushedLaw_continuous_integrable G S μ β (S.isKernel h β) L hL
  have h2 : Integrable (fun V => L V^2) ν :=
    pushedLaw_continuous_integrable G S μ β (S.isKernel h β) _ (hL.pow 2)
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
  have hiS := kernelMean_integrable G S μ h β (fun V => L V^2) (hL.pow 2)
  have hh := integral_mono (integrable_const (η*v)) (hiS.sub hi2) hp
  simp only [Pi.sub_apply] at hh
  rw [integral_const, probReal_univ, one_smul, integral_sub hiS hi2] at hh
  have hm : (∫ V, L V ∂ν) = ∫ U, kernelMean G S β L U ∂μ :=
    pushedLaw_integral G S μ β (S.isKernel h β) L hL
  have hs : (∫ V, L V^2 ∂ν) = ∫ U, kernelMean G S β (fun V => L V^2) U ∂μ :=
    pushedLaw_integral G S μ β (S.isKernel h β) _ (hL.pow 2)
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
    (F H : Config G c → ℝ) (hF : Continuous F) (hH : Continuous H) :
    (∫ V, (F V-(∫ W, F W ∂pushedLaw G S μ β))*(H V-(∫ W, H W ∂pushedLaw G S μ β))
      ∂pushedLaw G S μ β) =
    (∫ U, (kernelMean G S β F U-(∫ W, kernelMean G S β F W ∂μ))*
      (kernelMean G S β H U-(∫ W, kernelMean G S β H W ∂μ)) ∂μ) +
    (∫ U, kernelMean G S β (fun V => F V*H V) U-kernelMean G S β F U*kernelMean G S β H U ∂μ) := by
  let ν := pushedLaw G S μ β
  letI : IsProbabilityMeasure ν := pushedLaw_probability G S μ β (S.isKernel h β)
  have hνF : Integrable F ν := pushedLaw_continuous_integrable G S μ β (S.isKernel h β) F hF
  have hνH : Integrable H ν := pushedLaw_continuous_integrable G S μ β (S.isKernel h β) H hH
  have hνFH : Integrable (fun V => F V*H V) ν :=
    pushedLaw_continuous_integrable G S μ β (S.isKernel h β) _ (hF.mul hH)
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

omit G S μ [IsProbabilityMeasure μ] in
def faceSupport (p : Face (Per c)) : Finset (Edge (Site c)) :=
  {(p.1,p.2.val.1), (p.1+step p.2.val.1,p.2.val.2), (p.1+step p.2.val.2,p.2.val.1), (p.1,p.2.val.2)}

omit G S μ [IsProbabilityMeasure μ] in
theorem faceSupport_card (p : Face (Per c)) : (faceSupport p).card ≤ 4 := by
  unfold faceSupport
  exact (Finset.card_insert_le _ _).trans (by
    have h1 := Finset.card_insert_le (p.1+step p.2.val.1,p.2.val.2)
      {(p.1+step p.2.val.2,p.2.val.1), (p.1,p.2.val.2)}
    have h2 := Finset.card_insert_le (p.1+step p.2.val.2,p.2.val.1) {(p.1,p.2.val.2)}
    simp only [Finset.card_singleton] at h2
    omega)

def faceFunction (p : Face (Per c)) (v : faceSupport p → G.El) : ℝ :=
  G.price (v ⟨(p.1,p.2.val.1),by simp [faceSupport]⟩ *
    v ⟨(p.1+step p.2.val.1,p.2.val.2),by simp [faceSupport]⟩ *
    (v ⟨(p.1+step p.2.val.2,p.2.val.1),by simp [faceSupport]⟩)⁻¹ *
    (v ⟨(p.1,p.2.val.2),by simp [faceSupport]⟩)⁻¹)

omit S μ [IsProbabilityMeasure μ] in
theorem faceFunction_lift (p : Face (Per c)) (V : Config G c) :
    faceFunction G p (fun i => V i) = G.price (faceValue V p) := by
  rw [ExternalCoarsePlaquetteGeometry.face_product]
  rfl

/-- A gauge-invariant plaquette observable has a common four-link bound,
independent of total lattice volume, including repeated edges on small tori. -/
theorem plaquette_variance_contraction (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (p : Face (Per c)) :
    (∫ U, (kernelMean G S β (fun V => G.price (faceValue V p)) U -
      (∫ V, G.price (faceValue V p) ∂pushedLaw G S μ β))^2 ∂μ) ≤
      (1-retention β S.kernel.penalty 4)*
      (∫ V, (G.price (faceValue V p)-(∫ W, G.price (faceValue W p) ∂pushedLaw G S μ β))^2 ∂pushedLaw G S μ β) := by
  have hc : Continuous (faceFunction G p) := by unfold faceFunction; fun_prop
  have hh := local_variance_contraction G S μ (faceSupport p) β hβ h (faceFunction G p) hc
  simp_rw [faceFunction_lift] at hh
  have he := retention_antitone β S.kernel.penalty hβ S.kernel.penalty_pos.le (faceSupport_card p)
  have hn : 0 ≤ ∫ V, (G.price (faceValue V p)-(∫ W, G.price (faceValue W p) ∂pushedLaw G S μ β))^2
      ∂pushedLaw G S μ β := integral_nonneg (fun V => sq_nonneg _)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

end UnifiedTheory.Clay.YangMills.ExternalKernelVarianceContraction
