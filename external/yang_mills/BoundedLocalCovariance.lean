import BoundedKernelTransfer

/- The site-local bounded measurable class is closed under the actual kernel.
This module puts its support and covariance costs in a form usable again
at the next blocking step. No support- or scale-uniform loss is assumed. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalBoundedLocalCovariance
open YM YM.Lattice YM.Wilson YM.RG YM.Cells MeasureTheory Set Filter
open ExternalPushedLaw ExternalLocalKernelNoise ExternalKernelVarianceContraction
open ExternalBoundedKernelTransfer ExternalSeparatedPlaquetteContraction
open scoped Classical

section Statistics
variable {X : Type*} [MeasurableSpace X]

def variance (ν : Measure X) (F : X → ℝ) := ∫ V, (F V-(∫ W, F W ∂ν))^2 ∂ν

def covariance (ν : Measure X) (F H : X → ℝ) :=
  ∫ V, (F V-(∫ W, F W ∂ν))*(H V-(∫ W, H W ∂ν)) ∂ν

theorem variance_nonneg (ν : Measure X) (F : X → ℝ) : 0 ≤ variance ν F :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem covariance_square_le (ν : Measure X) [IsFiniteMeasure ν]
    (F H : X → ℝ) (hF : Envelope F) (hH : Envelope H) :
    (covariance ν F H)^2 ≤ variance ν F*variance ν H :=
  covariance_cauchy_square ν _ _ (envelope_memLp (envelope_center hF _) ν)
    (envelope_memLp (envelope_center hH _) ν)
end Statistics

variable (G : Gauge) {c f : Side}

def readEdges (A : Set (Site c)) : Finset (Edge (Site c)) :=
  Finset.univ.filter (fun e => e.1 ∈ A ∧ e.1+step e.2 ∈ A)

theorem mem_readEdges (A : Set (Site c)) (e : Edge (Site c)) :
    e ∈ readEdges A ↔ e.1 ∈ A ∧ e.1+step e.2 ∈ A := by simp [readEdges]

def extension (A : Set (Site c)) (v : readEdges A → G.El) : Config G c :=
  fun e => if he : e ∈ readEdges A then v ⟨e,he⟩ else 1

theorem extension_measurable (A : Set (Site c)) : Measurable (extension G A) := by
  apply measurable_pi_lambda
  intro e
  by_cases he : e ∈ readEdges A
  · simpa only [extension, dif_pos he] using (measurable_pi_apply (⟨e,he⟩ : readEdges A))
  simpa only [extension, dif_neg he] using (measurable_const : Measurable (fun _ : readEdges A → G.El => (1 : G.El)))

theorem interior_envelope (A : Set (Site c)) (F : Config G c → ℝ)
    (hF : Interior A (fun V => (F V : ℂ))) : Envelope F := by
  refine ⟨?_, hF.cost.choose, fun V => ?_⟩
  · simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.measurable.comp hF.borel
  simpa only [Complex.norm_real] using hF.cost.choose_spec V

theorem local_extension (A : Set (Site c)) (F : Config G c → ℝ)
    (hF : Interior A (fun V => (F V : ℂ))) (V : Config G c) :
    F (extension G A (fun i => V i)) = F V := by
  apply Complex.ofReal_injective
  apply hF.localSites
  intro e h1 h2
  have he : e ∈ readEdges A := (mem_readEdges A e).mpr ⟨h1,h2⟩
  simp only [extension, dif_pos he]

variable (S : StepData c f) (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
local instance : IsFiniteMeasure μ := ⟨by simp⟩

theorem interior_variance_contraction (h : S.patch.Branches S.kernel G) (β : ℝ) (hβ : 0 ≤ β)
    (A : Set (Site c)) (F : Config G c → ℝ) (hF : Interior A (fun V => (F V : ℂ))) :
    variance μ (kernelMean G S β F) ≤
      (1-retention β S.kernel.penalty (readEdges A).card)*variance (pushedLaw G S μ β) F := by
  let L : (readEdges A → G.El) → ℝ := fun v => F (extension G A v)
  have hL : Envelope L := envelope_comp (interior_envelope G A F hF) (extension_measurable G A)
  have hh := ExternalBoundedKernelTransfer.local_variance_contraction G S μ (readEdges A) β hβ h L hL
  have he : (fun V : Config G c => L (fun i => V i)) = F :=
    funext (fun V => local_extension G A F hF V)
  change (∫ U, (kernelMean G S β (fun V => L (fun i => V i)) U -
    (∫ V, L (fun i => V i) ∂pushedLaw G S μ β))^2 ∂μ) ≤ _ at hh
  simp_rw [he] at hh
  have hm : (∫ V, F V ∂pushedLaw G S μ β) = ∫ U, kernelMean G S β F U ∂μ :=
    ExternalBoundedKernelTransfer.pushedLaw_integral G S μ β (S.isKernel h β) F (interior_envelope G A F hF)
  have hpoint (V : Config G c) : L (fun i => V i) = F V := local_extension G A F hF V
  simp_rw [hpoint] at hh
  unfold variance
  rw [← hm]
  exact hh

theorem separated_covariance_transport (h : S.patch.Branches S.kernel G) (β : ℝ)
    (A B : Set (Site c)) (hAB : Disjoint A B) (F H : Config G c → ℝ)
    (hF : Interior A (fun V => (F V : ℂ))) (hH : Interior B (fun V => (H V : ℂ))) :
    covariance (pushedLaw G S μ β) F H = covariance μ (kernelMean G S β F) (kernelMean G S β H) := by
  have hh := ExternalBoundedKernelTransfer.covariance_decomposition G S μ h β F H
    (interior_envelope G A F hF) (interior_envelope G B H hH)
  rw [ExternalBoundedKernelTransfer.kernelMean_separated_product G S h β A B hAB F H hF hH] at hh
  simpa only [covariance, sub_self, integral_zero, add_zero] using hh

theorem separated_covariance_bound (h : S.patch.Branches S.kernel G) (β : ℝ) (hβ : 0 ≤ β)
    (A B : Set (Site c)) (hAB : Disjoint A B) (F H : Config G c → ℝ)
    (hF : Interior A (fun V => (F V : ℂ))) (hH : Interior B (fun V => (H V : ℂ))) :
    (covariance (pushedLaw G S μ β) F H)^2 ≤
      ((1-retention β S.kernel.penalty (readEdges A).card)*
        (1-retention β S.kernel.penalty (readEdges B).card))*
      variance (pushedLaw G S μ β) F*variance (pushedLaw G S μ β) H := by
  rw [separated_covariance_transport G S μ h β A B hAB F H hF hH]
  have hc := covariance_square_le μ _ _
    (kernelMean_envelope G S h β F (interior_envelope G A F hF))
    (kernelMean_envelope G S h β H (interior_envelope G B H hH))
  have hf := interior_variance_contraction G S μ h β hβ A F hF
  have hg := interior_variance_contraction G S μ h β hβ B H hH
  have hn : 0 ≤ (1-retention β S.kernel.penalty (readEdges A).card)*variance (pushedLaw G S μ β) F :=
    mul_nonneg (contraction_range β S.kernel.penalty hβ S.kernel.penalty_pos.le _).1 (variance_nonneg _ _)
  exact hc.trans ((mul_le_mul hf hg (variance_nonneg _ _) hn).trans_eq (by ring))

end UnifiedTheory.Clay.YangMills.ExternalBoundedLocalCovariance
