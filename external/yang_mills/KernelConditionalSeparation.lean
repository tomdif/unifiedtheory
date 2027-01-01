import ProductNoiseSeparation

/- Conditional factorization for the actual blocking kernel. Disjoint sets of
endpoint sites remove shared frame tags. Fine-field correlations are retained
through the conditional means; no independence of the input law is assumed. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalKernelConditionalSeparation
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalFiniteProductSeparation ExternalProductNoiseSeparation ExternalLocalKernelNoise
open ExternalWilsonKernelNoise ExternalPushedLaw ExternalKernelVarianceContraction
open scoped Classical

variable (G : Gauge) {c f : Side} (S : StepData c f)

omit G S in
def endpoints (A : Finset (Edge (Site c))) : Finset (Site c) :=
  A.image Prod.fst ∪ A.image (fun e => e.1+step e.2)

omit G S in
theorem source_mem_endpoints (A : Finset (Edge (Site c))) (e : Edge (Site c)) (he : e ∈ A) :
    e.1 ∈ endpoints A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

omit G S in
theorem target_mem_endpoints (A : Finset (Edge (Site c))) (e : Edge (Site c)) (he : e ∈ A) :
    e.1+step e.2 ∈ endpoints A := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

omit G S in
theorem edges_disjoint_of_endpoints (A B : Finset (Edge (Site c))) (h : Disjoint (endpoints A) (endpoints B)) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Finset.disjoint_left.mp h (source_mem_endpoints A e he) (source_mem_endpoints B e hf)

def siteWeight (U : Config G f) (x : Site c) (t : S.patch.FrameTag) : ℝ :=
  S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) t

def bondWeight (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c)) (b : S.patch.Points) : ℝ :=
  S.patch.predictorMass S.kernel (S.connector U r e) b

theorem siteWeight_mass (h : S.patch.Branches S.kernel G) (U : Config G f) (x : Site c) :
    (∑ t, siteWeight G S U x t) = 1 := S.patch.frameMass_sum h _

theorem bondWeight_mass (U : Config G f) (r : S.SitesChoice) (e : Edge (Site c)) :
    (∑ b, bondWeight G S U r e b) = 1 := S.patch.predictorMass_sum _

theorem connector_site_local (A : Finset (Edge (Site c))) (U : Config G f) (r s : S.SitesChoice)
    (hs : ∀ x ∈ endpoints A, r x = s x) (e : Edge (Site c)) (he : e ∈ A) :
    S.connector U r e = S.connector U s e := by
  funext x
  unfold StepData.connector StepData.frames
  rw [hs e.1 (source_mem_endpoints A e he), hs (e.1+step e.2) (target_mem_endpoints A e he)]

theorem bondWeight_site_local (A : Finset (Edge (Site c))) (U : Config G f) (r s : S.SitesChoice)
    (hs : ∀ x ∈ endpoints A, r x = s x) (e : Edge (Site c)) (he : e ∈ A) :
    bondWeight G S U r e = bondWeight G S U s e := by
  unfold bondWeight
  rw [connector_site_local G S A U r s hs e he]

theorem prediction_local (A : Finset (Edge (Site c))) (U : Config G f) (r s : S.SitesChoice)
    (hs : ∀ x ∈ endpoints A, r x = s x) (b d : S.BondChoice)
    (hb : ∀ e ∈ A, b e = d e) (e : Edge (Site c)) (he : e ∈ A) :
    S.prediction U (r,b) e = S.prediction U (s,d) e := by
  change S.patch.predict S.kernel (S.connector U r e) (b e) =
    S.patch.predict S.kernel (S.connector U s e) (d e)
  rw [connector_site_local G S A U r s hs e he, hb e he]

theorem tagged_noise_bond_local (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f)
    (r : S.SitesChoice) (F : Config G c → ℝ) (hF : DependsOn F (A : Set (Edge (Site c)))) :
    DependsOn (fun b : S.BondChoice => noiseMean G S β (S.prediction U (r,b)) F) (A : Set (Edge (Site c))) := by
  intro b d hb
  apply noiseMean_local G S A β _ _ _ F hF
  intro e he
  exact prediction_local G S A U r r (fun _ _ => rfl) b d hb e he

def bondMean (β : ℝ) (U : Config G f) (r : S.SitesChoice) (F : Config G c → ℝ) : ℝ :=
  productMean (bondWeight G S U r) (fun b => noiseMean G S β (S.prediction U (r,b)) F)

theorem bondMean_site_local (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f)
    (F : Config G c → ℝ) (hF : DependsOn F (A : Set (Edge (Site c)))) :
    DependsOn (fun r : S.SitesChoice => bondMean G S β U r F) (endpoints A : Set (Site c)) := by
  intro r s hs
  unfold bondMean
  calc
    _ = productMean (bondWeight G S U s) (fun b => noiseMean G S β (S.prediction U (r,b)) F) :=
      productMean_local_weights A (bondWeight G S U r) (bondWeight G S U s)
        (bondWeight_mass G S U r) (bondWeight_mass G S U s)
        (bondWeight_site_local G S A U r s hs)
        (fun b : S.BondChoice => noiseMean G S β (S.prediction U (r,b)) F)
        (tagged_noise_bond_local G S A β U r F hF)
    _ = _ := by
      apply congrArg (productMean (bondWeight G S U s))
      funext b
      apply noiseMean_local G S A β _ _ _ F hF
      intro e he
      exact prediction_local G S A U r s hs b b (fun _ _ => rfl) e he

theorem bondMean_product (A B : Finset (Edge (Site c))) (hAB : Disjoint A B) (β : ℝ)
    (U : Config G f) (r : S.SitesChoice) (F H : Config G c → ℝ)
    (hF : DependsOn F (A : Set (Edge (Site c)))) (hH : DependsOn H (B : Set (Edge (Site c)))) :
    bondMean G S β U r (fun V => F V*H V) = bondMean G S β U r F*bondMean G S β U r H := by
  unfold bondMean
  simp_rw [noiseMean_independent G S A B hAB β _ F H hF hH]
  exact productMean_independent A B hAB (bondWeight G S U r) (bondWeight_mass G S U r) _ _
    (tagged_noise_bond_local G S A β U r F hF) (tagged_noise_bond_local G S B β U r H hH)

/-- Exact nested averaging over the physical site tags and then bond tags.
All unused tags retain their original weights. -/
theorem kernelMean_tag_expansion (β : ℝ) (U : Config G f) (F : Config G c → ℝ) (hF : Continuous F) :
    kernelMean G S β F U = productMean (siteWeight G S U) (fun r => bondMean G S β U r F) := by
  unfold kernelMean StepData.density
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _]
  · simp_rw [integral_const_mul]
    rw [Fintype.sum_prod_type]
    unfold bondMean productMean siteWeight bondWeight
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    unfold StepData.likelihood noiseMean
    simp_rw [noise_eq_productNoise]
    unfold prior productPrior
    ring
  · intro t _
    exact (noise_weighted_integrable G S β (S.prediction U t) F hF).const_mul _

/-- Conditional independence under the actual kernel, including both levels
of tags. Disjoint link supports alone would not remove shared site tags. -/
theorem kernelMean_separated_product (A B : Finset (Edge (Site c)))
    (hAB : Disjoint (endpoints A) (endpoints B)) (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (F H : Config G c → ℝ) (hFc : Continuous F) (hHc : Continuous H)
    (hF : DependsOn F (A : Set (Edge (Site c)))) (hH : DependsOn H (B : Set (Edge (Site c)))) :
    kernelMean G S β (fun V => F V*H V) U = kernelMean G S β F U*kernelMean G S β H U := by
  have hFH : Continuous (fun V : Config G c => F V*H V) := hFc.mul hHc
  rw [kernelMean_tag_expansion G S β U (fun V => F V*H V) hFH, kernelMean_tag_expansion G S β U F hFc,
    kernelMean_tag_expansion G S β U H hHc]
  simp_rw [bondMean_product G S A B (edges_disjoint_of_endpoints A B hAB) β U _ F H hF hH]
  exact productMean_independent (endpoints A) (endpoints B) hAB (siteWeight G S U)
    (siteWeight_mass G S h U) _ _ (bondMean_site_local G S A β U F hF) (bondMean_site_local G S B β U H hH)

theorem separated_covariance_transport (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (A B : Finset (Edge (Site c))) (hAB : Disjoint (endpoints A) (endpoints B))
    (h : S.patch.Branches S.kernel G) (β : ℝ) (F H : Config G c → ℝ)
    (hFc : Continuous F) (hHc : Continuous H)
    (hF : DependsOn F (A : Set (Edge (Site c)))) (hH : DependsOn H (B : Set (Edge (Site c)))) :
    (∫ V, (F V-(∫ W, F W ∂pushedLaw G S μ β))*(H V-(∫ W, H W ∂pushedLaw G S μ β))
      ∂pushedLaw G S μ β) =
    (∫ U, (kernelMean G S β F U-(∫ W, kernelMean G S β F W ∂μ))*
      (kernelMean G S β H U-(∫ W, kernelMean G S β H W ∂μ)) ∂μ) := by
  rw [covariance_decomposition G S μ h β F H hFc hHc]
  simp_rw [kernelMean_separated_product G S A B hAB h β _ F H hFc hHc hF hH, sub_self]
  simp

end UnifiedTheory.Clay.YangMills.ExternalKernelConditionalSeparation
