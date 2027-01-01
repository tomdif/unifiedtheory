import FiniteProductSeparation

/- Independence of disjoint coordinate observables under the exact product
noise. The later site-tag mixture needs a separate endpoint-separation proof. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalProductNoiseSeparation
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalLocalKernelNoise
open scoped Classical

variable (G : Gauge) {c f : Side} (S : StepData c f)

local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
local instance (ι : Type*) [Fintype ι] : SigmaFinite (productPrior G ι) := IsFiniteMeasure.toSigmaFinite _
local instance (ι : Type*) [Fintype ι] : SFinite (productPrior G ι) := by infer_instance

def noiseMean {ι : Type*} [Fintype ι] (β : ℝ) (Q : ι → G.El) (F : (ι → G.El) → ℝ) : ℝ :=
  ∫ V, productNoise G S β Q V*F V ∂productPrior G ι

theorem noiseMean_one {ι : Type*} [Fintype ι] (β : ℝ) (Q : ι → G.El) :
    noiseMean G S β Q (fun _ => 1) = 1 := by
  simpa only [noiseMean, mul_one] using productNoise_mass G S β Q

theorem noiseMean_split {ι : Type*} [Fintype ι] (A : Finset ι) (β : ℝ) (Q : ι → G.El)
    (F : (A → G.El) → ℝ) (H : ({i : ι // i ∉ A} → G.El) → ℝ) :
    noiseMean G S β Q (fun V => F (fun i => V i)*H (fun i => V i)) =
      noiseMean G S β (fun i : A => Q i) F * noiseMean G S β (fun i : {i : ι // i ∉ A} => Q i) H := by
  have hA : (Subtype.fintype (fun i : ι => i ∈ A)) = Finset.Subtype.fintype A := Subsingleton.elim _ _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G.El) (fun i => i ∈ A)
  let a := fun v : A → G.El => productNoise G S β (fun i : A => Q i) v*F v
  let b := fun v : {i : ι // i ∉ A} → G.El => productNoise G S β (fun i : {i : ι // i ∉ A} => Q i) v*H v
  have hp (V : ι → G.El) : productNoise G S β Q V*(F (fun i => V i)*H (fun i => V i)) =
      a (e V).1*b (e V).2 := by
    unfold a b productNoise
    have hh := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A)
      (fun i => ExternalWilsonKernelNoise.penaltyDensity G S β (V i*(Q i)⁻¹))
    rw [hA] at hh
    rw [← hh]
    dsimp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    ring
  unfold noiseMean
  simp_rw [hp]
  have hm := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => G.probHaar) (fun i => i ∈ A)
  have he := hm.integral_comp e.measurableEmbedding (fun z => a z.1*b z.2)
  rw [hA] at he
  calc
    _ = ∫ z, a z.1*b z.2 ∂(productPrior G A).prod (productPrior G {i : ι // i ∉ A}) := by
      simpa only [productPrior, e] using he
    _ = _ := integral_prod_mul a b

theorem noiseMean_independent {ι : Type*} [Fintype ι] (A B : Finset ι) (hAB : Disjoint A B)
    (β : ℝ) (Q : ι → G.El) (F H : (ι → G.El) → ℝ)
    (hF : DependsOn F (A : Set ι)) (hH : DependsOn H (B : Set ι)) :
    noiseMean G S β Q (fun V => F V*H V) = noiseMean G S β Q F*noiseMean G S β Q H := by
  have hBc : (B : Set ι) ⊆ (A : Set ι)ᶜ := by
    intro i hi ha
    exact Finset.disjoint_left.mp hAB ha hi
  obtain ⟨f,hf⟩ := dependsOn_iff_exists_comp.mp hF
  obtain ⟨g,hg⟩ := dependsOn_iff_exists_comp.mp (hH.mono hBc)
  subst F H
  have hp := noiseMean_split G S A β Q f g
  have h1 := noiseMean_split G S A β Q f (fun _ => 1)
  have h2 := noiseMean_split G S A β Q (fun _ => 1) g
  simp only [mul_one, one_mul, noiseMean_one] at h1 h2
  exact hp.trans (congrArg₂ (·*·) h1.symm h2.symm)

theorem noiseMean_local {ι : Type*} [Fintype ι] (A : Finset ι) (β : ℝ) (Q R : ι → G.El)
    (he : ∀ i ∈ A, Q i = R i) (F : (ι → G.El) → ℝ) (hF : DependsOn F (A : Set ι)) :
    noiseMean G S β Q F = noiseMean G S β R F := by
  obtain ⟨f,hf⟩ := dependsOn_iff_exists_comp.mp hF
  subst F
  unfold noiseMean
  change (∫ V, productNoise G S β Q V*f (fun i => V i) ∂productPrior G ι) =
    ∫ V, productNoise G S β R V*f (fun i => V i) ∂productPrior G ι
  have h : (fun i : A => Q i) = (fun i : A => R i) := funext (fun i => he i i.property)
  calc
    _ = ∫ v, productNoise G S β (fun i : A => Q i) v*f v ∂productPrior G A := productNoise_restrict G S A β Q f
    _ = ∫ v, productNoise G S β (fun i : A => R i) v*f v ∂productPrior G A := by rw [h]
    _ = _ := (productNoise_restrict G S A β R f).symm

end UnifiedTheory.Clay.YangMills.ExternalProductNoiseSeparation
