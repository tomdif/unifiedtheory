import KernelVarianceContraction
import Mathlib.Logic.Function.DependsOn

/- Finite product-weight identities used to retain the actual site and bond
tag laws. No independence is assumed for the fine input field. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalFiniteProductSeparation
open Set
open scoped Classical

def productMean {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (w : ι → τ → ℝ) (F : (ι → τ) → ℝ) : ℝ :=
  ∑ r, (∏ i, w i (r i))*F r

theorem productMean_mass {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (w : ι → τ → ℝ)
    (hw : ∀ i, ∑ t, w i t = 1) : productMean w (fun _ => 1) = 1 := by
  unfold productMean
  simp only [mul_one]
  rw [← Fintype.prod_sum]
  simp_rw [hw]
  simp

theorem productMean_split {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (A : Finset ι)
    (w : ι → τ → ℝ) (F : (A → τ) → ℝ) (H : ({i : ι // i ∉ A} → τ) → ℝ) :
    productMean w (fun r => F (fun i => r i)*H (fun i => r i)) =
      productMean (fun i : A => w i) F * productMean (fun i : {i : ι // i ∉ A} => w i) H := by
  have hA : (Subtype.fintype (fun i : ι => i ∈ A)) = Finset.Subtype.fintype A := Subsingleton.elim _ _
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ : ι => τ)
  unfold productMean
  calc
    _ = ∑ z : (A → τ) × ({i : ι // i ∉ A} → τ),
        ((∏ i : A, w i (z.1 i))*F z.1)*((∏ i : {i : ι // i ∉ A}, w i (z.2 i))*H z.2) := by
      apply Fintype.sum_equiv e
      intro r
      have hh := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A) (fun i => w i (r i))
      rw [hA] at hh
      rw [← hh]
      dsimp [e, Equiv.piEquivPiSubtypeProd]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]

theorem productMean_restrict {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (A : Finset ι)
    (w : ι → τ → ℝ) (hw : ∀ i, ∑ t, w i t = 1) (F : (A → τ) → ℝ) :
    productMean w (fun r => F (fun i => r i)) = productMean (fun i : A => w i) F := by
  have hh := productMean_split A w F (fun _ => 1)
  rw [productMean_mass (fun i : {i : ι // i ∉ A} => w i) (fun i => hw i), mul_one] at hh
  simpa only [mul_one] using hh

theorem productMean_independent {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (A B : Finset ι)
    (hAB : Disjoint A B) (w : ι → τ → ℝ) (hw : ∀ i, ∑ t, w i t = 1)
    (F H : (ι → τ) → ℝ) (hF : DependsOn F (A : Set ι)) (hH : DependsOn H (B : Set ι)) :
    productMean w (fun r => F r*H r) = productMean w F*productMean w H := by
  have hBc : (B : Set ι) ⊆ (A : Set ι)ᶜ := by
    intro i hi ha
    exact Finset.disjoint_left.mp hAB ha hi
  obtain ⟨f,hf⟩ := dependsOn_iff_exists_comp.mp hF
  obtain ⟨g,hg⟩ := dependsOn_iff_exists_comp.mp (hH.mono hBc)
  subst F H
  have hp := productMean_split A w f g
  have h1 := productMean_split A w f (fun _ => 1)
  have h2 := productMean_split A w (fun _ => 1) g
  rw [productMean_mass (fun i : {i : ι // i ∉ A} => w i) (fun i => hw i), mul_one] at h1
  rw [productMean_mass (fun i : A => w i) (fun i => hw i), one_mul] at h2
  simp only [mul_one] at h1
  simp only [one_mul] at h2
  exact hp.trans (congrArg₂ (·*·) h1.symm h2.symm)

theorem productMean_local_weights {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (A : Finset ι)
    (w z : ι → τ → ℝ) (hw : ∀ i, ∑ t, w i t = 1) (hz : ∀ i, ∑ t, z i t = 1)
    (he : ∀ i ∈ A, w i = z i) (F : (ι → τ) → ℝ) (hF : DependsOn F (A : Set ι)) :
    productMean w F = productMean z F := by
  obtain ⟨f,hf⟩ := dependsOn_iff_exists_comp.mp hF
  subst F
  change productMean w (fun r => f (fun i => r i)) = productMean z (fun r => f (fun i => r i))
  have h : (fun i : A => w i) = (fun i : A => z i) := funext (fun i => he i i.property)
  calc
    _ = productMean (fun i : A => w i) f := productMean_restrict A w hw f
    _ = productMean (fun i : A => z i) f := by rw [h]
    _ = _ := (productMean_restrict A z hz f).symm

end UnifiedTheory.Clay.YangMills.ExternalFiniteProductSeparation
