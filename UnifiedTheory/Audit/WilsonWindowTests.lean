/-
  Change of measure at two different resolutions.
  The finite space of the first change can contain hidden indicators.
  The passage to the actual infinite-volume histories is analytic.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonWindowTests

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exact_union (w f g g' : ι → ℝ) (σ : Equiv.Perm ι)
    (hw : ∀ i, w (σ i) = w i) (hg : ∀ i, g' (σ i) = g i) :
    ∑ i, w i * f i * (g i - g' i) =
      ∑ i, w i * g i * (f i - f (σ i)) := by
  have hs : (∑ i, w i * f (σ i) * g i) = ∑ i, w i * f i * g' i := by
    rw [← Equiv.sum_comp σ (fun i => w i * f i * g' i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw, hg]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hs]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem involution_moment (w : ι → ℝ) (σ : Equiv.Perm ι)
    (hi : ∀ i, σ (σ i) = i) (hw : ∀ i, 0 < w i) (δ : ℝ) :
    ∑ i, w i * (w (σ i) / w i) ^ (1+δ) =
      ∑ i, w i * (w i / w (σ i)) ^ δ := by
  rw [← Equiv.sum_comp σ (fun i => w i * (w (σ i) / w i) ^ (1+δ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [hi, Real.rpow_add (div_pos (hw i) (hw (σ i))), Real.rpow_one]
  field_simp [ne_of_gt (hw (σ i))]

theorem change_bounded (w f : ι → ℝ) (σ : Equiv.Perm ι)
    (hi : ∀ i, σ (σ i) = i) (hw : ∀ i, 0 < w i)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (p M : ℝ) (hp : 1 ≤ p)
    (hM : (∑ i, w i * (w (σ i) / w i)^p)^(p⁻¹) ≤ M) :
    ∑ i, w i * f (σ i) ≤ (∑ i, w i * f i)^(1-p⁻¹) * M := by
  have hp' : 0 < p := by linarith
  let L (i : ι) := w (σ i) / w i
  have hL (i : ι) : 0 ≤ L i := (div_pos (hw _) (hw _)).le
  have h0 (i : ι) : 0 ≤ w i * f i := mul_nonneg (hw i).le (hf i)
  have he : (∑ i, w i * f (σ i)) = ∑ i, (w i * f i) * L i := by
    rw [← Equiv.sum_comp σ (fun i => w i * f (σ i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [hi]
    unfold L
    field_simp [ne_of_gt (hw i)]
  rw [he]
  apply le_trans (Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp
    (fun i => w i * f i) L h0 hL)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ => h0 i) _)
  refine le_trans ?_ hM
  apply Real.rpow_le_rpow _ _ (inv_pos.mpr hp').le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (Real.rpow_nonneg (hL i) p)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i).le (hf' i))
      (Real.rpow_nonneg (hL i) p)

theorem two_resolutions (w : ι → ℝ) (v f : κ → ℝ) (π : ι → κ)
    (A : Equiv.Perm ι) (B : Equiv.Perm κ)
    (ha : ∀ i, A (A i) = i) (hb : ∀ i, B (B i) = i)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hm : ∀ g : κ → ℝ, (∑ i, w i * g (π i)) = ∑ i, v i * g i)
    (p M N : ℝ) (hp : 1 ≤ p)
    (hM : (∑ i, w i * (w (A i) / w i)^p)^(p⁻¹) ≤ M)
    (hN : (∑ i, v i * (v (B i) / v i)^p)^(p⁻¹) ≤ N)
    (hM' : 0 ≤ M) (hN' : 0 ≤ N) :
    ∑ i, w i * f (B (π (A i))) ≤
      (∑ i, v i * f i)^((1-p⁻¹)^2) * N^(1-p⁻¹) * M := by
  have ha' : 0 ≤ 1-p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  have h0 : 0 ≤ ∑ i, v i * f i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hf i)
  have hs := change_bounded w (fun i => f (B (π i))) A ha hw
    (fun i => hf _) (fun i => hf' _) p M hp hM
  rw [hm (fun i => f (B i))] at hs
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_right _ hM'
  rw [pow_two, Real.rpow_mul h0, ← Real.mul_rpow (Real.rpow_nonneg h0 _) hN']
  apply Real.rpow_le_rpow _ (change_bounded v f B hb hv hf hf' p N hp hN) ha'
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (hf _)

end UnifiedTheory.Audit.WilsonWindowTests
