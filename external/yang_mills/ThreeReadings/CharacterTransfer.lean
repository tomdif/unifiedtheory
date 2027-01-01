import WilsonThreeReadings
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Algebra.StarSubalgebra

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.CharacterTransfer
open Filter
open WilsonThreeReadings
open scoped Topology InnerProductSpace
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : StarSubalgebra ℂ (D →L[ℂ] D)}

theorem character_pos [CompleteSpace A] (χ : A →⋆ₐ[ℂ] ℂ) (B : A)
    (hB : ∀ x : D, 0 ≤ (inner ℂ x (B.val x)).re) : 0 ≤ (χ B).re := by
  by_contra! hn
  have hlt : 0 < -(χ B).re := by linarith
  obtain ⟨n, hn'⟩ := exists_nat_gt (‖B.val‖^2 / (-(χ B).re))
  let t : ℝ := n
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hg : ‖B.val‖^2 < t * (-(χ B).re) := (div_lt_iff₀ hlt).mp hn'
  let R := ‖B.val‖^2 + t^2
  have hr : 0 ≤ R := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let W : A := (t : ℂ) • (1 : A) - B
  have hW : ‖W‖ ≤ Real.sqrt R := by
    change ‖(W.val : D →L[ℂ] D)‖ ≤ Real.sqrt R
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖(t : ℂ) • x - B.val x‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
      inner_smul_left, Complex.conj_ofReal, mul_pow, mul_pow, Real.sq_sqrt hr]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, R]
    have he := pow_le_pow_left₀ (norm_nonneg _) (B.val.le_opNorm x) 2
    rw [mul_pow] at he
    linarith only [he, mul_nonneg ht (hB x)]
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    change ‖(1 : D →L[ℂ] D)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  have hc := (AlgHom.norm_apply_le_self_mul_norm_one χ W).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hW)
  have hz := (Complex.re_le_norm (χ W)).trans hc
  rw [show χ W = (t : ℂ) - χ B by simp only [W, map_sub, map_smul, map_one, smul_eq_mul, mul_one], Complex.sub_re, Complex.ofReal_re] at hz
  have hu := pow_le_pow_left₀ (by linarith : 0 ≤ t - (χ B).re) hz 2
  rw [Real.sq_sqrt hr] at hu
  unfold R at hu
  nlinarith only [hu, hg, sq_nonneg (χ B).re, mul_nonneg ht hlt.le]

/-- Transfer an inequality between three uncentered quadratic forms
through a character of the actual compression algebra. -/
theorem pass_three [CompleteSpace A] (χ : A →⋆ₐ[ℂ] ℂ) (B₀ B₁ B₂ : A) (q : ℝ)
    (h : ∀ x : D, (inner ℂ x (B₁.val x)).re - (inner ℂ x (B₂.val x)).re ≤
      q * ((inner ℂ x (B₀.val x)).re - (inner ℂ x (B₁.val x)).re)) :
    (χ B₁).re - (χ B₂).re ≤ q * ((χ B₀).re - (χ B₁).re) := by
  let Z : A := (q : ℂ) • (B₀ - B₁) - (B₁ - B₂)
  have hZ : 0 ≤ (χ Z).re := by
    apply character_pos
    intro x
    change 0 ≤ (inner ℂ x ((q : ℂ) • (B₀.val x - B₁.val x) - (B₁.val x - B₂.val x))).re
    simp only [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact sub_nonneg.mpr (h x)
  simp only [Z, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hZ
  exact sub_nonneg.mp hZ

/-- Neither uniqueness of the unselected phase nor approximation of moments
by pure vectors is required. -/
theorem compressed_step [CompleteSpace A] (χ : A →⋆ₐ[ℂ] ℂ)
    (T : H →L[ℂ] H) (q : ℝ) (hs : ∀ y, loss T (T y) ≤ q * loss T y)
    (U : D → H) (B₀ B₁ B₂ : A)
    (h₀ : ∀ x, (inner ℂ x (B₀.val x)).re = ‖U x‖^2)
    (h₁ : ∀ x, (inner ℂ x (B₁.val x)).re = ‖T (U x)‖^2)
    (h₂ : ∀ x, (inner ℂ x (B₂.val x)).re = ‖T (T (U x))‖^2) :
    (χ B₁).re - (χ B₂).re ≤ q * ((χ B₀).re - (χ B₁).re) := by
  refine pass_three χ B₀ B₁ B₂ q (fun x => ?_)
  rw [h₀,h₁,h₂]
  exact hs (U x)

end UnifiedTheory.Clay.YangMills.CharacterTransfer
end
