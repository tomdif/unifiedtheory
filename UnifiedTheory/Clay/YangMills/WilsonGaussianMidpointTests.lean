import Mathlib

/-! Algebraic and Hilbert space identities for the Gaussian observation
of a stationary Wilson transfer. -/

open scoped RealInnerProductSpace
open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonGaussianMidpointTests

/-- At the symmetric Gaussian observation the Wilson cross term cancels.
The remaining dependence on the two endpoints factors. -/
theorem gaussian_midpoint_exponent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y w : E) {b : ℝ} (hb : 0 < b) :
    b * inner ℝ x y - ‖w - b • (x+y)‖^2 / (2*b) =
      -‖w‖^2 / (2*b) + inner ℝ w x + inner ℝ w y -
        b*(‖x‖^2 + ‖y‖^2)/2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, inner_add_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hb, mul_pow, norm_add_sq_real]
  field_simp
  ring

/-- A contraction can give two orthogonal bank amplitudes an overlap only
at the cost of their respective squared-norm losses. -/
theorem midpoint_bank_overlap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : E →ₗ[ℝ] F) (hc : ∀ u, ‖B u‖ ≤ ‖u‖) (x y : E)
    (hxy : inner ℝ x y = 0) :
    (inner ℝ (B x) (B y))^2 ≤
      (‖x‖^2 - ‖B x‖^2) * (‖y‖^2 - ‖B y‖^2) := by
  have hq (t : ℝ) : 0 ≤ (‖y‖^2-‖B y‖^2)*(t*t) +
        (-2*inner ℝ (B x) (B y))*t + (‖x‖^2-‖B x‖^2) := by
    have h := sq_le_sq' (le_trans (neg_nonpos.mpr (norm_nonneg _)) (norm_nonneg _))
      (hc (x+t • y))
    rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real,
      real_inner_smul_right, real_inner_smul_right, hxy, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at h
    nlinarith only [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith only [hd]

/-- Summing the one-tick Gaussian responses over heat-prepared sources
recovers the physical block loss after one lattice tick of additional heat. -/
theorem observed_block_loss (G : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (G (k+1) - G (k+2)) = G 1 - G (n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- A decreasing reweighting of the energy cannot raise its mean.
The heat-loss tilt uses this inequality with the energy-weighted
measure at a fixed preparation clock. -/
theorem decreasing_tilt_mean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (E w : X → ℝ)
    (hE : Integrable E μ) (hw : Integrable w μ)
    (hp : Integrable (fun x => E x*w x) μ)
    (hopp : ∀ x y, (E x-E y)*(w x-w y) ≤ 0) :
    (∫ x, E x*w x ∂μ) ≤ (∫ x, E x ∂μ)*(∫ x, w x ∂μ) := by
  have h (y : X) : (∫ x, E x*w x ∂μ) + E y*w y ≤
      (∫ x, E x ∂μ)*w y + E y*(∫ x, w x ∂μ) := by
    have hh := integral_mono (hp.add (integrable_const (E y*w y)))
      ((hE.mul_const (w y)).add (hw.const_mul (E y)))
      (show ∀ x, E x*w x + E y*w y ≤ E x*w y + E y*w x
        from fun x => by nlinarith only [hopp x y])
    simp only [Pi.add_apply] at hh
    simpa only [integral_add hp (integrable_const _),
      integral_add (hE.mul_const _) (hw.const_mul _), integral_const,
      probReal_univ, one_smul, integral_mul_const, integral_const_mul] using hh
  have hh := integral_mono ((integrable_const _).add hp)
    ((hw.const_mul (∫ x, E x ∂μ)).add (hE.mul_const (∫ x, w x ∂μ))) h
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) hp,
    integral_add (hw.const_mul _) (hE.mul_const _), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_mul_const] at hh
  linarith

end UnifiedTheory.Clay.YangMills.WilsonGaussianMidpointTests
