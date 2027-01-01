import Mathlib

/-! Scalar estimates for the reflected Wilson cylinder. The character expansion
and positivity of the Wilson integral entering these estimates are analytic
inputs. No physical mass or infinite-volume conclusion is postulated. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.ReflectedFilmMoments

open scoped BigOperators

/-- Retaining the constant and the normalized plaquette in the reflected
kernel controls the variance even after the reference mean has changed. -/
theorem two_modes_control_variance (q bias mean mixed : ℝ) (hq : 0 < q)
    (hmean : |mean| ≤ 2) :
    (mixed - mean * bias) ^ 2 / (4 + 1 / q) ≤ bias ^ 2 + q * mixed ^ 2 := by
  have hm : mean ^ 2 ≤ 4 := by
    rw [abs_le] at hmean
    nlinarith [mul_nonneg (by linarith [hmean.1] : 0 ≤ 2 + mean)
      (by linarith [hmean.2] : 0 ≤ 2 - mean)]
  have hden : 0 < 4 + 1 / q := by positivity
  apply (div_le_iff₀ hden).2
  apply (mul_le_mul_iff_right₀ hq).mp
  field_simp [hq.ne']
  nlinarith [sq_nonneg (bias + q * mean * mixed),
    mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg bias),
    mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (q * mixed)),
    mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hq.le (sq_nonneg bias))]

variable {ι : Type*} [Fintype ι]

/-- Propagate a one-tick lower bound through a positive transfer spectrum
with arbitrary positive total weight. -/
theorem moment_lower (weight ratio : ι → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hr : ∀ i, 0 ≤ ratio i) (hmass : 0 < ∑ i, weight i) (j : ℕ) :
    ((∑ i, weight i * ratio i) / ∑ i, weight i) ^ j ≤
      (∑ i, weight i * ratio i ^ j) / ∑ i, weight i := by
  let prob := fun i => weight i / ∑ t, weight t
  have hp : ∑ i, prob i = 1 := by
    simp [prob, ← Finset.sum_div, hmass.ne']
  have havg (f : ι → ℝ) : (∑ i, prob i * f i) =
      (∑ i, weight i * f i) / ∑ i, weight i := by
    simp only [prob, div_mul_eq_mul_div, Finset.sum_div]
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ prob ratio
    (fun i _ => div_nonneg (hw i) hmass.le) hp (fun i _ => hr i) j
  simpa only [havg] using h

/-- For a positive transfer T and boundary spectral weights b, the first
two positive-length amplitudes give a lower bound at every longer length.
The measure at formal length zero need not be normalized. -/
theorem crossed_amplitude_growth (b x : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, 0 ≤ x i) (hpos : 0 < ∑ i, b i * x i) (k : ℕ) :
    ((∑ i, b i * x i ^ 2) / ∑ i, b i * x i) ^ k ≤
      (∑ i, b i * x i ^ (k + 1)) / ∑ i, b i * x i := by
  have h := moment_lower (fun i => b i * x i) x
    (fun i => mul_nonneg (hb i) (hx i)) hx hpos k
  have htwo (i : ι) : b i * x i * x i = b i * x i ^ 2 := by ring
  have hnext (i : ι) : b i * x i * x i ^ k = b i * x i ^ (k + 1) := by
    rw [pow_succ]
    ring
  simpa only [htwo, hnext] using h

end UnifiedTheory.Clay.YangMills.ReflectedFilmMoments
