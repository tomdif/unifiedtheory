import Mathlib

/-! Comparison inequalities for a Wilson tube with two time buffers. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonBufferedTube

/-- Relative comparison of the difference variance and the two marginal
variances transfers a centered correlation estimate, with an additive
term for exceptional histories. The difference is taken at the phase
which maximizes the real covariance. -/
theorem transfer_centered_contraction
    (s g d c rho err eta : ℝ) (hs : 0 ≤ s) (hrho : 0 ≤ rho) (hrho' : rho ≤ 1)
    (herr : 0 ≤ err) (herr' : err ≤ 1) (heta : 0 ≤ eta)
    (hsep : (1 - rho) * g ≤ d)
    (hvar : s ≤ (1 + err) * g + eta)
    (hdiff : (1 - err) * d - eta ≤ s - 2 * c) :
    2 * c ≤ (rho + 2 * err) * s + 2 * eta := by
  let k := (1 - rho) * (1 - err) / (1 + err)
  have hp : 0 < 1 + err := by linarith
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (by linarith) (by linarith)) hp.le
  have hkeq : k * (1 + err) = (1 - rho) * (1 - err) := by
    dsimp [k]
    field_simp
  have hkle : k ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hrho (sub_nonneg.mpr herr')]
  have hfactor : 1 - k ≤ rho + 2 * err := by
    have hfloor : 1 - rho - 2 * err ≤ k := by
      apply (le_div_iff₀ hp).mpr
      nlinarith [mul_nonneg hrho herr, sq_nonneg err]
    linarith
  have hcompare := mul_le_mul_of_nonneg_left hvar hk
  have hseparate := mul_le_mul_of_nonneg_left hsep (sub_nonneg.mpr herr')
  have hmain : 2 * c ≤ (1 - k) * s + (1 + k) * eta := by
    rw [mul_add, ← mul_assoc, hkeq] at hcompare
    linarith only [hdiff, hseparate, hcompare]
  have herror := mul_le_mul_of_nonneg_right hkle heta
  have hgain := mul_le_mul_of_nonneg_right hfactor hs
  linarith only [hmain, herror, hgain]

/-- The binary weights that balance the two diagonal port masses give
this correlation. A large square root of the odds ratio forces a
correlation near one. -/
theorem balanced_port_correlation (r m : ℝ) (hm : 0 < m) (hr : m ≤ r) :
    1 - 2 / (m + 1) ≤ (r - 1) / (r + 1) := by
  have hd : 0 < r + 1 := by linarith
  have hm' : 0 < m + 1 := by linarith
  rw [le_div_iff₀ hd]
  field_simp [hm'.ne']
  nlinarith only [hr]

/-- Summing the intermediate replica assignment multiplies the two signed
transmission coefficients without any positivity assumption on their signs. -/
theorem sum_intermediate_swap (t v a b : ℝ) :
    ((1 + t * a) * (1 + v * b) + (1 - t * a) * (1 - v * b)) / 2 =
      1 + (t * v) * a * b := by ring

/-- A four-kernel comparison becomes a sign-transmission bound after averaging
with any nonnegative posterior weights on the unordered intermediate ports. -/
theorem posterior_swap_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (good : Finset ι)
    (w t : ι → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) (hgood : ∀ i ∈ good, |t i| ≤ q)
    (hbad : ∀ i ∉ good, |t i| ≤ 1) :
    |∑ i, w i * t i| ≤ q * (∑ i ∈ good, w i) + ∑ i ∈ Finset.univ \ good, w i := by
  classical
  calc
    _ ≤ ∑ i, |w i * t i| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ good, |w i * t i|) + ∑ i ∈ Finset.univ \ good, |w i * t i| := by
      rw [add_comm]
      exact (Finset.sum_sdiff (f := fun i => |w i * t i|) (Finset.subset_univ good)).symm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun i hi => ?_)
      · rw [abs_mul, abs_of_nonneg (hw i), mul_comm q]
        exact mul_le_mul_of_nonneg_left (hgood i hi) (hw i)
      · rw [abs_mul, abs_of_nonneg (hw i)]
        simpa using mul_le_mul_of_nonneg_left (hbad i (Finset.mem_sdiff.mp hi).2) (hw i)

end UnifiedTheory.Clay.YangMills.WilsonBufferedTube
