import Mathlib

namespace YangMillsMassGap.SeparatedSphericalStress

open MeasureTheory

/-- A nondecreasing squared stress filter retains the scalar mean multiplier
as a lower Rayleigh bound, in a positive mass probability measure. -/
theorem increasing_filter_margin {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g w : α → ℝ)
    (hg : Monotone g) (hw : Monotone w) (ig : Integrable g μ)
    (iw : Integrable w μ) (igw : Integrable (fun x => g x * w x) μ) :
    (∫ x, g x ∂μ) * (∫ x, w x ∂μ) ≤ ∫ x, g x * w x ∂μ := by
  have pointwise (x y : α) : g x * w y + w x * g y ≤ g x * w x + g y * w y := by
    rcases le_total x y with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hg h)) (sub_nonneg.mpr (hw h))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hg h)) (sub_nonneg.mpr (hw h))]
  have once (x : α) :
      g x * (∫ y, w y ∂μ) + w x * (∫ y, g y ∂μ) ≤
        g x * w x + ∫ y, g y * w y ∂μ := by
    have h := integral_mono ((iw.const_mul (g x)).add (ig.const_mul (w x)))
      ((integrable_const (g x * w x)).add igw) (pointwise x)
    simpa only [Pi.add_apply, integral_add (iw.const_mul (g x)) (ig.const_mul (w x)),
      integral_add (integrable_const (g x * w x)) igw, integral_const_mul,
      integral_const, probReal_univ, one_smul] using h
  have h := integral_mono ((ig.mul_const _).add (iw.mul_const _))
    (igw.add (integrable_const _)) once
  simp only [Pi.add_apply, integral_add (ig.mul_const _) (iw.mul_const _),
    integral_add igw (integrable_const _), integral_mul_const, integral_const,
    probReal_univ, one_smul] at h
  nlinarith only [h]

/-- A bound on the number of coefficients that alternate is unnecessary
when the squared mass filter itself is increasing. -/
theorem positive_rayleigh_saving {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g p : α → ℝ)
    (hg : Monotone g) (hp : Monotone fun x => p x ^ 2)
    (ig : Integrable g μ) (ip : Integrable (fun x => p x ^ 2) μ)
    (igp : Integrable (fun x => g x * p x ^ 2) μ)
    (hnorm : (∫ x, p x ^ 2 ∂μ) = 1) {η : ℝ} (hη : 1+η ≤ ∫ x, g x ∂μ) :
    1+η ≤ ∫ x, g x * p x ^ 2 ∂μ := by
  have h := increasing_filter_margin μ g (fun x => p x ^ 2) hg hp ig ip igp
  rw [hnorm, mul_one] at h
  exact hη.trans h

#print axioms increasing_filter_margin
#print axioms positive_rayleigh_saving

/-- Conformal reference at r=1 and l=1/4. These entries are the moments of
(g(s)-5/4) times the positive spin-two measure in the note. The first two
leading minors are positive and a quadratic polynomial has negative form. -/
theorem conformal_two_sign_threshold_check :
    let m0 : ℚ := 1114112/759375 - 5/4
    let m1 : ℚ := 1023410176/11390625 - (5/4)*48
    let m2 : ℚ := 24605867638784/2562890625 - (5/4)*3840
    let m3 : ℚ := 20483351869652992/12814453125 - (5/4)*460800
    let m4 : ℚ := 369346749733862899712/961083984375 - (5/4)*77414400
    let u : ℚ := -(1/91)
    let v : ℚ := 1/44850
    0 < m0 ∧ 0 < m0*m2-m1^2 ∧
      m0 + 2*u*m1 + (u^2+2*v)*m2 + 2*u*v*m3 + v^2*m4 < 0 := by
  norm_num

#print axioms conformal_two_sign_threshold_check

end YangMillsMassGap.SeparatedSphericalStress
