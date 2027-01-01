import Mathlib.Analysis.Fourier.Inversion

/-! State sewing at one normal plane. Frequencies in the Haar integral use
cycles, so its character contains 2π. Reversing the integration coordinate
gives the same convention as the angular-frequency integral in the note. -/
namespace CornerBoostState

open MeasureTheory FourierTransform
open scoped Real FourierTransform

/-- For the open spectral Gram f, averaging the common boost evaluates that
Gram at the density-selected frequency. No eigenstate hypothesis is used. -/
theorem frame_averaged_gram (f : ℝ → ℂ) (b ρ : ℝ)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (hc : ContinuousAt f (b-ρ)) :
    (∫ t : ℝ, Real.fourierChar (t*(b-ρ)) •
      (∫ k : ℝ, Real.fourierChar (-(k*t)) • f k)) = f (b-ρ) := by
  have h := hf.fourierInv_fourier_eq hF hc
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq] at h
  simp only [mul_neg, neg_neg] at h
  simpa only [← Real.fourier_real_eq] using h

/-- Positive joined norm, allowing arbitrary finite angular and label multiplicities. -/
theorem joined_norm_zero_iff {ι : Type*} [Fintype ι]
    (sample : ι → ℂ) : (∑ i, ‖sample i‖^2) = 0 ↔ ∀ i, sample i = 0 := by
  constructor
  · intro hs i
    have h := Finset.single_le_sum (f := fun k : ι => ‖sample k‖^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hs] at h
    have hz : ‖sample i‖ = 0 := by nlinarith [norm_nonneg (sample i)]
    exact norm_eq_zero.mp hz
  · intro hs
    simp [hs]

/-- One-sided open-amplitude invariance determines the physical signed phase
for every linear probe on the second argument of the sewing form. -/
theorem open_ward_phase {V : Type*} [AddCommGroup V] [Module ℂ V]
    (probe : V →ₗ[ℂ] ℂ) (a : ℂ) (ha : a ≠ 0) (boosted initial : V)
    (ward : probe (a⁻¹ • boosted) = probe initial) :
    probe boosted = a * probe initial := by
  rw [map_smul, smul_eq_mul] at ward
  rw [← ward, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

#print axioms frame_averaged_gram
#print axioms joined_norm_zero_iff
#print axioms open_ward_phase

end CornerBoostState
