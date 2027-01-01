import Mathlib.Tactic

/-! Algebraic steps for the stationary spin-wave source and the
finite-capacity obstruction. The chord estimates used in the real inequality
are established geometrically in TENSOR_WAVE_VOLUME_LIMIT.md. -/

namespace KFTensorSpinWaveSource

/-- In three spatial dimensions the three chord and mass estimates give
a uniform lower bound on a two-wave excess. Here s is the square root
of the mass, so s³ is the stated scale. -/
theorem threshold_from_chord_bounds (s x y excess : ℝ) (hs : 0 < s)
    (he : 0 ≤ excess) (hm : 3*s^4 ≤ 4*y*excess)
    (hc : s ≤ y → x*y^2 ≤ 192*excess)
    (ht : s ≤ y → 2*x ≤ y → s^4 ≤ 16*x*excess) :
    s^3 ≤ 384*excess := by
  by_cases hy : y ≤ s
  · have h := mul_le_mul_of_nonneg_right hy he
    have h' : s * (3*s^3) ≤ s * (4*excess) := by nlinarith
    have h'' := (mul_le_mul_iff_right₀ hs).mp h'
    linarith
  · have hys : s ≤ y := le_of_not_ge hy
    by_cases hx : s ≤ 2*x
    · have hyy : s^2 ≤ y^2 := by nlinarith [sq_nonneg (y-s)]
      have h₁ := mul_le_mul_of_nonneg_left hyy hs.le
      have h₂ := mul_le_mul_of_nonneg_right hx (sq_nonneg y)
      nlinarith [hc hys]
    · have hxs : 2*x ≤ s := le_of_not_ge hx
      have h₁ := mul_le_mul_of_nonneg_right hxs he
      have h₂ := ht hys (hxs.trans hys)
      have h' : s * s^3 ≤ s * (8*excess) := by nlinarith
      have h'' := (mul_le_mul_iff_right₀ hs).mp h'
      linarith

/-- Multiplying the two capacity relations on separated sites eliminates
the shared normal letter and produces a new pure tangent relation. -/
theorem five_site_relation {A : Type*} [CommRing A]
    (s κ t₀ t₁ t₂ t₃ t₄ : A) (R : ℕ)
    (h₁ : (s+κ*t₀*t₂)*t₁^R = 0) (h₃ : (s+κ*t₂*t₄)*t₃^R = 0) :
    κ*t₁^R*t₃^R*t₂*(t₀-t₄) = 0 := by
  linear_combination t₃^R*h₁ - t₁^R*h₃

/-- Elastic form-factor identity including complex forward-difference phases. -/
theorem elastic_source (ω M : ℂ) (hω : ω ≠ 0) :
    (1/ω-ω)*((M+ω^2)/2) = (1-ω^2)*((ω^2+M)/(2*ω)) := by
  field_simp
  ring

abbrev Mat6 := Matrix (Fin 6) (Fin 6) ℝ

/-- Vacuum response of the symmetrically ordered quadratic kinetic matrix. -/
noncomputable def vacuumResponse (s : ℝ) (K : Mat6) : Mat6 :=
  (1 - 3/s) • K - (Matrix.trace K / s) • 1

/-- Inverse finite-spin calibration, where s is four times the capacity. -/
noncomputable def kineticFor (s : ℝ) (T : Mat6) : Mat6 :=
  (s/(s-3)) • (T + (Matrix.trace T / (s-9)) • 1)

theorem response_kineticFor (s : ℝ) (T : Mat6)
    (hs : s ≠ 0) (ha : s-3 ≠ 0) (hb : s-9 ≠ 0) :
    vacuumResponse s (kineticFor s T) = T := by
  unfold vacuumResponse kineticFor
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem kineticFor_response (s : ℝ) (K : Mat6)
    (hs : s ≠ 0) (ha : s-3 ≠ 0) (hb : s-9 ≠ 0) :
    kineticFor s (vacuumResponse s K) = K := by
  unfold kineticFor vacuumResponse
  simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end KFTensorSpinWaveSource
