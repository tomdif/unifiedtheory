/-
Supporting proofs for WILSON_OBSERVABLE_REFINEMENT.md.
Sphere geometry and sharp SU(2) reaction algebra are formalized; parallel
transport, continuum flow, and the periodic realization are analytic arguments.
-/
import UnifiedTheory.LayerA.NonabelianWilsonCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.NonabelianWilsonObservable
noncomputable section

section Sphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_chord_identity (p q : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    inner (𝕜 := ℝ) p (q - p) = -‖q - p‖ ^ 2 / 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  rw [hp, hq, real_inner_comm q p]
  ring

theorem tangent_projection_normsq (h p : E) (hh : ‖h‖ = 1) (hp : ‖p‖ = 1) :
    ‖h - (inner (𝕜 := ℝ) h p) • p‖ ^ 2 = 1 - (inner (𝕜 := ℝ) h p) ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hh, hp]
  simp only [mul_one, one_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Decompose coordinate error into tangent and second-order radial terms. -/
theorem coordinate_error_identity (h p q : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    inner (𝕜 := ℝ) h (q - p) =
      inner (𝕜 := ℝ) (h - (inner (𝕜 := ℝ) h p) • p) (q - p) -
        inner (𝕜 := ℝ) h p * ‖q - p‖ ^ 2 / 2 := by
  rw [inner_sub_left, real_inner_smul_left, unit_chord_identity p q hp hq]
  ring

/-- Quantitative bound used for the normalized SU(2) trace. -/
theorem coordinate_error_bound (h p q : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    |inner (𝕜 := ℝ) h (q - p)| ≤
      ‖h - (inner (𝕜 := ℝ) h p) • p‖ * ‖q - p‖ +
        |inner (𝕜 := ℝ) h p| * ‖q - p‖ ^ 2 / 2 := by
  rw [coordinate_error_identity h p q hp hq]
  calc
    _ ≤ |inner (𝕜 := ℝ) (h - (inner (𝕜 := ℝ) h p) • p) (q - p)| +
        |inner (𝕜 := ℝ) h p * ‖q - p‖ ^ 2 / 2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖q - p‖),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add
        (abs_real_inner_le_norm (h - (inner (𝕜 := ℝ) h p) • p) (q - p)) le_rfl

/-- At the reference pole, coordinate error is exactly quadratic in distance. -/
theorem pole_error_exact (p q : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    1 - inner (𝕜 := ℝ) p q = ‖q - p‖ ^ 2 / 2 := by
  have h := unit_chord_identity p q hp hq
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hp] at h
  linarith

end Sphere

open NonabelianYangMillsEnergy NonabelianWilsonCertificate

def bochnerReaction (u v f d11 d12 d21 d22 : Vec) : ℝ :=
  -2 * (dot d11 d11 + dot d12 d12 + dot d21 d21 + dot d22 d22) +
    (2 * dot u (reactionOne u v f d11 d12 d21) +
      2 * dot v (reactionTwo u v f d12 d21 d22))

/-- The periodic trigonometric example has these first jets at the origin. -/
theorem sharp_jet_value (a k : ℝ) :
    bochnerReaction ![a, 0, 0] ![0, a, 0] 0 0 ![0, 0, -a*k] ![0, 0, a*k] 0 =
      -4 * a ^ 2 * k ^ 2 + 24 * a ^ 3 * k - 16 * a ^ 4 := by
  unfold bochnerReaction
  rw [relative_reaction_identity]
  simp [dot, bracket, Pi.sub_apply]
  ring

theorem sharp_jet_square_completion (a k : ℝ) :
    -4 * a ^ 2 * k ^ 2 + 24 * a ^ 3 * k - 16 * a ^ 4 =
      20 * a ^ 4 - 4 * a ^ 2 * (k - 3*a) ^ 2 := by ring

theorem sharp_jet_upper (a k : ℝ) :
    bochnerReaction ![a, 0, 0] ![0, a, 0] 0 0 ![0, 0, -a*k] ![0, 0, a*k] 0 ≤
      5 * (2 * a ^ 2) ^ 2 := by
  rw [sharp_jet_value, sharp_jet_square_completion]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (k - 3*a))]

theorem sharp_coefficient_attained :
    bochnerReaction ![(1/3 : ℝ), 0, 0] ![0, (1/3 : ℝ), 0] 0 0
      ![0, 0, -(1/3 : ℝ)*1] ![0, 0, (1/3 : ℝ)*1] 0 = 5 * (2/9 : ℝ) ^ 2 := by
  rw [sharp_jet_value]
  norm_num

theorem smaller_coefficient_fails (c : ℝ) (hc : c < 5) :
    c * (2/9 : ℝ) ^ 2 <
      bochnerReaction ![(1/3 : ℝ), 0, 0] ![0, (1/3 : ℝ), 0] 0 0
        ![0, 0, -(1/3 : ℝ)*1] ![0, 0, (1/3 : ℝ)*1] 0 := by
  rw [sharp_coefficient_attained]
  nlinarith

/-- Keep one full gradient square for the observable correction remainder. -/
theorem gradient_energy_square_completion (c d11 d12 d21 d22 : Vec) :
    -2 * (dot d11 d11 + dot d12 d12 + dot d21 d21 + dot d22 d22) -
      6 * dot c (d12 - d21) - 4 * dot c c =
    -(dot d11 d11 + dot d12 d12 + dot d21 d21 + dot d22 d22) -
      dot d11 d11 - dot d22 d22 -
      dot (d12 + d21) (d12 + d21) / 2 -
      dot (d12 - d21 + (6 : ℝ) • c) (d12 - d21 + (6 : ℝ) • c) / 2 +
      14 * dot c c := by
  simp [dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem relative_gradient_energy_upper (u v f d11 d12 d21 d22 : Vec) :
    bochnerReaction u v f d11 d12 d21 d22 ≤
    -(dot d11 d11 + dot d12 d12 + dot d21 d21 + dot d22 d22) +
      14 * (dot u u + dot v v) ^ 2 - 8 * dot f (bracket u v) := by
  unfold bochnerReaction
  rw [relative_reaction_identity]
  have h := gradient_energy_square_completion (bracket u v) d11 d12 d21 d22
  have hb := NonabelianYangMillsGlobal.bracket_pair_bound u v
  have h1 := dot_self_nonneg d11
  have h2 := dot_self_nonneg d22
  have h3 := dot_self_nonneg (d12 + d21)
  have h4 := dot_self_nonneg (d12 - d21 + (6 : ℝ) • bracket u v)
  linarith

end
end UnifiedTheory.LayerA.NonabelianWilsonObservable
