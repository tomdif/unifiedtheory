/-
Supporting algebra for NONABELIAN_WILSON_CERTIFICATE.md.
The relative-gauge PDE, continuation, maximum principle, interval arithmetic,
and Wilson-loop assembly are analytic/code arguments, not formalized here.
-/
import UnifiedTheory.LayerA.NonabelianYangMillsGlobal

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.NonabelianWilsonCertificate
noncomputable section

open NonabelianYangMillsEnergy

def reactionOne (u v f d11 d12 d21 : Vec) : Vec :=
  (-2 : ℝ) • bracket v f + (2 : ℝ) • bracket v d21 - bracket v d12 +
    bracket u d11 + bracket v (bracket v u)

def reactionTwo (u v f d12 d21 d22 : Vec) : Vec :=
  (2 : ℝ) • bracket u f + (2 : ℝ) • bracket u d12 - bracket u d21 +
    bracket v d22 + bracket u (bracket u v)

/-- All quadratic derivative, cubic, and background-curvature terms included. -/
theorem relative_reaction_identity (u v f d11 d12 d21 d22 : Vec) :
    2 * dot u (reactionOne u v f d11 d12 d21) +
      2 * dot v (reactionTwo u v f d12 d21 d22) =
    -6 * dot (bracket u v) (d12 - d21) -
      4 * dot (bracket u v) (bracket u v) - 8 * dot f (bracket u v) := by
  simp [reactionOne, reactionTwo, dot, bracket, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem gradient_square_completion (c d11 d12 d21 d22 : Vec) :
    -2 * (dot d11 d11 + dot d12 d12 + dot d21 d21 + dot d22 d22) -
      6 * dot c (d12 - d21) - 4 * dot c c =
    -2 * dot d11 d11 - 2 * dot d22 d22 -
      dot (d12 + d21) (d12 + d21) -
      dot (d12 - d21 + (3 : ℝ) • c) (d12 - d21 + (3 : ℝ) • c) +
      5 * dot c c := by
  simp [dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Bochner reaction can be bounded without any derivative bound on e. -/
theorem relative_reaction_upper (u v f d11 d12 d21 d22 : Vec) :
    -2 * (dot d11 d11 + dot d12 d12 + dot d21 d21 + dot d22 d22) +
      (2 * dot u (reactionOne u v f d11 d12 d21) +
        2 * dot v (reactionTwo u v f d12 d21 d22)) ≤
    5 * (dot u u + dot v v) ^ 2 - 8 * dot f (bracket u v) := by
  rw [relative_reaction_identity]
  have h := gradient_square_completion (bracket u v) d11 d12 d21 d22
  have hb := NonabelianYangMillsGlobal.bracket_pair_bound u v
  have h1 := dot_self_nonneg d11
  have h2 := dot_self_nonneg d22
  have h3 := dot_self_nonneg (d12 + d21)
  have h4 := dot_self_nonneg (d12 - d21 + (3 : ℝ) • bracket u v)
  linarith

/-- Convert the intrinsic curvature and residual estimates into the scalar bound. -/
theorem scalar_reaction_bound (rate u m r cross forcing : ℝ)
    (h : rate ≤ 5 * u ^ 2 - 8 * cross - 2 * forcing)
    (hc : -cross ≤ m * u) (hf : -forcing ≤ r * Real.sqrt u) :
    rate ≤ 8 * m * u + 5 * u ^ 2 + 2 * r * Real.sqrt u := by
  linarith

def slope (m r radius : ℝ) : ℝ := 4 * m * radius + (5 / 2 : ℝ) * radius ^ 3 + r

theorem amplitude_factorization (m r e : ℝ) :
    8 * m * e ^ 2 + 5 * e ^ 4 + 2 * r * e = 2 * e * slope m r e := by
  dsimp [slope]
  ring

theorem slope_mono (m r e radius : ℝ) (hm : 0 ≤ m)
    (he : 0 ≤ e) (her : e ≤ radius) : slope m r e ≤ slope m r radius := by
  dsimp [slope]
  gcongr

/-- Strict barrier derivative at contact, using only the chosen tube radius. -/
theorem contact_strict (m r e radius epsilon rate : ℝ)
    (hm : 0 ≤ m) (he : 0 < e) (her : e ≤ radius) (heps : 0 < epsilon)
    (hrate : rate ≤ 8 * m * e ^ 2 + 5 * e ^ 4 + 2 * r * e) :
    rate < 2 * e * (slope m r radius + epsilon) := by
  rw [amplitude_factorization] at hrate
  have hmono := slope_mono m r e radius hm (le_of_lt he) her
  have hmul := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * e by positivity)
  nlinarith

/-- A strict radii polynomial supplies positive room for an affine barrier. -/
theorem tube_slack_supplies_epsilon (delta duration s radius : ℝ)
    (ht : 0 ≤ duration) (h : delta + duration * s < radius) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      delta + epsilon + duration * (s + epsilon) < radius := by
  let gap := radius - (delta + duration * s)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hden : 0 < 2 * (duration + 1) := by linarith
  refine ⟨gap / (2 * (duration + 1)), div_pos hgap hden, ?_⟩
  have heq : delta + gap / (2 * (duration + 1)) +
      duration * (s + gap / (2 * (duration + 1))) = radius - gap / 2 := by
    dsimp [gap]
    field_simp
    ring
  rw [heq]
  linarith

theorem affine_barrier_stays_in_tube (delta duration s radius epsilon t : ℝ)
    (hs : 0 ≤ s) (heps : 0 ≤ epsilon) (ht : t ≤ duration)
    (hend : delta + epsilon + duration * (s + epsilon) < radius) :
    delta + epsilon + t * (s + epsilon) < radius := by
  have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ s + epsilon by linarith)
  linarith

def rotate (c s : ℝ) (u : Vec) : Vec :=
  ![c * u 0 - s * u 1, s * u 0 + c * u 1, u 2]

/-- Example adjoint gauge rotation preserves the intrinsic pointwise norm. -/
theorem rotation_isometry (c s : ℝ) (u : Vec) (h : c ^ 2 + s ^ 2 = 1) :
    dot (rotate c s u) (rotate c s u) = dot u u := by
  have heq : dot (rotate c s u) (rotate c s u) =
      (c ^ 2 + s ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) + (u 2) ^ 2 := by
    simp [dot, rotate]
    ring
  rw [heq, h]
  dsimp [dot]
  ring

end
end UnifiedTheory.LayerA.NonabelianWilsonCertificate
