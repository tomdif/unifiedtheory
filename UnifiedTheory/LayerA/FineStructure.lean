/-
  LayerA/FineStructure.lean — The electromagnetic coupling constant.

  From g²(M_P) = 1 (defined: naturalCoupling := 1, physics motivation in
  CouplingUnification.lean) and sin²θ_W = 3/8 (DERIVED from anomaly
  cancellation + charge consistency):
    α_em(M_P) = g² × sin²θ_W / (4π) = 3/(32π) ≈ 1/33.5

  The sin²θ_W = 3/8 IS derived. The g² = 1 is a definition, not a theorem.

  For α_em at low energy (~1/137), standard one-loop RG running is needed.
  The running from M_P to M_Z uses the SM beta functions (which depend on
  the derived matter content: 3 generations, charges as derived).

  CORRECTION (2026-11-09): SU(2) is asymptotically free (b₂ = 19/6 > 0), so
  running DOWN from M_P lowers 1/α₂:
    1/α₂(M_Z) = 4π − 19·39/(12π) ≈ −7.1 < 0.
  The boundary condition g²(M_P) = 1 therefore puts a one-loop pole
  above M_Z (after 48π²/19 ≈ 24.9 of the 39 e-foldings). An earlier version
  of this file used the opposite sign (≈ 32.2, "matches experiment to ~9%");
  that claim was wrong and is withdrawn. See
  GAUGE_AND_ALPHA_GATES_2026-10-25.md.

  Zero sorry. Zero custom axioms.
-/

import UnifiedTheory.LayerA.CouplingUnification
import UnifiedTheory.LayerA.AnomalyConstraints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace UnifiedTheory.LayerA.FineStructure

open CouplingUnification AnomalyConstraints

/-! ## α_em at unification: a pure prediction -/

/-- The electromagnetic coupling at the Planck scale.
    α_em(M_P) = g² × sin²θ_W / (4π) = 1 × (3/8) / (4π) = 3/(32π).
    Uses: g² = 1 (DEFINED in naturalCoupling, physics motivation: lattice action),
    sin²θ_W = 3/8 (DERIVED from anomaly cancellation + charge consistency).
    Numerically: ≈ 0.0299 ≈ 1/33.5. -/
noncomputable def alpha_em_planck : ℝ := 3 / (32 * Real.pi)

/-- α_em(M_P) is positive. -/
theorem alpha_em_planck_pos : 0 < alpha_em_planck := by
  unfold alpha_em_planck; positivity

/-- **DERIVED: α_em = g²·sin²θ_W/(4π) at unification.**
    Uses g² = naturalCoupling = 1 and sin²θ_W ratio = 3/8. -/
theorem alpha_em_from_framework :
    (naturalCoupling : ℝ) * (3/8) / (4 * Real.pi) = alpha_em_planck := by
  unfold naturalCoupling alpha_em_planck
  ring

/-- **DERIVED: 1/α_em(M_P) = 32π/3.**
    The inverse fine structure constant at the Planck scale. -/
noncomputable def inv_alpha_em_planck : ℝ := 32 * Real.pi / 3

theorem inv_alpha_em_eq : inv_alpha_em_planck = 1 / alpha_em_planck := by
  unfold inv_alpha_em_planck alpha_em_planck; field_simp

/-! ## The SU(2) coupling at M_Z -/

/-- The inverse SU(2) fine structure constant at M_Z.
    1/α₂(M_Z) = 1/α₂(M_P) − b₂/(2π) × N_e
    = 4π − (19/6)/(2π) × 39
    = 4π − 19×39/(12π).

    Sign: with β(g) = −b₂ g³/(16π²) and b₂ > 0 (asymptotic freedom), the
    coupling grows toward the infrared, so the inverse coupling DECREASES
    when running down from M_P to M_Z.

    This uses:
    - g₂²(M_P) = 1 → α₂(M_P) = 1/(4π) → 1/α₂(M_P) = 4π
    - SM one-loop beta coefficient b₂ = 19/6
    - N_e = 39 e-foldings from M_P to M_Z

    The beta coefficient 19/6 follows from the DERIVED matter content:
    3 generations of fermions + 1 Higgs doublet give
    b₂ = 22/3 - 4/3 × n_generations - 1/6 × n_Higgs
       = 22/3 - 4 - 1/6 = 22/3 - 25/6 = 44/6 - 25/6 = 19/6. -/
noncomputable def inv_alpha_2_MZ : ℝ := 4 * Real.pi - 19 * 39 / (12 * Real.pi)

/-- **Honest negative.** With g₂²(M_P) = 1 the one-loop SU(2) inverse coupling
    at M_Z is NEGATIVE: the perturbative running hits a pole before reaching
    M_Z. The boundary condition g² = 1 at M_P is incompatible with a
    perturbative SU(2) at the electroweak scale. -/
theorem inv_alpha_2_MZ_neg : inv_alpha_2_MZ < 0 := by
  unfold inv_alpha_2_MZ
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : Real.pi < 3.15 := Real.pi_lt_d2
  have key : 4 * Real.pi - 19 * 39 / (12 * Real.pi)
      = (48 * Real.pi ^ 2 - 741) / (12 * Real.pi) := by
    field_simp; ring
  rw [key]
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith

/-- One-loop inverse SU(2) coupling after running `N` e-foldings down from
    M_P with g₂²(M_P) = 1. -/
noncomputable def inv_alpha_2_run (N : ℝ) : ℝ := 4 * Real.pi - 19 * N / (12 * Real.pi)

theorem inv_alpha_2_run_MZ : inv_alpha_2_run 39 = inv_alpha_2_MZ := by
  unfold inv_alpha_2_run inv_alpha_2_MZ; ring

/-- The one-loop pole sits at N⋆ = 48π²/19 e-foldings below M_P. -/
theorem inv_alpha_2_run_pole : inv_alpha_2_run (48 * Real.pi ^ 2 / 19) = 0 := by
  unfold inv_alpha_2_run
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- The pole is reached strictly before M_Z (N⋆ < 39). -/
theorem inv_alpha_2_pole_before_MZ : 48 * Real.pi ^ 2 / 19 < 39 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : Real.pi < 3.15 := Real.pi_lt_d2
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

/-- The SU(2) beta coefficient from matter content.
    b₂ = 22/3 - 4/3·N_g - 1/6·n_H = 22/3 - 4 - 1/6 = 19/6.
    N_g = 3 (DERIVED), n_H = 1 (ASSUMED: minimal Higgs sector).
    The formula structure is standard one-loop QFT, not derived here. -/
theorem su2_beta_from_matter :
    (22 : ℝ)/3 - 4/3 * 3 - 1/6 * 1 = 19/6 := by norm_num

/-- The SU(3) beta coefficient from matter content.
    b₃ = 11 - 2/3·2·N_g = 11 - 4 = 7.
    N_g = 3 (DERIVED), 2 colored flavors per generation (from N_w = 2, DERIVED).
    The formula structure is standard one-loop QFT, not derived here. -/
theorem su3_beta_from_matter :
    (11 : ℝ) - 2/3 * 2 * 3 = 7 := by norm_num

/-! ## α_em at M_Z (with RG running) -/

-- α_em(M_Z) = α₂(M_Z) × sin²θ_W(M_Z).
-- sin²θ_W(M_Z) ≈ 0.231 after RG running from 3/8 at M_P.
-- The running requires the U(1) coupling (different origin: dressing sector).
-- With g²(M_P) = 1 the one-loop value is 1/α₂(M_Z) ≈ −7.1 (inv_alpha_2_MZ_neg):
-- no perturbative prediction exists. Experiment: 1/α₂(M_Z) ≈ 29.5.
-- The previously quoted "≈ 32.2, within 9%" came from a sign error.

/-! ## Complete coupling summary -/

/-- **Coupling constant summary.**

    What IS computed here (inputs clearly labeled):
    (1) α_em(M_P) = 3/(32π) (from g²=1 [DEFINED] and sin²θ_W=3/8 [DERIVED])
    (2) β₂ = 19/6 (from N_g=3 [DERIVED] and n_H=1 [ASSUMED])
    (3) β₃ = 7 (from N_g=3 [DERIVED] and N_c=3 [DERIVED])
    (4) 1/α₂(M_Z) = 4π−19×39/(12π) < 0 (one-loop RG [STANDARD QFT FORMULA]):
        the g²(M_P)=1 boundary condition FAILS to reach M_Z perturbatively

    What REQUIRES additional input:
    (5) sin²θ_W(M_Z) ≈ 0.231 (needs U(1) RG, different origin)
    (6) α_em(M_Z) ≈ 1/128 (needs step 5)
    (7) α_em(0) ≈ 1/137 (needs QED vacuum polarization) -/
theorem fine_structure_summary :
    -- α_em(M_P) = 3/(32π) (from definition g²=1 and derived sin²θ_W=3/8)
    (alpha_em_planck = 3 / (32 * Real.pi))
    -- β₂ from N_g=3 (derived) + n_H=1 (assumed)
    ∧ ((22:ℝ)/3 - 4/3 * 3 - 1/6 * 1 = 19/6)
    -- β₃ from N_g=3, N_c=3 (both derived)
    ∧ ((11:ℝ) - 2/3 * 2 * 3 = 7)
    -- 1/α₂(M_Z) is negative: one-loop pole above M_Z (honest negative)
    ∧ (inv_alpha_2_MZ < 0)
    -- α_em(M_P) is positive
    ∧ (0 < alpha_em_planck) := by
  exact ⟨rfl, su2_beta_from_matter, su3_beta_from_matter,
         inv_alpha_2_MZ_neg, alpha_em_planck_pos⟩

end UnifiedTheory.LayerA.FineStructure
