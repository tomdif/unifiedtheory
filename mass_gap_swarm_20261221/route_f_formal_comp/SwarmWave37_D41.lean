import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Wave 37 — Route D Wave 41 Certified Algebraic & Analytic Cores (`D41-1..D41-6`)

Formalizes all 6 Red-Team-cleared cores from
`route_d_rg_bridge/WAVE41_SINGLE_DOUBLING_AND_TORELON_AUDIT_OF_MOVING_LEGENDRE.md`
(audited `FULL PASS` / `GREEN-LIT` in `route_e_redteam/AUDIT_WAVE20B_41D_AND_64_65.md`):
- `D41-1`: `#63` single-doubling rationals (`(1 - 1/2)^3 = 1/8`, `(1 - 1/4)^3 = 27/64`,
  `16/15 < 64/27 < 8`).
- `D41-2`: Exact quadratic completion envelope `a x - b x² = a²/(4b) - b (x - a/(2b))² ≤ a²/(4b)`
  for `b > 0` (driving uniform-in-`t` torelon bounds in `#64` and `#65`).
- `D41-3`: Exact `t`-cancellation `2 t² c_σ (k / (α₀ t))² = (2 c_σ / α₀²) k²`, with `#64` constant
  `2 / 4² = 1 / 8` and `#65` constant `2 / (57/10)² = 200 / 3249`.
- `D41-4`: Exact integer certificate (`55² + 9² = 3106`, `55² + 18² = 3349`,
  `5500² · 3106 > (49² · 3349 - 50² · 3106 - 55²)² = 272924²`) AND real square-root proof of
  the Bernstein ratio `((55 + √3106) / 9) / ((55 + √3349) / 18) > 196 / 100`.
- `D41-5`: Center-neutral positivity: `0 ≤ Q₀ ≤ S₀ → (1 + S₀)² ≥ 1 + 2 S₀ ≥ 1 + Q₀ > 0` and
  `0 ≤ 1 - (1 + Q₀) / (1 + S₀)² < 1`.
- `D41-6`: Exact odd step-function Legendre moments `a_{2r+1}^{step} = (-1)^r (2r)! / (4^r (r!)² (4r+4))`
  evaluated at `r = 0..4` (`1/4, -1/16, 1/32, -5/256, 7/512`), PLUS direct `intervalIntegral`
  verification of `(1/2) ∫₀¹ P_{2r+1}(s) ds` for `P₁, P₃, P₅` (`1/4, -1/16, 1/32`).

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave37D41

open Real MeasureTheory intervalIntegral

/-- **Core D41-1 (`#63` Single-Doubling Rational Constants):**
    `(1 - 1/2)^3 = 1/8`, `(1 - 1/4)^3 = 27/64`, their reciprocals are `8` and `64/27`,
    and `16/15 < 64/27 < 8`. -/
theorem routeD_w41_single_doubling_rationals :
    ((1 - 1 / 2 : ℝ) ^ 3 = 1 / 8) ∧
    ((1 - 1 / 4 : ℝ) ^ 3 = 27 / 64) ∧
    ((1 : ℝ) / (1 / 8 : ℝ) = 8) ∧
    ((1 : ℝ) / (27 / 64 : ℝ) = 64 / 27) ∧
    ((16 / 15 : ℝ) < 64 / 27) ∧
    ((64 / 27 : ℝ) < 8) := by
  norm_num

/-- **Core D41-2 (Exact Quadratic Completion Envelope):**
    For all `a, b, x : ℝ` with `b > 0`,
    `a x - b x² = a² / (4 b) - b (x - a / (2 b))² ≤ a² / (4 b)`,
    with exact equality at `x = a / (2 b)`. -/
theorem routeD_w41_quadratic_completion_envelope (a b : ℝ) (hb : 0 < b) :
    (∀ x : ℝ, a * x - b * x ^ 2 = a ^ 2 / (4 * b) - b * (x - a / (2 * b)) ^ 2) ∧
    (∀ x : ℝ, a * x - b * x ^ 2 ≤ a ^ 2 / (4 * b)) ∧
    (a * (a / (2 * b)) - b * (a / (2 * b)) ^ 2 = a ^ 2 / (4 * b)) := by
  have hbne : b ≠ 0 := ne_of_gt hb
  have hid : ∀ x : ℝ, a * x - b * x ^ 2 = a ^ 2 / (4 * b) - b * (x - a / (2 * b)) ^ 2 := by
    intro x; field_simp [hbne]; ring
  refine ⟨hid, ?_, ?_⟩
  · intro x
    rw [hid x]
    have hsq : 0 ≤ b * (x - a / (2 * b)) ^ 2 := by positivity
    linarith
  · rw [hid (a / (2 * b))]
    ring

/-- **Core D41-3 (Exact `t`-Cancellation on `#64` and `#65` Sliding Windows):**
    For `t ≠ 0` and `α₀ ≠ 0`, `2 t² c_σ (k / (α₀ t))² = (2 c_σ / α₀²) k²`,
    with `#64` constant `2 / 4² = 1 / 8` and `#65` constant `2 / (57 / 10)² = 200 / 3249`. -/
theorem routeD_w41_exact_t_cancellation :
    (∀ t cσ α₀ k : ℝ, t ≠ 0 → α₀ ≠ 0 →
      2 * t ^ 2 * cσ * (k / (α₀ * t)) ^ 2 = (2 * cσ / α₀ ^ 2) * k ^ 2) ∧
    ((2 : ℝ) / (4 : ℝ) ^ 2 = 1 / 8) ∧
    ((2 : ℝ) / (57 / 10 : ℝ) ^ 2 = 200 / 3249) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro t cσ α₀ k ht hα
  field_simp [ht, hα]

/-- **Core D41-4 (Exact Integer Certificate & Real Square-Root Proof for Bernstein Ratio `> 1.96`):**
    `55² + 9² = 3106`, `55² + 18² = 3349`, `49² · 3349 - 50² · 3106 - 55² = 272924`,
    `272924² < 5500² · 3106`, and consequently
    `((55 + √3106) / 9) / ((55 + √3349) / 18) > 196 / 100`. -/
theorem routeD_w41_bernstein_ratio_cert :
    ((55 : ℤ) ^ 2 + 9 ^ 2 = 3106) ∧
    ((55 : ℤ) ^ 2 + 18 ^ 2 = 3349) ∧
    ((49 : ℤ) ^ 2 * 3349 - 50 ^ 2 * 3106 - 55 ^ 2 = 272924) ∧
    ((272924 : ℤ) ^ 2 < 5500 ^ 2 * 3106) ∧
    ((196 / 100 : ℝ) < ((55 + Real.sqrt 3106) / 9) / ((55 + Real.sqrt 3349) / 18)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hs1 : 0 < Real.sqrt 3106 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 3349 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1 : (Real.sqrt 3106) ^ 2 = 3106 := Real.sq_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 3349) ^ 2 = 3349 := Real.sq_sqrt (by norm_num)
  have hden : 0 < (55 + Real.sqrt 3349) / 18 := by positivity
  rw [lt_div_iff₀ hden]
  -- Reduce to `49 * √3349 < 55 + 50 * √3106`
  have hstep1 : (272924 : ℝ) < 5500 * Real.sqrt 3106 := by
    nlinarith [sq_nonneg (5500 * Real.sqrt 3106 - 272924)]
  have hstep2 : 49 * Real.sqrt 3349 < 55 + 50 * Real.sqrt 3106 := by
    nlinarith [sq_nonneg (55 + 50 * Real.sqrt 3106 - 49 * Real.sqrt 3349)]
  linarith

/-- **Core D41-5 (Center-Neutral Positivity):**
    For all `0 ≤ Q₀ ≤ S₀`, `(1 + S₀)² ≥ 1 + 2 S₀ ≥ 1 + Q₀ > 0`, and hence
    `F^{(0)} := 1 - (1 + Q₀) / (1 + S₀)²` satisfies `0 ≤ F^{(0)} < 1`. -/
theorem routeD_w41_center_neutral_positivity (S₀ Q₀ : ℝ) (hQ : 0 ≤ Q₀) (hQS : Q₀ ≤ S₀) :
    1 + 2 * S₀ ≤ (1 + S₀) ^ 2 ∧
    1 + Q₀ ≤ 1 + 2 * S₀ ∧
    0 ≤ 1 - (1 + Q₀) / (1 + S₀) ^ 2 ∧
    1 - (1 + Q₀) / (1 + S₀) ^ 2 < 1 := by
  have hS : 0 ≤ S₀ := le_trans hQ hQS
  have hden : 0 < (1 + S₀) ^ 2 := by positivity
  have hnum : 0 < 1 + Q₀ := by linarith
  have h1 : 1 + 2 * S₀ ≤ (1 + S₀) ^ 2 := by nlinarith
  have h2 : 1 + Q₀ ≤ 1 + 2 * S₀ := by linarith
  have hle1 : (1 + Q₀) / (1 + S₀) ^ 2 ≤ 1 := (div_le_one hden).mpr (le_trans h2 h1)
  have hpos : 0 < (1 + Q₀) / (1 + S₀) ^ 2 := div_pos hnum hden
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- Closed-form odd step-function Legendre moments `a_{2r+1}^{step}`. -/
noncomputable def aStep (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r * ((Nat.factorial (2 * r) : ℝ) /
    ((4 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2 * (4 * (r : ℝ) + 4)))

/-- **Core D41-6 (Exact Odd Step-Function Legendre Moments & Direct Integrals):**
    (1) Closed-form evaluations `aStep r` for `r = 0..4` equal `1/4, -1/16, 1/32, -5/256, 7/512`;
    (2) Direct `intervalIntegral` verification that `(1/2) ∫₀¹ P_{2r+1}(s) ds` equals
        `1/4, -1/16, 1/32` for the explicit Legendre polynomials `P₁, P₃, P₅`. -/
theorem routeD_w41_odd_step_legendre_moments :
    (aStep 0 = 1 / 4 ∧ aStep 1 = -1 / 16 ∧ aStep 2 = 1 / 32 ∧
      aStep 3 = -5 / 256 ∧ aStep 4 = 7 / 512) ∧
    ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, s) = 1 / 4) ∧
    ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * (5 * s ^ 3 - 3 * s)) = -1 / 16) ∧
    ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1,
      (1 / 8 : ℝ) * (63 * s ^ 5 - 70 * s ^ 3 + 15 * s)) = 1 / 32) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold aStep
    norm_num [Nat.factorial]
  · have h : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
      simp [integral_id]
    rw [h]; norm_num
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (5 / 8 : ℝ) * x ^ 4 - (3 / 4 : ℝ) * x ^ 2)
          ((1 / 2 : ℝ) * (5 * s ^ 3 - 3 * s)) s := by
      intro s _
      have hd := ((hasDerivAt_pow 4 s).const_mul (5 / 8 : ℝ)).sub
        ((hasDerivAt_pow 2 s).const_mul (3 / 4 : ℝ))
      convert hd using 1; ring
    have hcont : Continuous (fun s : ℝ => (1 / 2 : ℝ) * (5 * s ^ 3 - 3 * s)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun x : ℝ => (63 / 48 : ℝ) * x ^ 6 - (70 / 32 : ℝ) * x ^ 4 + (15 / 16 : ℝ) * x ^ 2)
          ((1 / 8 : ℝ) * (63 * s ^ 5 - 70 * s ^ 3 + 15 * s)) s := by
      intro s _
      have hd := (((hasDerivAt_pow 6 s).const_mul (63 / 48 : ℝ)).sub
        ((hasDerivAt_pow 4 s).const_mul (70 / 32 : ℝ))).add
        ((hasDerivAt_pow 2 s).const_mul (15 / 16 : ℝ))
      convert hd using 1; ring
    have hcont : Continuous (fun s : ℝ => (1 / 8 : ℝ) * (63 * s ^ 5 - 70 * s ^ 3 + 15 * s)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num

end SwarmWave37D41

#print axioms SwarmWave37D41.routeD_w41_single_doubling_rationals
#print axioms SwarmWave37D41.routeD_w41_quadratic_completion_envelope
#print axioms SwarmWave37D41.routeD_w41_exact_t_cancellation
#print axioms SwarmWave37D41.routeD_w41_bernstein_ratio_cert
#print axioms SwarmWave37D41.routeD_w41_center_neutral_positivity
#print axioms SwarmWave37D41.routeD_w41_odd_step_legendre_moments
