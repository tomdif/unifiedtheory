import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Wave 33 — Route D Wave 37 Certified Algebraic Cores (`D37-1..D37-6`)

Formalizes all 6 Red-Team-cleared algebraic cores from
`route_d_rg_bridge/WAVE37_OUTSIDE_THE_BOX_VORTEX_TWIST_AND_COMPLEX_PRESSURE_DYADIC.md`
(audited in `route_e_redteam/AUDIT_WAVE37D_AND_OPENAI_SPIN_KICKS_53.md`, enforcing `Patch D37-1`
for 4D Ising 3-volume domain walls `σ r³` and noting `Patch D37-2` Phragmén–Lindelöf guard):
- `D37-1`: Exact RP twist-to-electric identity & `log(1 + tanh(x/2)) ≤ x/2`.
- `D37-2`: Exact Gaussian-integer parity split & Catalan 4D 1-loop twisted tensions (`3/4 G`, `G`, `5/2 G`).
- `D37-3`: Wrapping-polymer counts (`4(r/2) = 2r`, `8(r/2) = 4r`) & exact Anti-Stokes `κ_AF h_AF = π/2`.
- `D37-4`: Exact Heat-Kernel/Wilson ratio `9π²/22 > 4.037` & horocycle disk equivalence `Re(1/z) ≥ 1/(2 r₁)`.
- `D37-5`: Conformal bottleneck `HK / W > 4.037` dominance across `d = 0.25, 0.15, 0.10`.
- `D37-6`: 4D Ising broken-phase separation `e^{-2H} < e^{-H/20}` (`H = (1/2) σ r³`, `Patch D37-1`) & `2r` Riesz scaling.

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave33D37

/-- **Core D37-1 (RP Twist-to-Electric 1-Line Identity & `log(1 + tanh(x/2)) ≤ x/2`):**
    (1) For `u ∈ (0, 1]`, `1 + (1 - u)/(1 + u) = 2/(1 + u)` and `(1 + u)² - 4 u = (1 - u)² ≥ 0`;
    (2) For every `x ≥ 0`, `Real.tanh (x / 2) = (1 - exp(-x)) / (1 + exp(-x))`,
        `1 + Real.tanh (x / 2) = 2 / (1 + exp(-x)) ≤ exp(x / 2)`,
        and `0 ≤ Real.log (1 + Real.tanh (x / 2)) ≤ x / 2`. -/
theorem routeD_w37_rp_twist_to_electric_identity :
    (∀ u : ℝ, 0 < u →
      1 + (1 - u) / (1 + u) = 2 / (1 + u) ∧
      (1 + u) ^ 2 - 4 * u = (1 - u) ^ 2 ∧
      0 ≤ (1 - u) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ x →
      Real.tanh (x / 2) = (1 - Real.exp (-x)) / (1 + Real.exp (-x)) ∧
      1 + Real.tanh (x / 2) = 2 / (1 + Real.exp (-x)) ∧
      1 + Real.tanh (x / 2) ≤ Real.exp (x / 2) ∧
      0 ≤ Real.log (1 + Real.tanh (x / 2)) ∧
      Real.log (1 + Real.tanh (x / 2)) ≤ x / 2) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have h1u : 1 + u ≠ 0 := by linarith
    refine ⟨by field_simp [h1u]; ring, by ring, sq_nonneg _⟩
  · intro x hx
    have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
    have hexp_neg_pos : 0 < Real.exp (-x) := Real.exp_pos _
    have hden_pos : 0 < 1 + Real.exp (-x) := by linarith
    have hden_ne : 1 + Real.exp (-x) ≠ 0 := ne_of_gt hden_pos
    have hcosh_pos : 0 < Real.cosh (x / 2) := Real.cosh_pos _
    have htanh_eq : Real.tanh (x / 2) = (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have hne : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by positivity
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [div_eq_div_iff hne hden_ne]
      have hL : (Real.exp (x / 2) - Real.exp (-(x / 2))) * (1 + Real.exp (-x)) =
          (Real.exp (x / 2) - Real.exp (-(x / 2))) * (Real.exp (x / 2) * Real.exp (-(x / 2)) + Real.exp (-(x / 2)) * Real.exp (-(x / 2))) := by
        rw [hinv, hmul]
      have hR : (1 - Real.exp (-x)) * (Real.exp (x / 2) + Real.exp (-(x / 2))) =
          (Real.exp (x / 2) * Real.exp (-(x / 2)) - Real.exp (-(x / 2)) * Real.exp (-(x / 2))) * (Real.exp (x / 2) + Real.exp (-(x / 2))) := by
        rw [hinv, hmul]
      rw [hL, hR]; ring
    have h1plus : 1 + Real.tanh (x / 2) = 2 / (1 + Real.exp (-x)) := by
      rw [htanh_eq]; field_simp [hden_ne]; ring
    have hle_exp : 1 + Real.tanh (x / 2) ≤ Real.exp (x / 2) := by
      rw [h1plus, div_le_iff₀ hden_pos]
      have hprod : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq : 0 ≤ (Real.exp (x / 2) - 1) ^ 2 := sq_nonneg _
      have h2 : 2 * Real.exp (x / 2) ≤ Real.exp (x / 2) ^ 2 + 1 := by linarith [hsq]
      have hmul_pos := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-(x / 2))))
      have ha : 2 * Real.exp (x / 2) * Real.exp (-(x / 2)) = 2 := by
        rw [mul_assoc, ← Real.exp_add]; simp
      have hb : (Real.exp (x / 2) ^ 2 + 1) * Real.exp (-(x / 2)) = Real.exp (x / 2) * (1 + Real.exp (-x)) := by
        rw [mul_add, hprod]
        have hc : Real.exp (x / 2) ^ 2 * Real.exp (-(x / 2)) = Real.exp (x / 2) := by
          rw [sq, mul_assoc, ← Real.exp_add]; simp
        linarith [hc]
      linarith
    have hge1 : 1 ≤ 1 + Real.tanh (x / 2) := by
      rw [h1plus, one_le_div hden_pos]
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + Real.tanh (x / 2)) := Real.log_nonneg hge1
    have hlog_le : Real.log (1 + Real.tanh (x / 2)) ≤ x / 2 := by
      have h := Real.log_le_log (by linarith : 0 < 1 + Real.tanh (x / 2)) hle_exp
      rwa [Real.log_exp] at h
    exact ⟨htanh_eq, h1plus, hle_exp, hlog_nn, hlog_le⟩

/-- **Core D37-2 (Exact Gaussian-Integer Parity Split & Catalan 4D 1-Loop Twisted Tensions):**
    Certifies `S₀ = 1/16, S₂ = 3/16, S₁ = 3/8`, `S₀ + 2 S₁ + S₂ = 1`, `Z_PA/Z_PP = -1/8`,
    `Z_AA/Z_PP = -1/2`, and with `Z_PP = (2/3) π² G`:
    `c_{O(2)} = (3/4) G`, `c_{AA} = G`, and `c_{SU(2)} = 2 c_{O(2)} + c_{AA} = (5/2) G = (10/3) c_{O(2)}`. -/
theorem routeD_w37_gaussian_integer_catalan_tensions (G : ℝ) :
    let S0 : ℝ := 1 / 16
    let S2 : ℝ := 3 / 16
    let S1 : ℝ := 3 / 8
    let rPA := S0 - S2
    let rAA := S0 + S2 - 2 * S1
    let ZPP := (2 / 3 : ℝ) * Real.pi ^ 2 * G
    let cO2 := ((1 - rPA) * ZPP) / Real.pi ^ 2
    let cAA := ((1 - rAA) * ZPP) / Real.pi ^ 2
    let cSU2 := 2 * cO2 + cAA
    (S0 + 2 * S1 + S2 = 1) ∧
    (S0 + S2 = 1 / 4) ∧
    (rPA = -(1 / 8)) ∧
    (rAA = -(1 / 2)) ∧
    (cO2 = (3 / 4) * G) ∧
    (cAA = G) ∧
    (cSU2 = (5 / 2) * G) ∧
    (cSU2 = (10 / 3) * cO2) := by
  dsimp only
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · field_simp [hpi_ne]; ring
  · field_simp [hpi_ne]; ring
  · field_simp [hpi_ne]; ring
  · field_simp [hpi_ne]; ring

/-- **Core D37-3 (Wrapping-Polymer Counts & Exact Anti-Stokes `κ_AF h_AF = π/2`):**
    (1) For every `m : ℕ` (`r = 2m`), `4 * m = 2 * (2 * m)` plaquettes and `8 * m = 4 * (2 * m)` links;
    (2) Exact Anti-Stokes identity `κ_AF * h_AF = (3 π² / 11) * (11 / (6 π)) = π / 2`;
    (3) Explicit rational bracket `583/1000 < h_AF < 584/1000`. -/
theorem routeD_w37_wrapping_count_and_antistokes_pi_half :
    (∀ m : ℕ, 4 * m = 2 * (2 * m) ∧ 8 * m = 4 * (2 * m)) ∧
    ((3 * Real.pi ^ 2 / 11) * (11 / (6 * Real.pi)) = Real.pi / 2) ∧
    ((583 : ℝ) / 1000 < 11 / (6 * Real.pi)) ∧
    (11 / (6 * Real.pi) < (584 : ℝ) / 1000) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨fun m => ⟨by ring, by ring⟩, ?_, ?_, ?_⟩
  · field_simp [hpi_ne]; ring
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * Real.pi)]; linarith
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * Real.pi)]; linarith

/-- **Core D37-4 (Exact Heat-Kernel/Wilson Ratio `9π²/22 > 4.037` & Horocycle Equivalence):**
    (1) `(6 * (3 π² / 11)) / 4 = 9 π² / 22`, with `4037/1000 < 9 π² / 22 < 4038/1000`;
    (2) Exact horocycle disk equivalence: for `x > 0, r₁ > 0` and any `y : ℝ`,
        `(x - r₁)² + y² ≤ r₁² ↔ x² + y² ≤ 2 r₁ x ↔ 1 / (2 r₁) ≤ x / (x² + y²)`. -/
theorem routeD_w37_hk_wilson_ratio_and_horocycle :
    ((6 * (3 * Real.pi ^ 2 / 11)) / 4 = 9 * Real.pi ^ 2 / 22) ∧
    ((4037 : ℝ) / 1000 < 9 * Real.pi ^ 2 / 22) ∧
    (9 * Real.pi ^ 2 / 22 < (4038 : ℝ) / 1000) ∧
    (∀ x y r1 : ℝ, 0 < x → 0 < r1 →
      ((x - r1) ^ 2 + y ^ 2 ≤ r1 ^ 2 ↔ x ^ 2 + y ^ 2 ≤ 2 * r1 * x) ∧
      (x ^ 2 + y ^ 2 ≤ 2 * r1 * x ↔ 1 / (2 * r1) ≤ x / (x ^ 2 + y ^ 2))) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨by ring, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · intro x y r1 hx hr1
    have hxy_pos : 0 < x ^ 2 + y ^ 2 := by positivity
    have h2r_pos : 0 < 2 * r1 := by positivity
    constructor
    · constructor <;> intro h <;> nlinarith
    · rw [div_le_div_iff₀ h2r_pos hxy_pos]
      constructor <;> intro h <;> linarith

/-- **Core D37-5 (Conformal Bottleneck `> 4.037×` Heat-Kernel Dominance):**
    Certifies exact rational HK/Wilson rate dominance `> 4037/1000` across all three
    conformal crossover necks `d = 0.25, 0.15, 0.10` plus `W36` right-half strip-cut
    ratio `3662024 / 4000000 > 9155 / 10000`. -/
theorem routeD_w37_conformal_bottleneck_hk_dominance :
    ((4037 : ℝ) / 1000 < (728221 / 1000000) / (180366 / 1000000)) ∧
    ((4037 : ℝ) / 1000 < (34283 / 1000000) / (8491 / 1000000)) ∧
    ((4037 : ℝ) / 1000 < (11309 / 10000000) / (2801 / 10000000)) ∧
    ((9155 : ℝ) / 10000 < (3662024 : ℝ) / 4000000) := by
  norm_num

/-- **Core D37-6 (4D Ising Broken-Phase Separation [`Patch D37-1`: 3-Volume `σ r³`] & `2r` Riesz Scaling):**
    (1) In 4D Ising (`Obs W37-1B`, `Patch D37-1`), codim-1 domain walls have 3-volume
        `(1/2) σ r³` on `(r/2, r, r, ∞)` and `σ r³` on `(r, r, r, ∞)`:
        for `H := (1/2) σ r³ > 0`, `σ r³ = 2 H`, `2 - 1/20 = 39/20 > 0`, and `exp(-2 H) < exp(-H/20)`;
    (2) Exact unmatched Fisher-zero 1D-line Riesz cost (`Obs W37-2C`): `r⁴ * (2 / r³) = 2 r` for `r ≠ 0`. -/
theorem routeD_w37_ising_broken_phase_and_2r_riesz :
    ((2 : ℝ) - 1 / 20 = 39 / 20) ∧
    (∀ σ r : ℝ, 0 < σ → 0 < r →
      let H := (1 / 2 : ℝ) * σ * r ^ 3
      σ * r ^ 3 = 2 * H ∧
      0 < H ∧
      Real.exp (-2 * H) < Real.exp (-H / 20)) ∧
    (∀ r : ℝ, r ≠ 0 → r ^ 4 * (2 / r ^ 3) = 2 * r) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro σ r hσ hr
    dsimp only
    have hH : 0 < (1 / 2 : ℝ) * σ * r ^ 3 := by positivity
    refine ⟨by ring, hH, ?_⟩
    exact Real.exp_lt_exp.mpr (by linarith)
  · intro r hr
    field_simp [hr]

#print axioms routeD_w37_rp_twist_to_electric_identity
#print axioms routeD_w37_gaussian_integer_catalan_tensions
#print axioms routeD_w37_wrapping_count_and_antistokes_pi_half
#print axioms routeD_w37_hk_wilson_ratio_and_horocycle
#print axioms routeD_w37_conformal_bottleneck_hk_dominance
#print axioms routeD_w37_ising_broken_phase_and_2r_riesz

end SwarmWave33D37
