import Mathlib.Tactic

/-!
# Wave 37 — Route D Wave 42 Certified Algebraic Cores (`D42-1..D42-6`, Incl. `Patch D42-3`)

Formalizes all 6 Red-Team-cleared cores from
`route_d_rg_bridge/WAVE42_ENDPOINT_66_67_AND_POINCARE_SCALE_BRIDGE.md`
(audited `PROVED UNCONDITIONAL` / `GREEN-LIT` in
`route_e_redteam/AUDIT_WAVE42D_AND_60_61_66.md`, INCLUDING Route E Wave 52's mandatory
`Patch D42-3` `1:2:2:2` aspect-ratio constants `2688, 10752, 112/3` for `WILSON_SPARSE_PURITY`!):
- `D42-1`: `#66` Eq. (5) jump algebra `((2 j + 1) a)² / (2 j + 1) = (2 j + 1) a²`.
- `D42-2`: `#67 -> #66` exact rational rate boosts `(111/1000)/(60/1000) = 37/20` and
  `(218/1000)/(60/1000) = 109/30`.
- `D42-3`: `Thm W42-2A(a)` Kogut–Susskind spectral algebra: for `κ_E, γ, λ₄ > 0`,
  `2 / γ ≤ 2 κ_E γ / λ₄ ↔ λ₄ / κ_E ≤ γ²`.
- `D42-4`: `Thm W42-2A(b)` exact `(x + 1)` cancellation `(x² - 1) / ((x + 1)/(x - 1)) = (x - 1)²`
  for `x > 1`, PLUS `Lemma W42-2A.0` exact `3 × 3` `S³` cross-Hessian matrix identity
  `A(X)ᵀ A(X) = A(X) A(X)ᵀ = I₃ - x⃗ x⃗ᵀ` and unit operator-norm contraction
  `‖A(X) v‖₂² = ‖v‖₂² - (x⃗ · v)² ≤ ‖v‖₂²`.
- `D42-5`: `Thm W42-2A(b)` discrete-time free-scalar saturation identity
  `((x² - 1) / x) / ((x - 1)² / x) = (x + 1) / (x - 1)` for `x > 1`.
- `D42-6`: `Thm W42-2B` exact non-asymptotic Combes–Thomas constants for BOTH `1:1:1:1`
  (`336, 1344, 288, 14/3`) AND Route E Wave 52's **`Patch D42-3`** `1:2:2:2` aspect ratio
  (`2688, 10752, 288, 112/3 = 8 · 14/3`), plus the exact algebraic cancellation yielding
  `14 b / (3 L ℓ²)` and `112 b / (3 L ℓ²)`.

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave37D42

/-- **Core D42-1 (`#66` Eq. 5 Jump Algebra):**
    For every `j : ℕ` and `a : ℝ` (and `q : ℚ`),
    `((2 j + 1) a)² / (2 j + 1) = (2 j + 1) a²`. -/
theorem routeD_w42_endpoint_jump_algebra :
    (∀ (j : ℕ) (a : ℝ), ((2 * (j : ℝ) + 1) * a) ^ 2 / (2 * (j : ℝ) + 1) =
      (2 * (j : ℝ) + 1) * a ^ 2) ∧
    (∀ (j : ℕ) (q : ℚ), ((2 * (j : ℚ) + 1) * q) ^ 2 / (2 * (j : ℚ) + 1) =
      (2 * (j : ℚ) + 1) * q ^ 2) := by
  constructor
  · intro j a
    have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hpos]
  · intro j q
    have hpos : (0 : ℚ) < 2 * (j : ℚ) + 1 := by positivity
    field_simp [ne_of_gt hpos]

/-- **Core D42-2 (`#67 -> #66` Exact Rational Rate Boosts):**
    `(111/1000) / (60/1000) = 37/20` and `(218/1000) / (60/1000) = 109/30`. -/
theorem routeD_w42_angular_rate_boosts :
    ((111 / 1000 : ℝ) / (60 / 1000 : ℝ) = 37 / 20) ∧
    ((218 / 1000 : ℝ) / (60 / 1000 : ℝ) = 109 / 30) ∧
    ((111 / 1000 : ℚ) / (60 / 1000 : ℚ) = 37 / 20) ∧
    ((218 / 1000 : ℚ) / (60 / 1000 : ℚ) = 109 / 30) := by
  norm_num

/-- **Core D42-3 (`Thm W42-2A(a)` Kogut–Susskind Spectral Algebra):**
    For all `κ_E, γ, λ₄ > 0`, `2 / γ ≤ 2 κ_E γ / λ₄ ↔ λ₄ / κ_E ≤ γ²`,
    and hence `2 / γ ≤ 2 κ_E γ / λ₄ → √(λ₄ / κ_E) ≤ γ`. -/
theorem routeD_w42_ks_spectral_algebra
    (κE γ lam4 : ℝ) (hκ : 0 < κE) (hγ : 0 < γ) (hlam : 0 < lam4) :
    (2 / γ ≤ 2 * κE * γ / lam4 ↔ lam4 / κE ≤ γ ^ 2) ∧
    (2 / γ ≤ 2 * κE * γ / lam4 → Real.sqrt (lam4 / κE) ≤ γ) := by
  have hiff : 2 / γ ≤ 2 * κE * γ / lam4 ↔ lam4 / κE ≤ γ ^ 2 := by
    rw [div_le_div_iff₀ hγ hlam, div_le_iff₀ hκ]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff, ?_⟩
  intro h
  have hsq : lam4 / κE ≤ γ ^ 2 := hiff.mp h
  calc Real.sqrt (lam4 / κE)
      ≤ Real.sqrt (γ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = γ := Real.sqrt_sq (le_of_lt hγ)

/-- Explicit `3 × 3` `S³` cross-Hessian matrix `A(X)_{ab} = x₀ δ_{ab} + ∑_k ε_{abk} x_k`
    for `X = x₀ I + i x⃗ · σ⃗ ∈ SU(2) ≅ S³`. -/
def s3CrossHess (x₀ x₁ x₂ x₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ x₀,  x₃, -x₂;
     -x₃,  x₀,  x₁;
      x₂, -x₁,  x₀]

/-- **Core D42-4 (`Thm W42-2A(b)` Exact `(x + 1)` Cancellation & `Lemma W42-2A.0` `S³` Identity):**
    (1) For all `x > 1`, `(x² - 1) / ((x + 1) / (x - 1)) = (x - 1)²`;
    (2) For all `(x₀, x₁, x₂, x₃) ∈ S³` (`x₀² + x₁² + x₂² + x₃² = 1`),
        `A(X)ᵀ A(X) = I₃ - x⃗ x⃗ᵀ` and `A(X) A(X)ᵀ = I₃ - x⃗ x⃗ᵀ`;
    (3) Exact unit operator-norm bound: for every `v : Fin 3 → ℝ`,
        `‖A(X) v‖₂² = ‖v‖₂² - (x⃗ · v)² ≤ ‖v‖₂²`. -/
theorem routeD_w42_x_plus_1_cancel_and_s3_hessian :
    (∀ x : ℝ, 1 < x → (x ^ 2 - 1) / ((x + 1) / (x - 1)) = (x - 1) ^ 2) ∧
    (∀ x₀ x₁ x₂ x₃ : ℝ, x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1 →
      let A := s3CrossHess x₀ x₁ x₂ x₃
      let xv : Fin 3 → ℝ := ![x₁, x₂, x₃]
      (∀ b c : Fin 3,
        (A.transpose * A) b c = (1 : Matrix (Fin 3) (Fin 3) ℝ) b c - xv b * xv c) ∧
      (∀ b c : Fin 3,
        (A * A.transpose) b c = (1 : Matrix (Fin 3) (Fin 3) ℝ) b c - xv b * xv c) ∧
      (∀ v : Fin 3 → ℝ,
        ∑ a : Fin 3, (A.mulVec v a) ^ 2 =
          (∑ a : Fin 3, (v a) ^ 2) - (∑ a : Fin 3, xv a * v a) ^ 2 ∧
        ∑ a : Fin 3, (A.mulVec v a) ^ 2 ≤ ∑ a : Fin 3, (v a) ^ 2)) := by
  constructor
  · intro x hx
    have h1 : x + 1 ≠ 0 := by linarith
    have h2 : x - 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  · intro x₀ x₁ x₂ x₃ hsphere
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro b c
      fin_cases b <;> fin_cases c <;>
        simp [s3CrossHess, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
        nlinarith
    · intro b c
      fin_cases b <;> fin_cases c <;>
        simp [s3CrossHess, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
        nlinarith
    · intro v
      have heq : ∑ a : Fin 3, ((s3CrossHess x₀ x₁ x₂ x₃).mulVec v a) ^ 2 =
          (∑ a : Fin 3, (v a) ^ 2) - (∑ a : Fin 3, (![x₁, x₂, x₃] : Fin 3 → ℝ) a * v a) ^ 2 := by
        simp [s3CrossHess, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        nlinarith
      exact ⟨heq, by nlinarith [sq_nonneg (∑ a : Fin 3, (![x₁, x₂, x₃] : Fin 3 → ℝ) a * v a)]⟩

/-- **Core D42-5 (`Thm W42-2A(b)` Free-Scalar Saturation Identity):**
    For all `x > 1`, `((x² - 1) / x) / ((x - 1)² / x) = (x + 1) / (x - 1)`. -/
theorem routeD_w42_free_scalar_saturation (x : ℝ) (hx : 1 < x) :
    ((x ^ 2 - 1) / x) / ((x - 1) ^ 2 / x) = (x + 1) / (x - 1) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  field_simp [hx0, hx1]
  ring

/-- **Core D42-6 (`Thm W42-2B` Exact Non-Asymptotic Combes–Thomas Constants & `Patch D42-3`):**
    (1) Original `1:1:1:1` constants (`T_{2L}^4`):
        `36 · 8 + 48 = 336`, `4 · 336 = 1344`, `(3 + 5) · 36 = 288`, `1344 / 288 = 14 / 3`;
    (2) **Route E Wave 52 `Patch D42-3` `1:2:2:2` constants (`T_{2L} × T_{4L}^3` for
        `WILSON_SPARSE_PURITY` & `#59`, factor `2³ = 8`):**
        `36 · 64 + 384 = 2688 = 8 · 336`, `4 · 2688 = 10752`, `10752 / 288 = 112 / 3 = 8 · (14 / 3)`;
    (3) Exact purity cancellation for all `b, L, ℓ > 0`:
        `(1344 b² L³ / (288 b ℓ² / L²)) · L⁻⁶ = 14 b / (3 L ℓ²)` (`1:1:1:1`) and
        `(10752 b² L³ / (288 b ℓ² / L²)) · L⁻⁶ = 112 b / (3 L ℓ²)` (`1:2:2:2`). -/
theorem routeD_w42_combes_thomas_constants_with_patch_d42_3 :
    ((36 : ℝ) * 8 + 48 = 336) ∧
    ((4 : ℝ) * 336 = 1344) ∧
    (((3 : ℝ) + 5) * 36 = 288) ∧
    ((1344 : ℝ) / 288 = 14 / 3) ∧
    ((36 : ℝ) * 64 + 384 = 2688) ∧
    ((8 : ℝ) * 336 = 2688) ∧
    ((4 : ℝ) * 2688 = 10752) ∧
    ((10752 : ℝ) / 288 = 112 / 3) ∧
    ((8 : ℝ) * (14 / 3 : ℝ) = 112 / 3) ∧
    (∀ b L ℓ : ℝ, 0 < b → 0 < L → 0 < ℓ →
      ((1344 * b ^ 2 * L ^ 3) / (288 * b * ℓ ^ 2 / L ^ 2)) / L ^ 6 = 14 * b / (3 * L * ℓ ^ 2) ∧
      ((10752 * b ^ 2 * L ^ 3) / (288 * b * ℓ ^ 2 / L ^ 2)) / L ^ 6 = 112 * b / (3 * L * ℓ ^ 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro b L ℓ hb hL hℓ
  have hbne : b ≠ 0 := ne_of_gt hb
  have hLne : L ≠ 0 := ne_of_gt hL
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  constructor <;> field_simp [hbne, hLne, hℓne] <;> ring

end SwarmWave37D42

#print axioms SwarmWave37D42.routeD_w42_endpoint_jump_algebra
#print axioms SwarmWave37D42.routeD_w42_angular_rate_boosts
#print axioms SwarmWave37D42.routeD_w42_ks_spectral_algebra
#print axioms SwarmWave37D42.routeD_w42_x_plus_1_cancel_and_s3_hessian
#print axioms SwarmWave37D42.routeD_w42_free_scalar_saturation
#print axioms SwarmWave37D42.routeD_w42_combes_thomas_constants_with_patch_d42_3
