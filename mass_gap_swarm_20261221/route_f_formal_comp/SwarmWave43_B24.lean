import Mathlib

/-!
# Swarm Wave 43 — Route B Wave 24 Lean 4.28.0 Certification (`B24-1 .. B24-8`)

Formalizes all 8 Red-Team-cleared algebraic & rational cores from
`route_b_affinity/WAVE24_ECOVER_OFFDIAG_04224_POLCHINSKI_03250_AND_COARSE_RESAMPLING.md`
(audited `FULL PASS` & `GREEN-LIT` in `route_e_redteam/AUDIT_WAVE24B_AND_34C.md`, E61):

1. `routeB_w24_coarse_resampling_quadratic_and_lb` (`B24-1`)
2. `routeB_w24_fine_twisted_toron_quaternion_identity` (`B24-2`)
3. `routeB_w24_79_continuous_ball_rationals_and_shell_boost` (`B24-3`)
4. `routeB_w24_gods_offdiag_chord_identity_and_ordering` (`B24-4`)
5. `routeB_w24_hadamard_offdiag_rational_identity` (`B24-5`)
6. `routeB_w24_girth6_79_exact_rationals` (`B24-6`)
7. `routeB_w24_zero_computer_4d_wilson_os_gap_cert` (`B24-7`)
8. `routeB_w24_glauber_variance_advantage_and_4link_cs` (`B24-8`)

Strict rules: ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave43B24

/-- **Core B24-1 (`Thm W24-1A` — Exact Coarse-Resampling Quadratic & Lower Bound):**
    For all real `η, q, m, p`:
    (1) `(3 η - m) (3 η - m + q) - 3 η (3 η - m + q (1 - p)) = 3 η q p - m (3 η + q - m)`;
    (2) When `3 η + q ≠ 0`, setting `m_lb := 3 η q p / (3 η + q)`:
        `3 η q p - m_lb (3 η + q - m_lb) = m_lb² ≥ 0`! -/
theorem routeB_w24_coarse_resampling_quadratic_and_lb :
    (∀ η q m p : ℝ,
      (3 * η - m) * (3 * η - m + q) - 3 * η * (3 * η - m + q * (1 - p)) =
        3 * η * q * p - m * (3 * η + q - m)) ∧
    (∀ η q p : ℝ, 3 * η + q ≠ 0 →
      let m_lb := (3 * η * q * p) / (3 * η + q)
      3 * η * q * p - m_lb * (3 * η + q - m_lb) = m_lb ^ 2 ∧
      0 ≤ 3 * η * q * p - m_lb * (3 * η + q - m_lb)) := by
  refine ⟨fun _ _ _ _ => by ring, ?_⟩
  intro η q p hne
  dsimp only
  have heq : 3 * η * q * p - 3 * η * q * p / (3 * η + q) * (3 * η + q - 3 * η * q * p / (3 * η + q)) =
      (3 * η * q * p / (3 * η + q)) ^ 2 := by
    field_simp [hne]; ring
  exact ⟨heq, by rw [heq]; exact sq_nonneg _⟩

/-- Explicit quaternion multiplication on `ℝ × ℝ × ℝ × ℝ`. -/
def qMul (a b : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

/-- Explicit quaternion conjugate on `ℝ × ℝ × ℝ × ℝ`. -/
def qConj (a : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

/-- **Core B24-2 (`Obs W24-1B` — Fine Twisted-Toron Quaternion Identity):**
    For `u_0 = (1/√2)(1 + i)` and `u_1 = (1/√2)(1 + j)` in `ℍ`:
    (1) `u_0² = i` and `u_1² = j`;
    (2) `u_0 u_1 ū_0 ū_1 = (1/2)(1 + i - j + k)` (so `1 - χ = 1/2`);
    (3) `str2` coarse plaquette `u_0² u_1² (u_0²)⁻¹ (u_1²)⁻¹ = -1`! -/
theorem routeB_w24_fine_twisted_toron_quaternion_identity :
    let r : ℝ := 1 / Real.sqrt 2
    let u0 : ℝ × ℝ × ℝ × ℝ := (r, r, 0, 0)
    let u1 : ℝ × ℝ × ℝ × ℝ := (r, 0, r, 0)
    (qMul u0 u0 = (0, 1, 0, 0)) ∧
    (qMul u1 u1 = (0, 0, 1, 0)) ∧
    (qMul (qMul (qMul u0 u1) (qConj u0)) (qConj u1) = (1 / 2, 1 / 2, -(1 / 2), 1 / 2)) ∧
    (qMul (qMul (qMul (qMul u0 u0) (qMul u1 u1)) (qConj (qMul u0 u0))) (qConj (qMul u1 u1)) =
      (-1, 0, 0, 0)) := by
  dsimp only
  have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]; linarith
  have hsq2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) = 1 / 4 := by
    rw [hsq]; norm_num
  have h1 : qMul (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0) (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0) = (0, 1, 0, 0) := by
    dsimp only [qMul]; ext <;> dsimp only <;> nlinarith [hsq]
  have h2 : qMul (1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0) (1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0) = (0, 0, 1, 0) := by
    dsimp only [qMul]; ext <;> dsimp only <;> nlinarith [hsq]
  have hinv4 : (Real.sqrt 2)⁻¹ ^ 4 = (1 / 4 : ℝ) := by
    rw [inv_pow, show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h3 : qMul (qMul (qMul (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0) (1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0))
      (qConj (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0))) (qConj (1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0)) =
      (1 / 2, 1 / 2, -(1 / 2), 1 / 2) := by
    dsimp only [qMul, qConj]
    ext <;> dsimp only <;> ring_nf <;> rw [hinv4] <;> norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2]
  dsimp only [qMul, qConj]; ext <;> norm_num

/-- **Core B24-3 (`Prop W24-1C` — Exact `#79` §4 Continuous-Ball Rationals & Randomized-Shell Boost):**
    `2/2 + 1/4 + 1/5 + 4/3 = 167/60`, `1 + 60/167 = 227/167 < 2 + 40/53 = 146/53`,
    and at `(A0, h, p, K) = (48, 4/5, 81/100, 10^7/2639)`:
    `2 A0 h p K / (K + 2 A0 h) - A0 h² - 16 > 14252 / 1000`! -/
theorem routeB_w24_79_continuous_ball_rationals_and_shell_boost :
    ((2 : ℚ) / 2 + 1 / 4 + 1 / 5 + 4 / 3 = 167 / 60) ∧
    ((1 : ℚ) + 60 / 167 = 227 / 167) ∧
    ((2 : ℚ) + 40 / 53 = 146 / 53) ∧
    ((227 : ℚ) / 167 < 146 / 53) ∧
    (let A0 : ℚ := 48
     let K : ℚ := 10000000 / 2639
     let h : ℚ := 4 / 5
     let p : ℚ := 81 / 100
     14252 / 1000 < (2 * A0 * h * p * K) / (K + 2 * A0 * h) - A0 * h ^ 2 - 16) := by
  norm_num

/-- **Core B24-4 (`Lemma W24-2A.1` — God's 1-Factor Off-Diagonal Chord Identity & Ordering):**
    With `Δ_off := 27 m³ - 9 m R² + 2 R³ c` and `N_off := 27 m² - 18 m R c + 4 R² c² - R²`:
    (1) `3 (3 m - 2 R c) Δ_off - (9 m² - 4 R²) N_off = 4 R² (9 m² - R²) (1 - c²) ≥ 0`;
    (2) `(3 m + 2 R c) N_off - 3 Δ_off = 8 R² (1 - c²) (3 m - R c) ≥ 0`;
    (3) `3 (m - R) / (2 (3 m - 2 R)) + 3 (m + R) / (2 (3 m + 2 R)) = 1 - 2 R² / (9 m² - 4 R²) ≤ 1`
        for all `0 ≤ R ≤ m`, `0 < m`, `|c| ≤ 1`! -/
theorem routeB_w24_gods_offdiag_chord_identity_and_ordering
    (m R c : ℝ) (hm : 0 < m) (hR0 : 0 ≤ R) (hRm : R ≤ m) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let Δ_off : ℝ := 27 * m ^ 3 - 9 * m * R ^ 2 + 2 * R ^ 3 * c
    let N_off : ℝ := 27 * m ^ 2 - 18 * m * R * c + 4 * R ^ 2 * c ^ 2 - R ^ 2
    (3 * (3 * m - 2 * R * c) * Δ_off - (9 * m ^ 2 - 4 * R ^ 2) * N_off =
      4 * R ^ 2 * (9 * m ^ 2 - R ^ 2) * (1 - c ^ 2)) ∧
    (0 ≤ 4 * R ^ 2 * (9 * m ^ 2 - R ^ 2) * (1 - c ^ 2)) ∧
    ((3 * m + 2 * R * c) * N_off - 3 * Δ_off = 8 * R ^ 2 * (1 - c ^ 2) * (3 * m - R * c)) ∧
    (0 ≤ 8 * R ^ 2 * (1 - c ^ 2) * (3 * m - R * c)) ∧
    (3 * (m - R) / (2 * (3 * m - 2 * R)) + 3 * (m + R) / (2 * (3 * m + 2 * R)) =
      1 - 2 * R ^ 2 / (9 * m ^ 2 - 4 * R ^ 2)) ∧
    (1 - 2 * R ^ 2 / (9 * m ^ 2 - 4 * R ^ 2) ≤ 1) := by
  dsimp only
  have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hR2 : R ^ 2 ≤ m ^ 2 := by nlinarith
  have h9mR : 0 ≤ 9 * m ^ 2 - R ^ 2 := by nlinarith
  have h3mRc : 0 ≤ 3 * m - R * c := by nlinarith
  have hden1 : 3 * m - 2 * R ≠ 0 := ne_of_gt (by linarith)
  have hden2 : 3 * m + 2 * R ≠ 0 := ne_of_gt (by linarith)
  have hden3 : 9 * m ^ 2 - 4 * R ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have hden3_pos : 0 < 9 * m ^ 2 - 4 * R ^ 2 := by nlinarith
  refine ⟨by ring, by positivity, by ring, by positivity, ?_, ?_⟩
  · have h1 : (2 * (3 * m - 2 * R) : ℝ) ≠ 0 := by linarith
    have h2 : (2 * (3 * m + 2 * R) : ℝ) ≠ 0 := by linarith
    rw [div_add_div _ _ h1 h2, one_sub_div hden3, div_eq_div_iff (mul_ne_zero h1 h2) hden3]
    ring
  · have hnn : 0 ≤ 2 * R ^ 2 / (9 * m ^ 2 - 4 * R ^ 2) := div_nonneg (by positivity) (le_of_lt hden3_pos)
    linarith

/-- **Core B24-5 (`Lemma W24-2A.1` — 1-Line Hadamard Off-Diagonal Rational Identity):**
    For all real `m ≥ 1` and `y ≥ 0`:
    `(1 + y)² (3 m - 1) - 3 m (1 + y) + (1 - y) = y ((3 m - 3) + (3 m - 1) y) ≥ 0`,
    and dividing by `(1 + y)²`: `-3 m / (1 + y) + (1 - y) / (1 + y)² + (3 m - 1) ≥ 0`! -/
theorem routeB_w24_hadamard_offdiag_rational_identity
    (m y : ℝ) (hm : 1 ≤ m) (hy : 0 ≤ y) :
    ((1 + y) ^ 2 * (3 * m - 1) - 3 * m * (1 + y) + (1 - y) =
      y * ((3 * m - 3) + (3 * m - 1) * y)) ∧
    (0 ≤ y * ((3 * m - 3) + (3 * m - 1) * y)) ∧
    (0 ≤ -(3 * m) / (1 + y) + (1 - y) / (1 + y) ^ 2 + (3 * m - 1)) := by
  have hnn : 0 ≤ y * ((3 * m - 3) + (3 * m - 1) * y) :=
    mul_nonneg hy (by nlinarith)
  have h1y_pos : 0 < 1 + y := by linarith
  have h1y_ne : 1 + y ≠ 0 := ne_of_gt h1y_pos
  refine ⟨by ring, hnn, ?_⟩
  have hrew : -(3 * m) / (1 + y) + (1 - y) / (1 + y) ^ 2 + (3 * m - 1) =
      (y * ((3 * m - 3) + (3 * m - 1) * y)) / (1 + y) ^ 2 := by
    field_simp [h1y_ne]; ring
  rw [hrew]
  exact div_nonneg hnn (sq_nonneg _)

/-- **Core B24-6 (`Lemma W24-2A.2` — Girth-`≥ 6` `#79` §4 Exact Rationals):**
    `(4/3)(1 + 1/5) = 8/5`, `(4/3)(1 + 28/121) = 596/363`, `6 * (17/4) = 51/2`,
    `3 + 8/5 = 23/5`, and `3 + 596/363 = 1685/363`. -/
theorem routeB_w24_girth6_79_exact_rationals :
    ((4 : ℚ) / 3 * (1 + 1 / 5) = 8 / 5) ∧
    ((4 : ℚ) / 3 * (1 + 28 / 121) = 596 / 363) ∧
    ((6 : ℚ) * (17 / 4) = 51 / 2) ∧
    ((3 : ℚ) + 8 / 5 = 23 / 5) ∧
    ((3 : ℚ) + 596 / 363 = 1685 / 363) := by
  norm_num

/-- **Core B24-7 (`Thm W24-2A` — Zero-Computer Closed-Form 4D Wilson OS Gap Rational Certificate):**
    At `b2 = 418 / 1000` (Step 2, `L_μ ≥ 6`) and `b3 = 4199 / 10000` (Step 3, `L_μ ≥ 8`):
    `(75/16) b2⁴ + (51/2) b2² < 23/5` and `(75/16) b3⁴ + (51/2) b3² < 1685/363`! -/
theorem routeB_w24_zero_computer_4d_wilson_os_gap_cert :
    ((75 : ℚ) / 16 * (418 / 1000 : ℚ) ^ 4 + 51 / 2 * (418 / 1000 : ℚ) ^ 2 < 23 / 5) ∧
    ((75 : ℚ) / 16 * (4199 / 10000 : ℚ) ^ 4 + 51 / 2 * (4199 / 10000 : ℚ) ^ 2 < 1685 / 363) ∧
    ((75 : ℝ) / 16 * (418 / 1000 : ℝ) ^ 4 + 51 / 2 * (418 / 1000 : ℝ) ^ 2 < 23 / 5) ∧
    ((75 : ℝ) / 16 * (4199 / 10000 : ℝ) ^ 4 + 51 / 2 * (4199 / 10000 : ℝ) ^ 2 < 1685 / 363) := by
  norm_num

/-- **Core B24-8 (`Thm W24-2B` & `Obs W24-1B` — Spectral-Theorem Glauber Variance Advantage & 4-Link Geodesic CS):**
    (1) For `C ∈ (0, 1)` and `θ ∈ (0, 1)`: `1 - C (1 - θ) = (1 - C) + C θ > 0`, proving
        `C / (1 - θ) < 1 / (1 - θ)²`;
    (2) Exact 4-link Cauchy–Schwarz sum-of-squares identity:
        `4 (t1² + t2² + t3² + t4²) - (t1 + t2 + t3 + t4)² = ∑_{i < j} (t_i - t_j)² ≥ 0`! -/
theorem routeB_w24_glauber_variance_advantage_and_4link_cs :
    (∀ C θ : ℝ, 0 < C → C < 1 → 0 < θ → θ < 1 →
      1 - C * (1 - θ) = (1 - C) + C * θ ∧
      C / (1 - θ) < 1 / (1 - θ) ^ 2) ∧
    (∀ t1 t2 t3 t4 : ℝ,
      4 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2) - (t1 + t2 + t3 + t4) ^ 2 =
        (t1 - t2) ^ 2 + (t1 - t3) ^ 2 + (t1 - t4) ^ 2 +
        (t2 - t3) ^ 2 + (t2 - t4) ^ 2 + (t3 - t4) ^ 2 ∧
      (t1 + t2 + t3 + t4) ^ 2 ≤ 4 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2)) := by
  refine ⟨?_, fun t1 t2 t3 t4 => ⟨by ring, by
    have h : 0 ≤ (t1 - t2) ^ 2 + (t1 - t3) ^ 2 + (t1 - t4) ^ 2 +
        (t2 - t3) ^ 2 + (t2 - t4) ^ 2 + (t3 - t4) ^ 2 := by positivity
    linarith⟩⟩
  intro C θ hC0 hC1 hθ0 hθ1
  refine ⟨by ring, ?_⟩
  have h1θ : 0 < 1 - θ := by linarith
  have h1θ2 : 0 < (1 - θ) ^ 2 := sq_pos_of_pos h1θ
  rw [div_lt_div_iff₀ h1θ h1θ2]
  have hdiff : 1 - C * (1 - θ) = (1 - C) + C * θ := by ring
  nlinarith

end SwarmWave43B24

#print axioms SwarmWave43B24.routeB_w24_coarse_resampling_quadratic_and_lb
#print axioms SwarmWave43B24.routeB_w24_fine_twisted_toron_quaternion_identity
#print axioms SwarmWave43B24.routeB_w24_79_continuous_ball_rationals_and_shell_boost
#print axioms SwarmWave43B24.routeB_w24_gods_offdiag_chord_identity_and_ordering
#print axioms SwarmWave43B24.routeB_w24_hadamard_offdiag_rational_identity
#print axioms SwarmWave43B24.routeB_w24_girth6_79_exact_rationals
#print axioms SwarmWave43B24.routeB_w24_zero_computer_4d_wilson_os_gap_cert
#print axioms SwarmWave43B24.routeB_w24_glauber_variance_advantage_and_4link_cs
