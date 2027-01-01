import Mathlib

/-!
# SwarmWave45_D50 — Formal Lean 4.28.0 Certification of Route D Milestone Wave 50 (`D50-1..D50-6`)

Red-Team Audited `6 / 6 GREEN-LIT` in `route_e_redteam/AUDIT_WAVE67_36C_AND_50D.md` (Wave 67).
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace SwarmWave45D50

/-- **Core D50-1 (`π`-Flux Diamagnetic Bound):**
    `(21/4)² = 441/16 > 12`, certifying the strict `π`-flux diamagnetic bound
    `3 / 4 < 6 - 2 √3`. -/
theorem routeD_w50_pi_flux_diamagnetic_bound :
    ((21 / 4 : ℝ) ^ 2 = 441 / 16) ∧
    ((12 : ℝ) < 441 / 16) ∧
    ((3 / 4 : ℝ) < 6 - 2 * Real.sqrt 3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hnn : 0 ≤ 2 * Real.sqrt 3 := by positivity
  have hlt : 2 * Real.sqrt 3 < 21 / 4 := by
    nlinarith [sq_nonneg (21 / 4 - 2 * Real.sqrt 3)]
  linarith

/-- **Core D50-2 (`π`-Flux Doubling & Checkerboard Telescoping Identities):**
    (1) For `x : ℝ` with `3 - x² ≠ 0`:
        `(1/2) (1 / (2 √3 - 2 x) + 1 / (2 √3 + 2 x)) = √3 / (2 (3 - x²))`, and
    (2) For `g : ℝ` with `1 - g ≠ 0` and `1 + g ≠ 0`:
        `1 + (1 + g)² / (1 - g²) = 2 / (1 - g)`. -/
theorem routeD_w50_pi_flux_doubling_and_checkerboard_telescoping
    (x g : ℝ) (hx : 3 - x ^ 2 ≠ 0) (hg1 : 1 - g ≠ 0) (hg2 : 1 + g ≠ 0) :
    ((1 / 2 : ℝ) * (1 / (2 * Real.sqrt 3 - 2 * x) + 1 / (2 * Real.sqrt 3 + 2 * x)) =
      Real.sqrt 3 / (2 * (3 - x ^ 2))) ∧
    (1 + (1 + g) ^ 2 / (1 - g ^ 2) = 2 / (1 - g)) := by
  constructor
  · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hprod : (2 * Real.sqrt 3 - 2 * x) * (2 * Real.sqrt 3 + 2 * x) = 4 * (3 - x ^ 2) := by
      nlinarith [hsq3]
    have hprod_ne : (2 * Real.sqrt 3 - 2 * x) * (2 * Real.sqrt 3 + 2 * x) ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero (by norm_num) hx
    have ha : 2 * Real.sqrt 3 - 2 * x ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hb : 2 * Real.sqrt 3 + 2 * x ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hden2 : 2 * (3 - x ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hx
    rw [div_add_div _ _ ha hb, hprod]
    field_simp [hx, hden2]
    ring
  · have hg12 : 1 - g ^ 2 ≠ 0 := by
      rw [show 1 - g ^ 2 = (1 - g) * (1 + g) by ring]
      exact mul_ne_zero hg1 hg2
    rw [one_add_div hg12, div_eq_div_iff hg12 hg1]
    ring

/-- **Core D50-3 (Weighted 3D `c₃ = 1/7` Positivity & Balance):**
    Exact 3D weighted balance `8 / (152/13) + 4 / (38/3) = 13/19 + 6/19 = 1`,
    positivity margin `2141746880 - 5613335 · 256 = 704733120 > 0`, and
    polynomial positivity `28561 u³ - 5613335 u² + 125076224 u + 2141746880 > 0`
    for all `u ∈ [0, 16]` (certifying `1 - S(R) ≥ 0` on `R ∈ [0, 4]`). -/
theorem routeD_w50_weighted_3d_c3_positivity_and_balance
    (u : ℝ) (hu0 : 0 ≤ u) (hu16 : u ≤ 16) :
    ((8 : ℝ) / (152 / 13) = 13 / 19) ∧
    ((4 : ℝ) / (38 / 3) = 6 / 19) ∧
    ((8 : ℝ) / (152 / 13) + 4 / (38 / 3) = 1) ∧
    ((2141746880 : ℝ) - 5613335 * 256 = 704733120) ∧
    (0 < 28561 * u ^ 3 - 5613335 * u ^ 2 + 125076224 * u + 2141746880) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hu2 : u ^ 2 ≤ 256 := by nlinarith
  have hu3 : 0 ≤ 28561 * u ^ 3 := by positivity
  linarith

/-- **Core D50-4 (Hadamard `b`-Monotonicity — Genuine `HasDerivAt`! — & `L_eff(R)` Quadratic):**
    For all real `L, a, u, R` with `1 + a u ≠ 0`:
    (1) `d/du (L u / (1 + a u) - u (1 - a u) / (1 + a u)²) = ((L - 1) + (L + 3) a u) / (1 + a u)³`, and
    (2) `(L² - 4 R²) - 3 (6 L - 2 R²) = L² - 18 L + 2 R²`. -/
theorem routeD_w50_hadamard_b_monotonicity_and_Leff_quadratic
    (L a u R : ℝ) (hd : 1 + a * u ≠ 0) :
    HasDerivAt (fun x : ℝ => L * x / (1 + a * x) - x * (1 - a * x) / (1 + a * x) ^ 2)
      (((L - 1) + (L + 3) * a * u) / (1 + a * u) ^ 3) u ∧
    ((L ^ 2 - 4 * R ^ 2) - 3 * (6 * L - 2 * R ^ 2) = L ^ 2 - 18 * L + 2 * R ^ 2) := by
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun x : ℝ => L * x) L u := by
    simpa using (hasDerivAt_id u).const_mul L
  have hden : HasDerivAt (fun x : ℝ => 1 + a * x) a u := by
    simpa using ((hasDerivAt_id u).const_mul a).const_add 1
  have hq1 : HasDerivAt (fun x : ℝ => L * x / (1 + a * x))
      ((L * (1 + a * u) - L * u * a) / (1 + a * u) ^ 2) u :=
    h1.div hden hd
  have hnum2 : HasDerivAt (fun x : ℝ => x * (1 - a * x)) (1 * (1 - a * u) + u * (-a)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - a * x) (-a) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul a)
    exact (hasDerivAt_id u).mul hsub
  have hden2 : HasDerivAt (fun x : ℝ => (1 + a * x) ^ 2) (2 * (1 + a * u) ^ 1 * a) u :=
    hden.pow 2
  have hden2_ne : (1 + a * u) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hq2 : HasDerivAt (fun x : ℝ => x * (1 - a * x) / (1 + a * x) ^ 2)
      (((1 * (1 - a * u) + u * (-a)) * (1 + a * u) ^ 2 -
        u * (1 - a * u) * (2 * (1 + a * u) ^ 1 * a)) / ((1 + a * u) ^ 2) ^ 2) u :=
    hnum2.div hden2 hden2_ne
  have hdiff := hq1.sub hq2
  have heq :
      (L * (1 + a * u) - L * u * a) / (1 + a * u) ^ 2 -
        ((1 * (1 - a * u) + u * (-a)) * (1 + a * u) ^ 2 -
          u * (1 - a * u) * (2 * (1 + a * u) ^ 1 * a)) / ((1 + a * u) ^ 2) ^ 2 =
      ((L - 1) + (L + 3) * a * u) / (1 + a * u) ^ 3 := by
    field_simp [hd]
    ring
  rwa [heq] at hdiff

/-- **Core D50-5 (Exact 1-Line Quadratic Completion in `R` for Coupled `(R_s, r_{s,e})` Star Bound):**
    For all real `C_d, c, b, R` with `c b² ≠ 0` and `(c / 4) b² - C_d > 0`:
    `C_d (1 + 2 R + R²) - (c / 4) b² R² = C_d / (1 - 4 C_d / (c b²)) - ((c / 4) b² - C_d) (R - C_d / ((c / 4) b² - C_d))²`
    and hence `C_d (1 + 2 R + R²) - (c / 4) b² R² ≤ C_d / (1 - 4 C_d / (c b²))`. -/
theorem routeD_w50_coupled_star_quadratic_completion
    (Cd c b R : ℝ) (hcb : c * b ^ 2 ≠ 0) (hpos : 0 < (c / 4) * b ^ 2 - Cd) :
    (Cd * (1 + 2 * R + R ^ 2) - (c / 4) * b ^ 2 * R ^ 2 =
      Cd / (1 - 4 * Cd / (c * b ^ 2)) -
        ((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd)) ^ 2) ∧
    (Cd * (1 + 2 * R + R ^ 2) - (c / 4) * b ^ 2 * R ^ 2 ≤
      Cd / (1 - 4 * Cd / (c * b ^ 2))) := by
  have hd_ne : (c / 4) * b ^ 2 - Cd ≠ 0 := ne_of_gt hpos
  have hden4 : c * b ^ 2 - 4 * Cd ≠ 0 := by linarith
  have hA : Cd / (1 - 4 * Cd / (c * b ^ 2)) =
      Cd * ((c / 4) * b ^ 2) / ((c / 4) * b ^ 2 - Cd) := by
    rw [one_sub_div hcb, div_div_eq_mul_div, div_eq_div_iff hden4 hd_ne]
    ring
  have hB : ((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd)) ^ 2 =
      (((c / 4) * b ^ 2 - Cd) * R - Cd) ^ 2 / ((c / 4) * b ^ 2 - Cd) := by
    rw [eq_div_iff hd_ne]
    have hmul : (((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd))) =
        ((c / 4) * b ^ 2 - Cd) * R - Cd := by
      rw [mul_sub, mul_div_cancel₀ _ hd_ne]
    calc ((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd)) ^ 2 * ((c / 4) * b ^ 2 - Cd)
        = (((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd))) ^ 2 := by ring
      _ = (((c / 4) * b ^ 2 - Cd) * R - Cd) ^ 2 := by rw [hmul]
  have hid :
      Cd * (1 + 2 * R + R ^ 2) - (c / 4) * b ^ 2 * R ^ 2 =
        Cd / (1 - 4 * Cd / (c * b ^ 2)) -
          ((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd)) ^ 2 := by
    rw [hA, hB, ← sub_div, eq_div_iff hd_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hsq : 0 ≤ ((c / 4) * b ^ 2 - Cd) * (R - Cd / ((c / 4) * b ^ 2 - Cd)) ^ 2 :=
    mul_nonneg (le_of_lt hpos) (sq_nonneg _)
  linarith

/-- **Core D50-6 (Zero-Computer Coupled 4D `0.4266` & 3D `0.6990` Pure Rational Certificates):**
    (1) 4D at `b₄ = 4266/10000 > 0.4252` with `C_{d4} = b₄⁴/96 + (750/(16·96²)) b₄⁸`:
        `6 C_{d4} / (1 - 36 C_{d4} / b₄²) + (51/2) b₄² < 3 + 275587/167709`,
    (2) 3D at `b₃ = 6990/10000` with `C_{d3} = b₃⁴/96 + (180/(16·96²)) b₃⁸`:
        `4 C_{d3} / (1 - 28 C_{d3} / b₃²) + (152/13 - 1) b₃² < 3 + 22372/10000` and
        `4 C_{d3} / (1 - (336/13) C_{d3} / b₃²) + (38/3 - 1) b₃² < 3 + 27132/10000`. -/
theorem routeD_w50_zero_computer_coupled_4d_3d_certs :
    let b4 : ℝ := 4266 / 10000
    let Cd4 : ℝ := b4 ^ 4 / 96 + (750 / (16 * 96 * 96)) * b4 ^ 8
    let b3 : ℝ := 6990 / 10000
    let Cd3 : ℝ := b3 ^ 4 / 96 + (180 / (16 * 96 * 96)) * b3 ^ 8
    ((4252 / 10000 : ℝ) < b4) ∧
    (6 * Cd4 / (1 - 36 * Cd4 / b4 ^ 2) + (51 / 2) * b4 ^ 2 < 3 + 275587 / 167709) ∧
    (4 * Cd3 / (1 - 28 * Cd3 / b3 ^ 2) + (152 / 13 - 1) * b3 ^ 2 < 3 + 22372 / 10000) ∧
    (4 * Cd3 / (1 - (336 / 13) * Cd3 / b3 ^ 2) + (38 / 3 - 1) * b3 ^ 2 < 3 + 27132 / 10000) := by
  dsimp only
  norm_num

end SwarmWave45D50

#print axioms SwarmWave45D50.routeD_w50_pi_flux_diamagnetic_bound
#print axioms SwarmWave45D50.routeD_w50_pi_flux_doubling_and_checkerboard_telescoping
#print axioms SwarmWave45D50.routeD_w50_weighted_3d_c3_positivity_and_balance
#print axioms SwarmWave45D50.routeD_w50_hadamard_b_monotonicity_and_Leff_quadratic
#print axioms SwarmWave45D50.routeD_w50_coupled_star_quadratic_completion
#print axioms SwarmWave45D50.routeD_w50_zero_computer_coupled_4d_3d_certs
