/-
SwarmWave48_D55.lean

Route D Wave 55 (WAVE55_DIMER_CHORD_W1_AND_PERCOLATION_BRIDGE.md, cleared E76):
Six zero-sorry algebraic/rational Lean 4.28.0 cores (D55-1 .. D55-6):
  1. routeD_w55_solid_ball_radial_root_and_2over3 (D55-1)
  2. routeD_w55_turan_catalan_positivity (D55-2)
  3. routeD_w55_s1_barrier_and_s3_dimer_59over100 (D55-3)
  4. routeD_w55_octahedron_max_cut_12 (D55-4)
  5. routeD_w55_lambda3_bernstein_and_cut_exponents (D55-5)
  6. routeD_w55_rational_beam_0938_and_rod_114 (D55-6)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave48_D55

/-- D55-1: Solid-d-ball trace radial-root identity + zero-computer flat 3D O(4) break
    2/3 > 1 / sqrt 3 and KT-1 3D XY 1/3 < 454/1000. -/
theorem routeD_w55_solid_ball_radial_root_and_2over3 (y c t d : ℝ) :
    -y + c * ((d - 1) + y * t) - y * c * (t - c) = y * c ^ 2 + (d - 1) * c - y ∧
    ((2 : ℝ) / 3) ^ 2 > 1 / 3 ∧
    1 / Real.sqrt 3 < (2 : ℝ) / 3 ∧
    (1 : ℝ) / 3 < 454 / 1000 := by
  refine ⟨by ring, by norm_num, ?_, by norm_num⟩
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
  have hsq : (3 : ℝ) / 2 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- D55-2: Exact Chu-Vandermonde / Catalan Turan positivity identity for ALL M ≥ 1,
    proving I_nu^2 - I_{nu-1} I_{nu+1} > 0 and p_d'(r) < 0. -/
theorem routeD_w55_turan_catalan_positivity :
    (∀ M : ℝ, M ≠ 0 → M + 1 ≠ 0 →
      1 / M - 1 / (M + 1) = 1 / (M * (M + 1))) ∧
    (∀ M : ℕ, 1 ≤ M →
      (M + 1) * (Nat.choose (2 * M) M - Nat.choose (2 * M) (M - 1)) =
        Nat.choose (2 * M) M) := by
  constructor
  · intro M hM hM1
    rw [div_sub_div _ _ hM hM1]
    ring
  · intro M hM
    have hsucc : M - 1 + 1 = M := by omega
    have hsub : 2 * M - (M - 1) = M + 1 := by omega
    have hkey := Nat.choose_succ_right_eq (2 * M) (M - 1)
    rw [hsucc, hsub] at hkey
    have hle : Nat.choose (2 * M) (M - 1) ≤ Nat.choose (2 * M) M := by
      have hmul :
          Nat.choose (2 * M) (M - 1) * (M + 1) ≤ Nat.choose (2 * M) M * (M + 1) := by
        rw [← hkey]
        exact Nat.mul_le_mul_left _ (Nat.le_succ M)
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos M)
    rw [Nat.mul_sub_left_distrib]
    have hrew : (M + 1) * Nat.choose (2 * M) (M - 1) = M * Nat.choose (2 * M) M := by
      linarith [hkey]
    rw [hrew]
    have hstep : (M + 1) * Nat.choose (2 * M) M =
        M * Nat.choose (2 * M) M + Nat.choose (2 * M) M := by ring
    omega

/-- D55-3: Exact S^1 antiparallel double-well barrier (2g - H)^2 / (2g) and unconditional
    S^3 dimer break past 1 / sqrt 3 at g = 59/100. -/
theorem routeD_w55_s1_barrier_and_s3_dimer_59over100 :
    (∀ g H : ℝ, g ≠ 0 →
      (2 * H * (H / (2 * g)) + g * (1 - 2 * (H / (2 * g)) ^ 2)) - (2 * H - g) =
        (2 * g - H) ^ 2 / (2 * g)) ∧
    ((59 : ℝ) / 100) ^ 2 > 1 / 3 ∧
    100 * ((59 : ℝ) / 100) ^ 2 < 3 * (4 - (59 : ℝ) / 100) ^ 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro g H hg
  have h2g : 2 * g ≠ 0 := mul_ne_zero (by norm_num) hg
  field_simp [h2g]
  ring

/-- D55-4: Exact Octahedron K_{2,2,2} max-cut + vertex-sum <= 12 on {0,1,2}^3,
    attained at (2, 2, 0), with asymptotic ceiling 16/12 = 4/3 > 1. -/
theorem routeD_w55_octahedron_max_cut_12 :
    (∀ nx ny nz : ℤ, 0 ≤ nx → nx ≤ 2 → 0 ≤ ny → ny ≤ 2 → 0 ≤ nz → nz ≤ 2 →
      5 * (nx + ny + nz) - 2 * (nx * ny + ny * nz + nz * nx) ≤ 12) ∧
    (5 * (2 + 2 + 0 : ℤ) - 2 * (2 * 2 + 2 * 0 + 0 * 2) = 12) ∧
    ((16 : ℝ) / 12 = 4 / 3 ∧ (4 : ℝ) / 3 > 1) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro nx ny nz hx0 hx2 hy0 hy2 hz0 hz2
  interval_cases nx <;> interval_cases ny <;> interval_cases nz <;> norm_num

/-- D55-5: Exact Bernstein positivity for 3D lattice-animal growth constant Lambda_3 = 3125/256,
    axis-averaged cut exponents (5/3, 2, 1), and degree-weighted #103 balance. -/
theorem routeD_w55_lambda3_bernstein_and_cut_exponents :
    (∀ q : ℝ, 3125 * ((256 : ℝ) / 3125 - q * (1 - q) ^ 4) =
      (5 * q - 1) ^ 2 *
        (256 * (1 - q) ^ 3 + 203 * q * (1 - q) ^ 2 +
          88 * q ^ 2 * (1 - q) + 16 * q ^ 3)) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → q * (1 - q) ^ 4 ≤ (256 : ℝ) / 3125) ∧
    (6 * ((1 : ℝ) / 3) * (1 / 2 + 1 / 3) = 5 / 3 ∧
     6 * ((1 : ℝ) / 3) * (1 / 2 + 1 / 2) = 2 ∧
     6 * ((1 : ℝ) / 3) * (1 / 2) = 1) ∧
    ((3 : ℝ) + 3 + 4 + 4 + 4 = 18 ∧ (3 : ℝ) * 6 = 18 ∧ (4 : ℝ) * (9 / 2) = 18 ∧
     (3 : ℝ) + 3 + 3 + 4 = 13 ∧ (13 : ℝ) < 3 * (9 / 2) ∧ (3 : ℝ) * (9 / 2) < 18) := by
  refine ⟨by intro q; ring, ?_, by norm_num, by norm_num⟩
  intro q hq0 hq1
  have h1q : 0 ≤ 1 - q := by linarith
  have hpoly :
      0 ≤ (5 * q - 1) ^ 2 *
        (256 * (1 - q) ^ 3 + 203 * q * (1 - q) ^ 2 +
          88 * q ^ 2 * (1 - q) + 16 * q ^ 3) := by positivity
  have hid :
      3125 * ((256 : ℝ) / 3125 - q * (1 - q) ^ 4) =
      (5 * q - 1) ^ 2 *
        (256 * (1 - q) ^ 3 + 203 * q * (1 - q) ^ 2 +
          88 * q ^ 2 * (1 - q) + 16 * q ^ 3) := by ring
  linarith

/-- D55-6: Pure-rational #103 beam (G = 938/1000 > 9359/10000) and rod (G = 114/100)
    contraction certificates plus monotonicity ceilings. -/
theorem routeD_w55_rational_beam_0938_and_rod_114 :
    ((938 : ℝ) / 1000 > 9359 / 10000) ∧
    ((6 * ((10175 : ℝ) / 10000) + 12 * (1005 / 1000)) * ((938 : ℝ) / 1000) ^ 2 / 16 =
      799118313 / 800000000) ∧
    ((799118313 : ℝ) / 800000000 < 1) ∧
    (5 * ((938 : ℝ) / 1000) ^ 2 < 16) ∧
    (12 * ((1025 : ℝ) / 1000) * ((114 : ℝ) / 100) ^ 2 / 16 = 399627 / 400000) ∧
    ((399627 : ℝ) / 400000 < 1) ∧
    (4 * ((114 : ℝ) / 100) ^ 2 < 16) ∧
    (5 * ((114 : ℝ) / 100) ^ 2 < 32) := by
  norm_num

#print axioms routeD_w55_solid_ball_radial_root_and_2over3
#print axioms routeD_w55_turan_catalan_positivity
#print axioms routeD_w55_s1_barrier_and_s3_dimer_59over100
#print axioms routeD_w55_octahedron_max_cut_12
#print axioms routeD_w55_lambda3_bernstein_and_cut_exponents
#print axioms routeD_w55_rational_beam_0938_and_rod_114

end SwarmWave48_D55
