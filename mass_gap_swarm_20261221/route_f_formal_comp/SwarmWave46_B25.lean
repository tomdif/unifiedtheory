/-
  SwarmWave46_B25.lean
  Route F (Agent 6) — Wave 46 Lean 4.28.0 Certification of Route B Wave 25
  (`B25-1` .. `B25-8`, cleared by Route E Wave 68 `AUDIT_WAVE68_25B_AND_97_98.md`).

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
  Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace SwarmWave46B25

/-! ### B25-1: Exact `L_+(R, m)` Determinant, Parallel/Chord & Schur Rational Identities -/

theorem routeB_w25_L_plus_chord_and_schur_identities
    (L R c m : ℝ) (hR : 0 < R) (hL : 2 * R < L) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    let detD := L ^ 3 - 3 * L * R ^ 2 + 2 * R ^ 3 * c
    let valYZ := (3 * L ^ 2 - 6 * L * R * c + (4 * c ^ 2 - 1) * R ^ 2) / detD
    let valX := 3 / (L + 2 * R * c)
    let chord := (1 + c) / 2 * (3 / (L + 2 * R)) + (1 - c) / 2 * (3 / (L - 2 * R))
    detD = (L + R) ^ 2 * (L - 2 * R) + 2 * R ^ 3 * (1 + c) ∧
    0 < detD ∧
    valYZ - valX = 8 * R ^ 2 * (L - R * c) * (1 - c ^ 2) / ((L + 2 * R * c) * detD) ∧
    0 ≤ valYZ - valX ∧
    chord - valYZ = 4 * R ^ 2 * (L ^ 2 - R ^ 2) * (1 - c ^ 2) / ((L ^ 2 - 4 * R ^ 2) * detD) ∧
    0 ≤ chord - valYZ ∧
    1 - (3 / 2 : ℝ) * ((m + R) / (L + 2 * R) + (m - R) / (L - 2 * R)) =
      (L ^ 2 - 3 * m * L + 2 * R ^ 2) / (L ^ 2 - 4 * R ^ 2) := by
  intro detD valYZ valX chord
  have hdet_eq : detD = (L + R) ^ 2 * (L - 2 * R) + 2 * R ^ 3 * (1 + c) := by
    dsimp [detD]; ring
  have hdet_pos : 0 < detD := by
    rw [hdet_eq]
    have h1 : 0 < (L + R) ^ 2 * (L - 2 * R) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have h2 : 0 ≤ 2 * R ^ 3 * (1 + c) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hR) 3)) (by linarith)
    linarith
  have hL2Rc_pos : 0 < L + 2 * R * c := by nlinarith
  have hL2R_pos : 0 < L + 2 * R := by linarith
  have hLm2R_pos : 0 < L - 2 * R := by linarith
  have hL2_4R2_pos : 0 < L ^ 2 - 4 * R ^ 2 := by nlinarith
  have hpar_eq : valYZ - valX =
      8 * R ^ 2 * (L - R * c) * (1 - c ^ 2) / ((L + 2 * R * c) * detD) := by
    dsimp [valYZ, valX, detD]
    have hd1 : L ^ 3 - 3 * L * R ^ 2 + 2 * R ^ 3 * c ≠ 0 := ne_of_gt hdet_pos
    have hd2 : L + 2 * R * c ≠ 0 := ne_of_gt hL2Rc_pos
    rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd2 hd1)]
    ring
  have hpar_nonneg : 0 ≤ valYZ - valX := by
    rw [hpar_eq]
    apply div_nonneg
    · have hLRc : 0 ≤ L - R * c := by nlinarith
      have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg R)) hLRc) h1mc2
    · exact mul_nonneg (le_of_lt hL2Rc_pos) (le_of_lt hdet_pos)
  have hch_eq : chord - valYZ =
      4 * R ^ 2 * (L ^ 2 - R ^ 2) * (1 - c ^ 2) / ((L ^ 2 - 4 * R ^ 2) * detD) := by
    dsimp [chord, valYZ, detD]
    have hd1 : L ^ 3 - 3 * L * R ^ 2 + 2 * R ^ 3 * c ≠ 0 := ne_of_gt hdet_pos
    have hd2 : L + 2 * R ≠ 0 := ne_of_gt hL2R_pos
    have hd3 : L - 2 * R ≠ 0 := ne_of_gt hLm2R_pos
    have hd4 : L ^ 2 - 4 * R ^ 2 ≠ 0 := ne_of_gt hL2_4R2_pos
    have hch_simp : (1 + c) / 2 * (3 / (L + 2 * R)) + (1 - c) / 2 * (3 / (L - 2 * R)) =
        (3 * L - 6 * R * c) / (L ^ 2 - 4 * R ^ 2) := by
      have hA : (1 + c) / 2 * (3 / (L + 2 * R)) = (3 * (1 + c)) / (2 * (L + 2 * R)) := by
        rw [div_mul_div_comm]; ring
      have hB : (1 - c) / 2 * (3 / (L - 2 * R)) = (3 * (1 - c)) / (2 * (L - 2 * R)) := by
        rw [div_mul_div_comm]; ring
      rw [hA, hB, div_add_div _ _ (mul_ne_zero (by norm_num) hd2) (mul_ne_zero (by norm_num) hd3),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hd2) (mul_ne_zero (by norm_num) hd3)) hd4]
      ring
    rw [hch_simp, div_sub_div _ _ hd4 hd1]
    ring
  have hch_nonneg : 0 ≤ chord - valYZ := by
    rw [hch_eq]
    apply div_nonneg
    · have hL2R2 : 0 ≤ L ^ 2 - R ^ 2 := by nlinarith
      have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg R)) hL2R2) h1mc2
    · exact mul_nonneg (le_of_lt hL2_4R2_pos) (le_of_lt hdet_pos)
  have hschur : 1 - (3 / 2 : ℝ) * ((m + R) / (L + 2 * R) + (m - R) / (L - 2 * R)) =
      (L ^ 2 - 3 * m * L + 2 * R ^ 2) / (L ^ 2 - 4 * R ^ 2) := by
    have hd2 : L + 2 * R ≠ 0 := ne_of_gt hL2R_pos
    have hd3 : L - 2 * R ≠ 0 := ne_of_gt hLm2R_pos
    have hd4 : L ^ 2 - 4 * R ^ 2 ≠ 0 := ne_of_gt hL2_4R2_pos
    have hsum : (m + R) / (L + 2 * R) + (m - R) / (L - 2 * R) =
        (2 * m * L - 4 * R ^ 2) / (L ^ 2 - 4 * R ^ 2) := by
      rw [div_add_div _ _ hd2 hd3, div_eq_div_iff (mul_ne_zero hd2 hd3) hd4]
      ring
    rw [hsum, show (1 : ℝ) - (3 / 2) * ((2 * m * L - 4 * R ^ 2) / (L ^ 2 - 4 * R ^ 2)) =
        (L ^ 2 - 4 * R ^ 2) / (L ^ 2 - 4 * R ^ 2) -
        ((3 / 2) * (2 * m * L - 4 * R ^ 2)) / (L ^ 2 - 4 * R ^ 2) by
        rw [div_self hd4]; ring, ← sub_div]
    ring
  exact ⟨hdet_eq, hdet_pos, hpar_eq, hpar_nonneg, hch_eq, hch_nonneg, hschur⟩

/-! ### B25-2: S^3 Barta Boost `3 + h^2 / 9` on `[0, 2]` & Square-Free Rational Certificate -/

theorem routeB_w25_S3_barta_boost_3_plus_h2_over_9
    (h x : ℝ) (hh0 : 0 ≤ h) (hh2 : h ≤ 2) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (64 : ℝ) / (3 * 375 ^ 2) < (121 / 5625 : ℝ) ^ 2 ∧
    3 + (2 / 15 : ℝ) * h ^ 2 - 4 / (375 * Real.sqrt 3) * h ^ 3 - (1 / 5625 : ℝ) * h ^ 4 ≥
      3 + h ^ 2 / 9 ∧
    3 + (1 / 5 : ℝ) * h ^ 2 - 2 / (375 * Real.sqrt 3) * h ^ 3 - (1 / 2500 : ℝ) * h ^ 4 ≥
      3 + h ^ 2 / 9 ∧
    (2 * h ^ 3 / 5625 : ℝ) * x * (x ^ 2 - 1) * (2 * h * x + 45) =
      (4 / 5625 : ℝ) * h ^ 4 * x ^ 2 * (x ^ 2 - 1) + (2 / 125 : ℝ) * h ^ 3 * x * (x ^ 2 - 1) ∧
    (h ^ 3 / 625 : ℝ) * x * (x ^ 2 - 1) * (h * x + 5) =
      (1 / 625 : ℝ) * h ^ 4 * x ^ 2 * (x ^ 2 - 1) + (1 / 125 : ℝ) * h ^ 3 * x * (x ^ 2 - 1) := by
  have hcert : (64 : ℝ) / (3 * 375 ^ 2) < (121 / 5625 : ℝ) ^ 2 := by norm_num
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_inv_ub : 8 / (375 * Real.sqrt 3) < 121 / 5625 := by
    have h1 : 0 ≤ 8 / (375 * Real.sqrt 3) := by positivity
    have h2 : 0 ≤ (121 / 5625 : ℝ) := by norm_num
    nlinarith [sq_nonneg (8 / (375 * Real.sqrt 3) - 121 / 5625),
      show (8 / (375 * Real.sqrt 3)) ^ 2 = 64 / (3 * 375 ^ 2) by
        rw [div_pow, mul_pow, hsq3_sq]; ring]
  have h_l1 : 3 + (2 / 15 : ℝ) * h ^ 2 - 4 / (375 * Real.sqrt 3) * h ^ 3 -
      (1 / 5625 : ℝ) * h ^ 4 ≥ 3 + h ^ 2 / 9 := by
    have hrem : (1 / 45 : ℝ) - 4 / (375 * Real.sqrt 3) * h - (1 / 5625 : ℝ) * h ^ 2 ≥ 0 := by
      have hterm1 : 4 / (375 * Real.sqrt 3) * h ≤ 8 / (375 * Real.sqrt 3) := by
        have hpos : 0 ≤ 4 / (375 * Real.sqrt 3) := by positivity
        calc 4 / (375 * Real.sqrt 3) * h ≤ 4 / (375 * Real.sqrt 3) * 2 :=
              mul_le_mul_of_nonneg_left hh2 hpos
          _ = 8 / (375 * Real.sqrt 3) := by ring
      have hterm2 : (1 / 5625 : ℝ) * h ^ 2 ≤ 4 / 5625 := by nlinarith
      linarith
    have : (3 + (2 / 15 : ℝ) * h ^ 2 - 4 / (375 * Real.sqrt 3) * h ^ 3 - (1 / 5625 : ℝ) * h ^ 4) -
        (3 + h ^ 2 / 9) =
        h ^ 2 * ((1 / 45 : ℝ) - 4 / (375 * Real.sqrt 3) * h - (1 / 5625 : ℝ) * h ^ 2) := by ring
    nlinarith [sq_nonneg h]
  have h_l0 : 3 + (1 / 5 : ℝ) * h ^ 2 - 2 / (375 * Real.sqrt 3) * h ^ 3 -
      (1 / 2500 : ℝ) * h ^ 4 ≥ 3 + h ^ 2 / 9 := by
    have hrem : (4 / 45 : ℝ) - 2 / (375 * Real.sqrt 3) * h - (1 / 2500 : ℝ) * h ^ 2 ≥ 0 := by
      have hterm1 : 2 / (375 * Real.sqrt 3) * h ≤ 4 / (375 * Real.sqrt 3) := by
        have hpos : 0 ≤ 2 / (375 * Real.sqrt 3) := by positivity
        calc 2 / (375 * Real.sqrt 3) * h ≤ 2 / (375 * Real.sqrt 3) * 2 :=
              mul_le_mul_of_nonneg_left hh2 hpos
          _ = 4 / (375 * Real.sqrt 3) := by ring
      have hhalf_ub : 4 / (375 * Real.sqrt 3) < 121 / 11250 := by
        have : 4 / (375 * Real.sqrt 3) = (8 / (375 * Real.sqrt 3)) / 2 := by ring
        linarith
      have hterm2 : (1 / 2500 : ℝ) * h ^ 2 ≤ 4 / 2500 := by nlinarith
      linarith
    have : (3 + (1 / 5 : ℝ) * h ^ 2 - 2 / (375 * Real.sqrt 3) * h ^ 3 - (1 / 2500 : ℝ) * h ^ 4) -
        (3 + h ^ 2 / 9) =
        h ^ 2 * ((4 / 45 : ℝ) - 2 / (375 * Real.sqrt 3) * h - (1 / 2500 : ℝ) * h ^ 2) := by ring
    nlinarith [sq_nonneg h]
  have _ := hx1
  have _ := hx2
  refine ⟨hcert, h_l1, h_l0, ?_, ?_⟩ <;> ring

/-! ### B25-3: 2-Line Kantorovich SOS Witness -/

theorem routeB_w25_kantorovich_sos_witness
    (m M E E2 d : ℝ) (hm : 0 ≤ m) (hM : 0 ≤ M) (hE2 : 0 ≤ E2) (hd : 0 ≤ d)
    (hrel : (m + M) * E = E2 + m * M + d) :
    ((m + M) * E) ^ 2 - 4 * m * M * E2 =
      (E2 - m * M) ^ 2 + 2 * d * (E2 + m * M) + d ^ 2 ∧
    4 * m * M * E2 ≤ ((m + M) * E) ^ 2 := by
  have hid : ((m + M) * E) ^ 2 - 4 * m * M * E2 =
      (E2 - m * M) ^ 2 + 2 * d * (E2 + m * M) + d ^ 2 := by
    rw [hrel]; ring
  have hineq : 4 * m * M * E2 ≤ ((m + M) * E) ^ 2 := by
    have hnonneg : 0 ≤ (E2 - m * M) ^ 2 + 2 * d * (E2 + m * M) + d ^ 2 := by
      have hmM : 0 ≤ m * M := mul_nonneg hm hM
      nlinarith [sq_nonneg (E2 - m * M), sq_nonneg d]
    linarith
  exact ⟨hid, hineq⟩

/-! ### B25-4: Single-Pair `C_pair = 10` Block-X SOS & Block-YZ Gershgorin Bounds -/

theorem routeB_w25_C_pair_exact_10_bounds (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    10 - 10 * (1 - 2 * c ^ 2) = 20 * c ^ 2 ∧
    0 ≤ 10 - 10 * (1 - 2 * c ^ 2) ∧
    8 ≤ 10 - (-2 * (1 - 2 * c ^ 2)) ∧
    5 * (2 * |c|) ≤ 10 := by
  have habs : |c| ≤ 1 := abs_le.mpr ⟨hc1, hc2⟩
  refine ⟨by ring, by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c], by linarith⟩

/-! ### B25-5: Exact Weighted `K_d`-Laplacian `#79` §4 Rationals on 4D & 3D `G_rem` -/

theorem routeB_w25_weighted_Kd_laplacian_4D_3D_rationals :
    (2 / 3 : ℝ) * (295521 / 119911 : ℝ) = 197014 / 119911 ∧
    (596 / 363 : ℝ) < 197014 / 119911 ∧
    (2 : ℝ) / (2 / (12 / 5 : ℝ) + 2 / (38 / 15 : ℝ)) + (8 / 3 : ℝ) / 3 = 3532 / 1665 ∧
    (2 : ℝ) / (2 / (98 / 39 : ℝ) + 2 / (37364 / 14127 : ℝ)) + (49659 / 17630 : ℝ) / 3 =
      55796488693 / 25049074230 ∧
    (2 : ℝ) / (2 / (194 / 77 : ℝ) + 2 / (37364 / 14127 : ℝ)) + (49659 / 17630 : ℝ) / 3 =
      110391162689 / 49519725790 := by
  norm_num

/-! ### B25-6: Gauss CF `1/48` & Pure Zero-Computer 4D `0.4242` / 3D `2.0508` & `2.0511` Certificates -/

theorem routeB_w25_gauss_cf_and_zero_computer_thresholds (u : ℝ) :
    3 * (16 + u ^ 2) ^ 2 + 96 * (16 + u ^ 2) - (48 + u ^ 2) ^ 2 = 2 * u ^ 2 * (u ^ 2 + 48) ∧
    (let b4 : ℝ := 4242 / 10000
     let M2 : ℝ := (25 / 48) * b4 ^ 4
     let x4 : ℝ := 3 * M2 / 4
     let cch : ℝ := (1 + x4 ^ 2 / 2 + x4 ^ 4 / 20) ^ 2
     3 / cch - 3 * M2 - (9 / 16) * cch * (3 * M2) ^ 2 + 197014 / 119911 > (51 / 2) * b4 ^ 2) ∧
    (let b3 : ℝ := 6836 / 10000
     let M2 : ℝ := (9 / 48) * b3 ^ 4
     let x3 : ℝ := 2 * M2 / 4
     let cch : ℝ := (1 + x3 ^ 2 / 2 + x3 ^ 4 / 20) ^ 2
     3 / cch - 2 * M2 - (9 / 16) * cch * (2 * M2) ^ 2 + 55796488693 / 25049074230 > 11 * b3 ^ 2) ∧
    (let b3 : ℝ := 6837 / 10000
     let M2 : ℝ := (9 / 48) * b3 ^ 4
     let x3 : ℝ := 2 * M2 / 4
     let cch : ℝ := (1 + x3 ^ 2 / 2 + x3 ^ 4 / 20) ^ 2
     3 / cch - 2 * M2 - (9 / 16) * cch * (2 * M2) ^ 2 + 110391162689 / 49519725790 > 11 * b3 ^ 2) := by
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> norm_num

/-! ### B25-7: Exact Heat-Kernel Perfect Square & 6-Variable `e1 e5` Annihilation Identity -/

theorem routeB_w25_hk_perfect_square_and_e1_e5_annihilation
    (a c2 x1 x2 x3 x4 x5 x6 : ℝ) :
    a ^ 4 / 48 - c2 * a ^ 2 / 3 + (4 / 3 : ℝ) * c2 ^ 2 = (a ^ 2 - 8 * c2) ^ 2 / 48 ∧
    (let e1 := x1 + x2 + x3 + x4 + x5 + x6
     let e4 :=
       x1 * x2 * x3 * x4 + x1 * x2 * x3 * x5 + x1 * x2 * x3 * x6 +
       x1 * x2 * x4 * x5 + x1 * x2 * x4 * x6 + x1 * x2 * x5 * x6 +
       x1 * x3 * x4 * x5 + x1 * x3 * x4 * x6 + x1 * x3 * x5 * x6 +
       x1 * x4 * x5 * x6 + x2 * x3 * x4 * x5 + x2 * x3 * x4 * x6 +
       x2 * x3 * x5 * x6 + x2 * x4 * x5 * x6 + x3 * x4 * x5 * x6
     let e5 :=
       x1 * x2 * x3 * x4 * x5 + x1 * x2 * x3 * x4 * x6 + x1 * x2 * x3 * x5 * x6 +
       x1 * x2 * x4 * x5 * x6 + x1 * x3 * x4 * x5 * x6 + x2 * x3 * x4 * x5 * x6
     let e6 := x1 * x2 * x3 * x4 * x5 * x6
     let e4_m1 := x2 * x3 * x4 * x5 + x2 * x3 * x4 * x6 + x2 * x3 * x5 * x6 +
                  x2 * x4 * x5 * x6 + x3 * x4 * x5 * x6
     let e4_m2 := x1 * x3 * x4 * x5 + x1 * x3 * x4 * x6 + x1 * x3 * x5 * x6 +
                  x1 * x4 * x5 * x6 + x3 * x4 * x5 * x6
     let e4_m3 := x1 * x2 * x4 * x5 + x1 * x2 * x4 * x6 + x1 * x2 * x5 * x6 +
                  x1 * x4 * x5 * x6 + x2 * x4 * x5 * x6
     let e4_m4 := x1 * x2 * x3 * x5 + x1 * x2 * x3 * x6 + x1 * x2 * x5 * x6 +
                  x1 * x3 * x5 * x6 + x2 * x3 * x5 * x6
     let e4_m5 := x1 * x2 * x3 * x4 + x1 * x2 * x3 * x6 + x1 * x2 * x4 * x6 +
                  x1 * x3 * x4 * x6 + x2 * x3 * x4 * x6
     let e4_m6 := x1 * x2 * x3 * x4 + x1 * x2 * x3 * x5 + x1 * x2 * x4 * x5 +
                  x1 * x3 * x4 * x5 + x2 * x3 * x4 * x5
     (4 * x1 ^ 2 - 1) * e4_m1 + (4 * x2 ^ 2 - 1) * e4_m2 + (4 * x3 ^ 2 - 1) * e4_m3 +
     (4 * x4 ^ 2 - 1) * e4_m4 + (4 * x5 ^ 2 - 1) * e4_m5 + (4 * x6 ^ 2 - 1) * e4_m6 =
       4 * e1 * e5 - 24 * e6 - 2 * e4) := by
  constructor <;> ring

/-! ### B25-8: Exact Haar Rough-Boundary Mass `2/3 + sqrt(3)/(4 pi) > 4/5` -/

theorem routeB_w25_haar_rough_boundary_gt_four_fifths :
    (64 : ℝ) * (355 / 113 : ℝ) ^ 2 < 675 ∧
    (4 / 5 : ℝ) < 2 / 3 + Real.sqrt 3 / (4 * Real.pi) := by
  constructor
  · norm_num
  · have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_gt : (1.732 : ℝ) < Real.sqrt 3 := by
      have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      nlinarith
    have hfrac : (2 / 15 : ℝ) < Real.sqrt 3 / (4 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith

#print axioms routeB_w25_L_plus_chord_and_schur_identities
#print axioms routeB_w25_S3_barta_boost_3_plus_h2_over_9
#print axioms routeB_w25_kantorovich_sos_witness
#print axioms routeB_w25_C_pair_exact_10_bounds
#print axioms routeB_w25_weighted_Kd_laplacian_4D_3D_rationals
#print axioms routeB_w25_gauss_cf_and_zero_computer_thresholds
#print axioms routeB_w25_hk_perfect_square_and_e1_e5_annihilation
#print axioms routeB_w25_haar_rough_boundary_gt_four_fifths

end SwarmWave46B25
