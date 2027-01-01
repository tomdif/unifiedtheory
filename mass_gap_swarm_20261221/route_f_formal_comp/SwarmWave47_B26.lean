/-
SwarmWave47_B26.lean

Route B Wave 26 (WAVE26_COUPLED_HK_ECOVER_POLCHINSKI_LSI_AND_1LOOP_CLIFT.md, cleared E75):
Eight zero-sorry algebraic/rational/SOS Lean 4.28.0 cores (B26-1 .. B26-8):
  1. routeB_w26_4d_k6_asymmetric_rational_chain (B26-1)
  2. routeB_w26_weighted_3d_chord_schur_perfect_squares (B26-2)
  3. routeB_w26_additive_tower_rww_young_sos (B26-3)
  4. routeB_w26_centered_bessel_pythagorean_q_hessian_sos (B26-4)
  5. routeB_w26_zero_6c2_absorption_and_convex_majorant (B26-5)
  6. routeB_w26_cW_1_48_and_psd_diff_norm_core (B26-6)
  7. routeB_w26_hodge_killing_split_and_single_pair_8_over_kappa (B26-7)
  8. routeB_w26_96_af_exponent_deficit_rational_brackets (B26-8)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave47_B26

/-- B26-1: Exact 4D per-pair asymmetric K_6 strict rational ordering chain. -/
theorem routeB_w26_4d_k6_asymmetric_rational_chain :
    (197014 : ℚ) / 119911 < 275587 / 167709 ∧
    (275587 : ℚ) / 167709 < 3072382868258 / 1868391247803 ∧
    (3072382868258 : ℚ) / 1868391247803 < 149276472405001 / 90755738431302 := by
  norm_num

/-- B26-2: Weighted 3D (L, L, al * L) chord Schur-complement perfect-square identities
    and strict denominator positivity at al = 10/9, L = 226/25, R = 4. -/
theorem routeB_w26_weighted_3d_chord_schur_perfect_squares
    (L al R c : ℝ)
    (hdx : al * L ^ 2 + al * L * R * c - 2 * R ^ 2 * c ^ 2 ≠ 0)
    (hdyz : al * L ^ 3 - (al + 2) * L * R ^ 2 + 2 * R ^ 3 * c ≠ 0)
    (hdm : al * L ^ 2 - al * L * R - 2 * R ^ 2 ≠ 0)
    (hdp : al * L ^ 2 + al * L * R - 2 * R ^ 2 ≠ 0) :
    let fx := ((2 * al + 1) * L - 3 * R * c) / (al * L ^ 2 + al * L * R * c - 2 * R ^ 2 * c ^ 2)
    let fyz := ((2 * al + 1) * L ^ 2 - (2 * al + 4) * L * R * c + (4 * c ^ 2 - 1) * R ^ 2) /
      (al * L ^ 3 - (al + 2) * L * R ^ 2 + 2 * R ^ 3 * c)
    let fp1 := ((2 * al + 1) * L - 3 * R) / (al * L ^ 2 + al * L * R - 2 * R ^ 2)
    let fm1 := ((2 * al + 1) * L + 3 * R) / (al * L ^ 2 - al * L * R - 2 * R ^ 2)
    let fchord := ((1 + c) / 2) * fp1 + ((1 - c) / 2) * fm1
    fyz - fx =
      (2 * R ^ 2 * (1 - c ^ 2) * ((1 + al) * L - 2 * R * c) ^ 2) /
        ((al * L ^ 2 + al * L * R * c - 2 * R ^ 2 * c ^ 2) *
          (al * L ^ 3 - (al + 2) * L * R ^ 2 + 2 * R ^ 3 * c)) ∧
    fchord - fyz =
      (4 * R ^ 2 * (1 - c ^ 2) * (al * L ^ 2 - R ^ 2) ^ 2) /
        ((al * L ^ 2 - al * L * R - 2 * R ^ 2) *
          (al * L ^ 2 + al * L * R - 2 * R ^ 2) *
          (al * L ^ 3 - (al + 2) * L * R ^ 2 + 2 * R ^ 3 * c)) ∧
    (0 : ℚ) < (10 / 9) * (226 / 25) ^ 2 - 4 * (10 / 9) * (226 / 25) - 32 ∧
    (0 : ℚ) < (10 / 9) * (226 / 25) ^ 3 - ((10 / 9) + 2) * 16 * (226 / 25) - 128 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [div_sub_div _ _ hdyz hdx, div_eq_div_iff (mul_ne_zero hdyz hdx) (mul_ne_zero hdx hdyz)]
    ring
  · have h2p : (2 : ℝ) * (al * L ^ 2 + al * L * R - 2 * R ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hdp
    have h2m : (2 : ℝ) * (al * L ^ 2 - al * L * R - 2 * R ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hdm
    have hdenL : (2 * (al * L ^ 2 + al * L * R - 2 * R ^ 2)) *
        (2 * (al * L ^ 2 - al * L * R - 2 * R ^ 2)) ≠ 0 := mul_ne_zero h2p h2m
    have hdenR : (al * L ^ 2 - al * L * R - 2 * R ^ 2) *
        (al * L ^ 2 + al * L * R - 2 * R ^ 2) *
        (al * L ^ 3 - (al + 2) * L * R ^ 2 + 2 * R ^ 3 * c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hdm hdp) hdyz
    rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ h2p h2m,
        div_sub_div _ _ hdenL hdyz, div_eq_div_iff (mul_ne_zero hdenL hdyz) hdenR]
    ring

/-- B26-3: Additive tower-coupled Relative Witten-Weyl Young SOS and triangle-inequality window. -/
theorem routeB_w26_additive_tower_rww_young_sos
    (cy h g : ℝ) (hcy : 0 < cy) :
    cy * h ^ 2 + g ^ 2 / cy - 2 * h * g = (cy * h - g) ^ 2 / cy ∧
    2 * h * g ≤ cy * h ^ 2 + g ^ 2 / cy := by
  have hcy_ne : cy ≠ 0 := ne_of_gt hcy
  have hid : cy * h ^ 2 + g ^ 2 / cy - 2 * h * g = (cy * h - g) ^ 2 / cy := by
    field_simp [hcy_ne]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (cy * h - g) ^ 2 / cy := by positivity
  linarith

/-- B26-4: Centered Bessel-Pythagorean Q-Hessian SOS witness. -/
theorem routeB_w26_centered_bessel_pythagorean_q_hessian_sos
    (C B lam a b : ℝ) (hlam : 0 < lam) :
    ((C + B ^ 2 / lam - lam) * a ^ 2 + lam * (a ^ 2 + b ^ 2)) - (C * a ^ 2 - 2 * B * a * b) =
      (lam * b + B * a) ^ 2 / lam ∧
    C * a ^ 2 - 2 * B * a * b ≤ (C + B ^ 2 / lam - lam) * a ^ 2 + lam * (a ^ 2 + b ^ 2) := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hid :
      ((C + B ^ 2 / lam - lam) * a ^ 2 + lam * (a ^ 2 + b ^ 2)) - (C * a ^ 2 - 2 * B * a * b) =
        (lam * b + B * a) ^ 2 / lam := by
    field_simp [hne]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (lam * b + B * a) ^ 2 / lam := by positivity
  linarith

/-- B26-5: Zero -6*c_2 absorption identity and convex majorant |4 r^2 t^2 - 1| <= 1 + 2 t^2. -/
theorem routeB_w26_zero_6c2_absorption_and_convex_majorant
    (a2 c2 R2 s2 r t : ℝ) (hr : r ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1) :
    (a2 / 8) * (R2 - s2) + c2 * (s2 - 6) =
      (a2 / 8) * (R2 - 6) + (a2 / 8 - c2) * (6 - s2) ∧
    |4 * r ^ 2 * t ^ 2 - 1| ≤ 1 + 2 * t ^ 2 := by
  constructor
  · ring
  · rw [abs_le]
    have h1 : (1 + 2 * t ^ 2) - (4 * r ^ 2 * t ^ 2 - 1) =
        2 * (1 - t ^ 2) + 4 * t ^ 2 * (1 - r ^ 2) := by ring
    have h2 : (1 + 2 * t ^ 2) + (4 * r ^ 2 * t ^ 2 - 1) =
        2 * t ^ 2 * (1 + 2 * r ^ 2) := by ring
    have hnn1 : 0 ≤ 2 * (1 - t ^ 2) + 4 * t ^ 2 * (1 - r ^ 2) := by nlinarith
    have hnn2 : 0 ≤ 2 * t ^ 2 * (1 + 2 * r ^ 2) := by positivity
    constructor <;> linarith

/-- B26-6: Exact c_W = (3 - 2Z)/(48 Z^2) identity and PSD-difference scalar norm core. -/
theorem routeB_w26_cW_1_48_and_psd_diff_norm_core
    (Z x y a b : ℝ) (hZ : Z ≠ 0)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    1 / (16 * Z ^ 2) - 1 / (24 * Z) = (3 - 2 * Z) / (48 * Z ^ 2) ∧
    |x - y| ≤ max a b := by
  constructor
  · field_simp [hZ]
    ring
  · rw [abs_le]
    constructor
    · linarith [le_max_right a b]
    · linarith [le_max_left a b]

/-- B26-7: Exact Hodge-Killing S^1 cancellation and single-S^3-pair 4 - 8/kappa rational core. -/
theorem routeB_w26_hodge_killing_split_and_single_pair_8_over_kappa
    (kap : ℝ) (hkap : kap ≠ 0) :
    (1 - 3 / (2 * kap)) - 1 / (2 * kap) = 1 - 2 / kap ∧
    4 * (1 - 2 / kap) = 4 - 8 / kap ∧
    (1 - 1 / (2 * kap)) - (-(1 / (2 * kap))) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hkap] <;> ring

/-- B26-8: OpenAI #96 asymptotic-freedom exponent-deficit rational brackets
    21 < 24 * pi^2 / 11 < 22 (N_tick = 22) and 9 < 12 * pi^2 / (11 * (4 - 2 sqrt 2)) < 10 (N_coarse = 10). -/
theorem routeB_w26_96_af_exponent_deficit_rational_brackets :
    (21 : ℝ) < (24 * Real.pi ^ 2) / 11 ∧
    (24 * Real.pi ^ 2) / 11 < 22 ∧
    (9 : ℝ) < (12 * Real.pi ^ 2) / (11 * (4 - 2 * Real.sqrt 2)) ∧
    (12 * Real.pi ^ 2) / (11 * (4 - 2 * Real.sqrt 2)) < 10 := by
  have hpi_lo : (314159 : ℝ) / 100000 < Real.pi := by
    linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (314160 : ℝ) / 100000 := by
    linarith [Real.pi_lt_d6]
  have hs2_lo : (141421 : ℝ) / 100000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_hi : Real.sqrt 2 < (141422 : ℝ) / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi2_lo : ((314159 : ℝ) / 100000) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < ((314160 : ℝ) / 100000) ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 11 * (4 - 2 * Real.sqrt 2) := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    nlinarith
  · rw [div_lt_iff₀ hden_pos]
    nlinarith

end SwarmWave47_B26

#print axioms SwarmWave47_B26.routeB_w26_4d_k6_asymmetric_rational_chain
#print axioms SwarmWave47_B26.routeB_w26_weighted_3d_chord_schur_perfect_squares
#print axioms SwarmWave47_B26.routeB_w26_additive_tower_rww_young_sos
#print axioms SwarmWave47_B26.routeB_w26_centered_bessel_pythagorean_q_hessian_sos
#print axioms SwarmWave47_B26.routeB_w26_zero_6c2_absorption_and_convex_majorant
#print axioms SwarmWave47_B26.routeB_w26_cW_1_48_and_psd_diff_norm_core
#print axioms SwarmWave47_B26.routeB_w26_hodge_killing_split_and_single_pair_8_over_kappa
#print axioms SwarmWave47_B26.routeB_w26_96_af_exponent_deficit_rational_brackets
