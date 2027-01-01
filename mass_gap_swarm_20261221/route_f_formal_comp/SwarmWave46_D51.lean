/-
  SwarmWave46_D51.lean
  Route F (Agent 6) — Wave 46 Lean 4.28.0 Certification of Route D Wave 51
  (`D51-1` .. `D51-6`, cleared by Route E Wave 69 `AUDIT_WAVE69_99_100_AND_51D.md`).

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
  Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SwarmWave46D51

/-! ### D51-1: Plaquette Chord Split Identity -/

theorem routeD_w51_plaquette_chord_split (c1 c2 : ℝ) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) :
    ((1 - c1) + (1 - c2)) - (1 - c1 * c2) = (1 - c1) * (1 - c2) ∧
    1 - c1 * c2 ≤ (1 - c1) + (1 - c2) := by
  have hid : ((1 - c1) + (1 - c2)) - (1 - c1 * c2) = (1 - c1) * (1 - c2) := by ring
  have hnn : 0 ≤ (1 - c1) * (1 - c2) := mul_nonneg (by linarith) (by linarith)
  exact ⟨hid, by linarith⟩

/-! ### D51-2: Exact `#96` Eq. (4) Gaussian-Integrated Golden-Ratio Constants -/

theorem routeD_w51_golden_ratio_gaussian_constants
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    8 * ((1 - θ)⁻¹ - 1) / θ ^ 2 = 8 / (θ * (1 - θ)) ∧
    32 ≤ 8 / (θ * (1 - θ)) ∧
    (let θ_g : ℝ := (3 - Real.sqrt 5) / 2
     8 * ((1 - θ_g) ^ (-2 : ℤ) - 1) / θ_g ^ 2 = 4 * (11 + 5 * Real.sqrt 5)) ∧
    (8 * ((1 - (1 / 2 : ℝ)) ^ (-2 : ℤ) - 1) / (1 / 2 : ℝ) ^ 2 = 96) := by
  have h1mθ : 1 - θ ≠ 0 := by linarith
  have hθne : θ ≠ 0 := ne_of_gt hθ0
  have hid1 : 8 * ((1 - θ)⁻¹ - 1) / θ ^ 2 = 8 / (θ * (1 - θ)) := by
    field_simp [h1mθ, hθne]
    ring
  have hlb : 32 ≤ 8 / (θ * (1 - θ)) := by
    rw [le_div_iff₀ (mul_pos hθ0 (by linarith))]
    nlinarith [sq_nonneg (2 * θ - 1)]
  have hgold :
      (let θ_g : ℝ := (3 - Real.sqrt 5) / 2
       8 * ((1 - θ_g) ^ (-2 : ℤ) - 1) / θ_g ^ 2 = 4 * (11 + 5 * Real.sqrt 5)) := by
    dsimp only
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq5_lt : Real.sqrt 5 < 3 := by
      have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      nlinarith
    have hθg_ne : (3 - Real.sqrt 5) / 2 ≠ 0 := by linarith
    rw [zpow_neg, zpow_two, ← sq, div_eq_iff (pow_ne_zero 2 hθg_ne)]
    have hmul : (1 - (3 - Real.sqrt 5) / 2) ^ 2 * ((3 + Real.sqrt 5) / 2) = 1 := by
      nlinarith [hsq5]
    have hinv : ((1 - (3 - Real.sqrt 5) / 2) ^ 2)⁻¹ = (3 + Real.sqrt 5) / 2 :=
      (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hinv]
    nlinarith [hsq5]
  have hhalf : 8 * ((1 - (1 / 2 : ℝ)) ^ (-2 : ℤ) - 1) / (1 / 2 : ℝ) ^ 2 = 96 := by
    norm_num
  exact ⟨hid1, hlb, hgold, hhalf⟩

/-! ### D51-3: Exact `K_6` Collinear-Perp Conductance Eigenvalues on `1^\perp` -/

theorem routeD_w51_K6_collinear_perp_eigenvalues
    (wc wp : ℝ) (hwc : 0 < wc) (hwp : 0 < wp) :
    let gc := 1 / (4 * wc)
    let gp := 1 / (4 * wp)
    2 / (2 * (6 * gp)) = (2 / 3 : ℝ) * wp ∧
    2 / (2 * (2 * gc + 4 * gp)) = 2 * wc * wp / (wp + 2 * wc) := by
  intro gc gp
  have hwc_ne : wc ≠ 0 := ne_of_gt hwc
  have hwp_ne : wp ≠ 0 := ne_of_gt hwp
  have hden_ne : wp + 2 * wc ≠ 0 := by linarith
  constructor
  · dsimp [gp]; field_simp [hwp_ne]; ring
  · dsimp [gc, gp]; field_simp [hwc_ne, hwp_ne, hden_ne]; ring

/-! ### D51-4: Exact Weighted 3D `α = 27/23` Balance & Positivity Certificate -/

theorem routeD_w51_weighted_3d_positivity_cert (u : ℝ) (hu0 : 0 ≤ u) (hu16 : u ≤ 16) :
    (8 : ℝ) / (308 / 27 : ℝ) + (4 : ℝ) / (308 / 23 : ℝ) = 1 ∧
    (29550739680 : ℝ) - 101269035 * 256 = 3625866720 ∧
    0 ≤ u * (531441 * u ^ 3 - 101269035 * u ^ 2 + 2475965394 * u + 29550739680) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hcubic : 0 ≤ 531441 * u ^ 3 - 101269035 * u ^ 2 + 2475965394 * u + 29550739680 := by
    have hu2 : u ^ 2 ≤ 256 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    nlinarith
  exact mul_nonneg hu0 hcubic

/-! ### D51-5: Exact 4D Bethe Tree Ceiling `28 / 153` -/

theorem routeD_w51_4d_bethe_ceiling :
    (3 + (5 / 3 : ℝ)) / (51 / 2 : ℝ) = 28 / 153 ∧
    (42668 / 100000 : ℝ) ^ 2 < 28 / 153 ∧
    (28 / 153 : ℝ) < (42780 / 100000 : ℝ) ^ 2 := by
  norm_num

/-! ### D51-6: Pure Rational Zero-Computer Wave 51 4D `0.42668` & 3D `L_{5/6}` `0.69923` Certificates -/

theorem routeD_w51_zero_computer_4d_3d_certs :
    (let b4 : ℝ := 42668 / 100000
     let Cd4 : ℝ := b4 ^ 4 / 96 + (30 * 25 : ℝ) / (16 * 96 * 96) * b4 ^ 8
     6 * Cd4 / (1 - 36 * Cd4 / b4 ^ 2) + (51 / 2) * b4 ^ 2 < 3 + 164481 / 100000) ∧
    (let b3 : ℝ := 69923 / 100000
     let Cd3 : ℝ := b3 ^ 4 / 96 + (20 * 9 : ℝ) / (16 * 96 * 96) * b3 ^ 8
     4 * Cd3 / (1 - 28 * Cd3 / b3 ^ 2) + (308 / 27 - 1) * b3 ^ 2 < 3 + 210055 / 100000 ∧
     4 * Cd3 / (1 - (28 * 23 / 27 : ℝ) * Cd3 / b3 ^ 2) + (308 / 23 - 1) * b3 ^ 2 <
       3 + 307194 / 100000) := by
  norm_num

#print axioms routeD_w51_plaquette_chord_split
#print axioms routeD_w51_golden_ratio_gaussian_constants
#print axioms routeD_w51_K6_collinear_perp_eigenvalues
#print axioms routeD_w51_weighted_3d_positivity_cert
#print axioms routeD_w51_4d_bethe_ceiling
#print axioms routeD_w51_zero_computer_4d_3d_certs

end SwarmWave46D51
