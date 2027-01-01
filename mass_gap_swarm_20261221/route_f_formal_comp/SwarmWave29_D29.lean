/-
SwarmWave29_D29.lean

Wave 29 Lean 4.28.0 Formal Certification of Route D Wave 29 Cores `D29-1..D29-4`
(ALL 4 GREEN-LIT in `route_e_redteam/AUDIT_WAVE27C_AND_WAVE29D.md` §3.5):
  1. `routeD_w29_tube_power_and_quaternion_radial` (`D29-1`):
     Exact `WILSON_TUBE_POWER` `10/23` arithmetic (`2 + 20/13 = 46/13`, `1 - 2/(46/13) = 10/23`,
     `3/7 = 69/161 < 70/161 = 10/23`) + 2-line quaternion projection/radial identities
     `(1 - r*c) + (1 - r) - (1 - c) = (1 - r)*(1 + c)`, `(1 - r^2) + (1 - r)^2 = 2*(1 - r)`,
     and chord norm identity `(r*c - 1)^2 + r^2*(1 - c^2) = (1 - r)^2 + 2*r*(1 - c)`.
  2. `routeD_w29_hk_complex_disk_and_odd_plaq_bound` (`D29-2`):
     Exact 1-line Heat-Kernel complex disk equivalence
     `x / (x^2 + y^2) ≥ 1 / b ↔ (x - b/2)^2 + y^2 ≤ (b/2)^2` (for `x > 0, b > 0`) +
     all-`b > 0` odd-plaquette bound `w_b^+(c) = cosh(b*c) > 0` and
     `|w_b^-(c)| ≤ tanh(b) * w_b^+(c)` for all `c ∈ [-1, 1]`.
  3. `routeD_w29_conformal_slit_and_ape2_response_21` (`D29-3`):
     Exact 3-line non-asymptotic conformal-slit inequality
     `u/s0 + √((u/s0)^2 + 1) = (1/s0)*(u + √(u^2 + s0^2)) ≤ (1/s0)*(u + √(u^2 + 1))`
     (plus exact `log` arsinh shift) + `WILSON_APE2_RESPONSE` bound
     `4*(1 - p)/(1 - 2*p) ≥ 551968708/25984354 > 21` for `p ∈ [448031292/10^9, 1/2)`.
  4. `routeD_w29_true_o2_involution_c84_and_chebyshev_u0_to_u8` (`D29-4`):
     Exact TRUE `O(2) = ℤ₂ ⋊ U(1)` reflection involution `(z, -1)*(z, -1) = (1, +1)` (vs Pin(2)) +
     `WILSON_APE2_FLIP` radial lower bound `118/9 - 2*√6 > 82121/10000` +
     exact Chebyshev second-kind commutator polynomial identity
     `U_l(1 - 2*y) = ∑_{m=0}^l (-1)^m * choose(l+m+1, 2m+1) * (4*y)^m` for `l = 0..8`.

Strictly zero `sorry`, zero `admit`, zero `native_decide`, zero warnings,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

namespace SwarmWave29D29

open Real Finset

noncomputable section

/-- TRUE `O(2) = ℤ₂ ⋊ U(1)` group multiplication on `(z, σ) ∈ ℂ × ℤ` (`σ = 1` rotation, `σ = -1` reflection). -/
def trueO2Mul (g h : ℂ × ℤ) : ℂ × ℤ :=
  (if g.2 = 1 then g.1 * h.1 else g.1 * h.1⁻¹, g.2 * h.2)

/-- Chebyshev polynomials of the second kind `U_l(x)`. -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Exact alternating binomial representation of `U_l(1 - 2y)`. -/
def chebUAlt (l : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (l + 1),
    ((-1 : ℝ) ^ m) * (Nat.choose (l + m + 1) (2 * m + 1) : ℝ) * (4 * y) ^ m

/-! ### Core `D29-1`: `WILSON_TUBE_POWER` `10/23` Arithmetic & 2-Line Quaternion Identities -/

theorem routeD_w29_tube_power_and_quaternion_radial :
    ((2 : ℝ) + 20 / 13 = 46 / 13) ∧
    ((1 : ℝ) - 2 / (46 / 13 : ℝ) = 10 / 23) ∧
    ((3 : ℝ) / 7 = 69 / 161 ∧ (69 : ℝ) / 161 < 70 / 161 ∧ (70 : ℝ) / 161 = 10 / 23) ∧
    (∀ r c : ℝ, (1 - r * c) + (1 - r) - (1 - c) = (1 - r) * (1 + c)) ∧
    (∀ r c : ℝ, r ≤ 1 → -1 ≤ c → (1 - c) ≤ (1 - r * c) + (1 - r)) ∧
    (∀ r : ℝ, (1 - r ^ 2) + (1 - r) ^ 2 = 2 * (1 - r)) ∧
    (∀ r c : ℝ, (r * c - 1) ^ 2 + r ^ 2 * (1 - c ^ 2) = (1 - r) ^ 2 + 2 * r * (1 - c)) := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro r c; ring
  · intro r c hr hc
    have hnonneg : 0 ≤ (1 - r) * (1 + c) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · intro r; ring
  · intro r c; ring

/-! ### Core `D29-2`: Heat-Kernel Complex Disk Equivalence & All-`b` Odd-Plaquette Bound -/

theorem routeD_w29_hk_complex_disk_and_odd_plaq_bound :
    (∀ x y b : ℝ, 0 < x → 0 < b →
      (x / (x ^ 2 + y ^ 2) ≥ 1 / b ↔ (x - b / 2) ^ 2 + y ^ 2 ≤ (b / 2) ^ 2)) ∧
    (∀ b c : ℝ, 0 < b → -1 ≤ c → c ≤ 1 →
      let wp := (Real.exp (b * c) + Real.exp (-(b * c))) / 2
      let wm := (Real.exp (b * c) - Real.exp (-(b * c))) / 2
      wp = Real.cosh (b * c) ∧ 0 < wp ∧ |wm| ≤ Real.tanh b * wp) := by
  constructor
  · intro x y b hx hb
    have hxy_pos : 0 < x ^ 2 + y ^ 2 := by positivity
    rw [ge_iff_le, div_le_div_iff₀ hb hxy_pos]
    constructor <;> intro h <;> nlinarith
  · intro b c hb hc_lo hc_hi
    dsimp only
    have hwp_eq : (Real.exp (b * c) + Real.exp (-(b * c))) / 2 = Real.cosh (b * c) :=
      (Real.cosh_eq (b * c)).symm
    have hwp_pos : 0 < (Real.exp (b * c) + Real.exp (-(b * c))) / 2 := by positivity
    refine ⟨hwp_eq, hwp_pos, ?_⟩
    have hwm_eq : (Real.exp (b * c) - Real.exp (-(b * c))) / 2 = Real.sinh (b * c) :=
      (Real.sinh_eq (b * c)).symm
    rw [hwp_eq, hwm_eq, Real.tanh_eq_sinh_div_cosh]
    have hcb_pos : 0 < Real.cosh b := Real.cosh_pos b
    have hcbc_pos : 0 < Real.cosh (b * c) := Real.cosh_pos (b * c)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcb_pos]
    have habs_le : |b * c| ≤ b := by
      rw [abs_mul, abs_of_pos hb]
      have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc_lo, hc_hi⟩
      nlinarith
    have hsinh_abs : |Real.sinh (b * c)| = Real.sinh |b * c| := by
      rcases le_total 0 (b * c) with hbc | hbc
      · rw [abs_of_nonneg hbc, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hbc)]
      · rw [abs_of_nonpos hbc, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hbc), Real.sinh_neg]
    have hcosh_abs : Real.cosh (b * c) = Real.cosh |b * c| := by
      rcases le_total 0 (b * c) with hbc | hbc
      · rw [abs_of_nonneg hbc]
      · rw [abs_of_nonpos hbc, Real.cosh_neg]
    rw [hsinh_abs, hcosh_abs]
    set u := |b * c| with hu_def
    have hu_le : u ≤ b := habs_le
    rw [Real.sinh_eq u, Real.cosh_eq u, Real.sinh_eq b, Real.cosh_eq b]
    have hdiff :
        ((Real.exp b - Real.exp (-b)) / 2) * ((Real.exp u + Real.exp (-u)) / 2) -
        ((Real.exp u - Real.exp (-u)) / 2) * ((Real.exp b + Real.exp (-b)) / 2) =
        (Real.exp (b - u) - Real.exp (-(b - u))) / 2 := by
      have h1 : Real.exp b * Real.exp (-u) = Real.exp (b - u) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (-b) * Real.exp u = Real.exp (-(b - u)) := by
        rw [← Real.exp_add]; ring_nf
      linarith [h1, h2]
    have hsub_nonneg : 0 ≤ b - u := by linarith
    have hexp_mono : Real.exp (-(b - u)) ≤ Real.exp (b - u) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

/-! ### Core `D29-3`: 3-Line Non-Asymptotic Conformal-Slit Inequality & `WILSON_APE2_RESPONSE` `> 21` -/

theorem routeD_w29_conformal_slit_and_ape2_response_21 :
    (∀ u s0 : ℝ, 0 ≤ u → 0 < s0 → s0 ≤ 1 →
      u / s0 + Real.sqrt ((u / s0) ^ 2 + 1) = (1 / s0) * (u + Real.sqrt (u ^ 2 + s0 ^ 2)) ∧
      u / s0 + Real.sqrt ((u / s0) ^ 2 + 1) ≤ (1 / s0) * (u + Real.sqrt (u ^ 2 + 1)) ∧
      Real.log (u / s0 + Real.sqrt ((u / s0) ^ 2 + 1)) ≤
        Real.log (u + Real.sqrt (u ^ 2 + 1)) + Real.log (1 / s0)) ∧
    (∀ p : ℝ, (448031292 : ℝ) / 1000000000 ≤ p → p < 1 / 2 →
      (4 : ℝ) * (1 - p) / (1 - 2 * p) ≥ (551968708 : ℝ) / 25984354 ∧
      (551968708 : ℝ) / 25984354 > 21) := by
  constructor
  · intro u s0 hu hs0_pos hs0_le
    have hs0_ne : s0 ≠ 0 := hs0_pos.ne'
    have hsqrt_eq : Real.sqrt ((u / s0) ^ 2 + 1) = (1 / s0) * Real.sqrt (u ^ 2 + s0 ^ 2) := by
      have hinner : (u / s0) ^ 2 + 1 = (1 / s0) ^ 2 * (u ^ 2 + s0 ^ 2) := by
        have hs02_ne : s0 ^ 2 ≠ 0 := pow_ne_zero 2 hs0_ne
        rw [div_pow, div_pow, one_pow, mul_add, mul_comm (1 / s0 ^ 2) (s0 ^ 2),
            mul_one_div, div_self hs02_ne]
        ring
      rw [hinner, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h_eq : u / s0 + Real.sqrt ((u / s0) ^ 2 + 1) =
        (1 / s0) * (u + Real.sqrt (u ^ 2 + s0 ^ 2)) := by
      rw [hsqrt_eq]; ring
    have hsq_le : Real.sqrt (u ^ 2 + s0 ^ 2) ≤ Real.sqrt (u ^ 2 + 1) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have h_le : u / s0 + Real.sqrt ((u / s0) ^ 2 + 1) ≤
        (1 / s0) * (u + Real.sqrt (u ^ 2 + 1)) := by
      rw [h_eq]
      have hinv_pos : 0 ≤ 1 / s0 := by positivity
      nlinarith
    have h_log : Real.log (u / s0 + Real.sqrt ((u / s0) ^ 2 + 1)) ≤
        Real.log (u + Real.sqrt (u ^ 2 + 1)) + Real.log (1 / s0) := by
      have h_lhs_pos : 0 < u / s0 + Real.sqrt ((u / s0) ^ 2 + 1) := by
        have h1 : 0 < Real.sqrt ((u / s0) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
        have h2 : 0 ≤ u / s0 := by positivity
        linarith
      have h_rhs1_pos : 0 < u + Real.sqrt (u ^ 2 + 1) := by
        have h1 : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
        linarith
      have h_inv_pos : 0 < 1 / s0 := by positivity
      calc
        Real.log (u / s0 + Real.sqrt ((u / s0) ^ 2 + 1))
            ≤ Real.log ((1 / s0) * (u + Real.sqrt (u ^ 2 + 1))) :=
              Real.log_le_log h_lhs_pos h_le
        _ = Real.log (1 / s0) + Real.log (u + Real.sqrt (u ^ 2 + 1)) :=
              Real.log_mul h_inv_pos.ne' h_rhs1_pos.ne'
        _ = Real.log (u + Real.sqrt (u ^ 2 + 1)) + Real.log (1 / s0) := add_comm _ _
    exact ⟨h_eq, h_le, h_log⟩
  · intro p hp_lo hp_hi
    have hd_pos : 0 < 1 - 2 * p := by linarith
    constructor
    · rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 25984354) hd_pos]
      nlinarith
    · norm_num

/-! ### Core `D29-4`: TRUE `O(2)` Involution, `c_{84} > 82121/10000`, & Chebyshev `U_0..U_8` -/

theorem routeD_w29_true_o2_involution_c84_and_chebyshev_u0_to_u8 :
    (∀ z : ℂ, z ≠ 0 → trueO2Mul (z, -1) (z, -1) = (1, 1)) ∧
    ((82121 : ℝ) / 10000 < 118 / 9 - 2 * Real.sqrt 6) ∧
    (∀ y : ℝ,
      chebU 0 (1 - 2 * y) = chebUAlt 0 y ∧
      chebU 1 (1 - 2 * y) = chebUAlt 1 y ∧
      chebU 2 (1 - 2 * y) = chebUAlt 2 y ∧
      chebU 3 (1 - 2 * y) = chebUAlt 3 y ∧
      chebU 4 (1 - 2 * y) = chebUAlt 4 y ∧
      chebU 5 (1 - 2 * y) = chebUAlt 5 y ∧
      chebU 6 (1 - 2 * y) = chebUAlt 6 y ∧
      chebU 7 (1 - 2 * y) = chebUAlt 7 y ∧
      chebU 8 (1 - 2 * y) = chebUAlt 8 y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp [trueO2Mul, mul_inv_cancel₀ hz]
  · have hsq6_nonneg : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    have hsq6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h_lt : (2 * Real.sqrt 6) ^ 2 < (118 / 9 - 82121 / 10000 : ℝ) ^ 2 := by
      have : (2 * Real.sqrt 6) ^ 2 = 24 := by
        rw [mul_pow, hsq6_sq]; norm_num
      rw [this]; norm_num
    nlinarith
  · intro y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [chebU, chebUAlt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.choose]
      try ring

end

end SwarmWave29D29

#print axioms SwarmWave29D29.routeD_w29_tube_power_and_quaternion_radial
#print axioms SwarmWave29D29.routeD_w29_hk_complex_disk_and_odd_plaq_bound
#print axioms SwarmWave29D29.routeD_w29_conformal_slit_and_ape2_response_21
#print axioms SwarmWave29D29.routeD_w29_true_o2_involution_c84_and_chebyshev_u0_to_u8
