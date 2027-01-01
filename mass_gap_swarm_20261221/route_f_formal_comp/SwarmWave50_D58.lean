/-
SwarmWave50_D58.lean

Route D Wave 58 (WAVE58_MULTISCALE_COLLAR_FACTORIZATION_AND_B1_B2_CLOSURE.md, cleared E81):
Six zero-sorry algebraic/rational Lean 4.28.0 cores (D58-1 .. D58-6):
  1. routeD_w58_hierarchical_collar_series_and_diameter (D58-1)
  2. routeD_w58_sinh_lattice_sum_and_variance_cs_split (D58-2)
  3. routeD_w58_polaronic_star_cancellation_and_decay (D58-3)
  4. routeD_w58_finite_field_midpoint_riccati_and_cf7_piflux (D58-4)
  5. routeD_w58_one_color_flat_ceiling_cf2_cf4_certs (D58-5)
  6. routeD_w58_no_self_bootstrap_log_lower_bound_L501 (D58-6)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave50_D58

/-- D58-1: Hierarchical 2^{k(k+4)}-collar exact series weights, diameter coefficient 17/60 < 1/3,
    decay product slack 7/12 > 1/2, and product factorization. -/
theorem routeD_w58_hierarchical_collar_series_and_diameter (t : ℝ) :
    ((1 - (1 / 2 : ℝ) * t) * (1 + (1 / 3 : ℝ) * t) =
      1 - (1 / 6 : ℝ) * t - (1 / 6 : ℝ) * t ^ 2) ∧
    (3 * 6 + 14 * 2 = 46) ∧
    ((1 : ℝ) / 4 + (1 / 8) * (4 / 15) = 17 / 60 ∧ (17 : ℝ) / 60 < 1 / 3) ∧
    ((1 : ℝ) / 4 + (1 / 2) * (1 / 3) = 5 / 12 ∧ (1 : ℝ) - 5 / 12 = 7 / 12 ∧ (7 : ℝ) / 12 > 1 / 2) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num⟩

/-- D58-2: Exact 1-line sinh lattice-sum identity and variance-factorization Cauchy-Schwarz split. -/
theorem routeD_w58_sinh_lattice_sum_and_variance_cs_split :
    (∀ a b ε : ℝ, ε ≠ 0 →
      ε * ((1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2) = (ε * a - b) ^ 2) ∧
    (∀ a b ε : ℝ, 0 < ε → (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2) ∧
    (∀ u : ℝ, 2 * Real.cosh (2 * u) + 4 = 6 + 4 * Real.sinh u ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ε hε
    field_simp [hε]
    ring
  · intro a b ε hε
    have hne : ε ≠ 0 := ne_of_gt hε
    have hid : ε * ((1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2) = (ε * a - b) ^ 2 := by
      field_simp [hne]
      ring
    have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
    have hdiff : 0 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 := by
      nlinarith
    linarith
  · intro u
    have hc : Real.cosh (2 * u) = 1 + 2 * Real.sinh u ^ 2 := by
      have h1 := Real.cosh_two_mul u
      have h2 := Real.cosh_sq_sub_sinh_sq u
      linarith
    linarith

/-- D58-3: Polaronic-star cancellation (2 cosh x) / cosh^2 x = 2 / cosh x,
    cosh(1/2) > 9/8, and (8/9)^16 < 1/6. -/
theorem routeD_w58_polaronic_star_cancellation_and_decay :
    (∀ x : ℝ, (2 * Real.cosh x) / (Real.cosh x) ^ 2 = 2 / Real.cosh x) ∧
    (Real.cosh ((1 : ℝ) / 2) > 9 / 8) ∧
    (((8 : ℝ) / 9) ^ (16 : ℕ) < 1 / 6) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x
    have hch : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
    field_simp [hch]
  · rw [Real.cosh_eq, gt_iff_lt]
    have h1 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ) / 2) (by norm_num) 5
    have h2 : Real.exp (-(1 / 2 : ℝ)) = (Real.exp ((1 : ℝ) / 2))⁻¹ := Real.exp_neg _
    have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have h1' : (211 : ℝ) / 128 ≤ Real.exp ((1 : ℝ) / 2) := by
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      norm_num at h1 ⊢
      linarith
    have hbd := Real.exp_bound (x := (1 : ℝ) / 2) (n := 4) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hbd
    have hup : Real.exp ((1 : ℝ) / 2) ≤ (254 : ℝ) / 153 := by
      have hhi := (abs_le.mp hbd).2
      norm_num at hhi ⊢
      linarith
    have hinv : (153 : ℝ) / 254 ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 254) hpos]
      linarith
    rw [h2]
    linarith

/-- D58-4: Finite-field operator-midpoint identity, 3-line Riccati third-derivative identity,
    and pure-rational CF7 certificate R_pi(9368/10000) < 1 strictly past 9359/10000. -/
theorem routeD_w58_finite_field_midpoint_riccati_and_cf7_piflux :
    (∀ c1 c2 h m : ℝ,
      let mb := ((1 : ℝ) / 4 + m) / 2
      c1 + h * c2 = mb * (1 + h) + (c1 - mb) + h * (c2 - mb)) ∧
    (∀ r u0 u1 : ℝ, r ≠ 0 →
      -6 * u0 / r ^ 3 + 6 * u1 / r ^ 2 - 2 * u1 ^ 2 =
        -6 * (u0 - r * u1) / r ^ 3 - 2 * u1 ^ 2) ∧
    (let g : ℚ := 9368 / 10000
     let r : ℚ := 6 * g
     let v6 : ℚ := 14 + r ^ 2 / 16
     let v5 : ℚ := 12 + r ^ 2 / v6
     let v4 : ℚ := 10 + r ^ 2 / v5
     let v3 : ℚ := 8 + r ^ 2 / v4
     let v2 : ℚ := 6 + r ^ 2 / v3
     let v1 : ℚ := 4 + r ^ 2 / v2
     let u7 : ℚ := r / v1
     let m : ℚ := 1 - 3 * (u7 / r) - u7 ^ 2
     let D : ℚ := g ^ 2 * (1 + g ^ 2 / 8) / 2
     let η : ℚ := 1 / 2 - 2 * m
     let Rpi : ℚ := g ^ 2 * (6 + 24 * η) / (16 * (1 - D / 4))
     (414 : ℚ) / 10000 < m ∧ m < 1 / 16 ∧ Rpi < 1 ∧ g > 9359 / 10000) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c1 c2 h m
    dsimp only
    ring
  · intro r u0 u1 hr
    field_simp [hr]
    ring
  · dsimp only
    norm_num

/-- D58-5: Pure-rational 1-color flat ceiling certificates using even-depth CF2 at g = 74/100
    and even-depth CF4 at g = 7385/10000. -/
theorem routeD_w58_one_color_flat_ceiling_cf2_cf4_certs :
    (let g1 : ℚ := 74 / 100
     (15 / 2 : ℚ) * g1 * (g1 / (4 + g1 ^ 2 / 6)) > 1) ∧
    (let g2 : ℚ := 7385 / 10000
     let L4 : ℚ := g2 / (4 + g2 ^ 2 / (6 + g2 ^ 2 / (8 + g2 ^ 2 / 10)))
     (15 / 2 : ℚ) * g2 * L4 > 1) := by
  dsimp only
  norm_num

/-- D58-6: #107/#104 logarithmic no-self-bootstrap lower bound at L_0 = 501. -/
theorem routeD_w58_no_self_bootstrap_log_lower_bound_L501 :
    Real.log (16 * 15625 * (384 * ((23 : ℝ) / 10) * 501 ^ 3) ^ 2) > 63 ∧
    (((63 : ℝ) / 500) / ((3995 : ℝ) / 501000) > 15) := by
  refine ⟨?_, by norm_num⟩
  rw [gt_iff_lt, Real.lt_log_iff_exp_lt (by positivity)]
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow63 : (Real.exp 1) ^ (63 : ℕ) < (2.7182818286 : ℝ) ^ (63 : ℕ) :=
    pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hexp63 : (Real.exp 1) ^ (63 : ℕ) = Real.exp 63 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp63] at hpow63
  have hnum : (2.7182818286 : ℝ) ^ (63 : ℕ) <
      16 * 15625 * (384 * ((23 : ℝ) / 10) * 501 ^ 3) ^ 2 := by norm_num
  linarith

#print axioms routeD_w58_hierarchical_collar_series_and_diameter
#print axioms routeD_w58_sinh_lattice_sum_and_variance_cs_split
#print axioms routeD_w58_polaronic_star_cancellation_and_decay
#print axioms routeD_w58_finite_field_midpoint_riccati_and_cf7_piflux
#print axioms routeD_w58_one_color_flat_ceiling_cf2_cf4_certs
#print axioms routeD_w58_no_self_bootstrap_log_lower_bound_L501

end SwarmWave50_D58
