/-
SwarmWave50_D57.lean

Route D Wave 57 (WAVE57_SPECTRAL_MARKING_103_BOOST_AND_107_EXTERIOR.md, cleared E80):
Six zero-sorry algebraic/rational Lean 4.28.0 cores (D57-1 .. D57-6):
  1. routeD_w57_twostep_covariant_walk_and_1over16_factor (D57-1)
  2. routeD_w57_operator_midpoint_103_dom_and_rmid_certs (D57-2)
  3. routeD_w57_block_laplacian_kt1_and_sea_floor_deficit (D57-3)
  4. routeD_w57_cubic_surface_vs_tail_factorization (D57-4)
  5. routeD_w57_exact_variance_shift_identity (D57-5)
  6. routeD_w57_open_slab_gap_cert_and_kt1_exp_bound (D57-6)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave50_D57

/-- D57-1: 2-step covariant walk spectral window and 1/16 vs 1/12 structural factor. -/
theorem routeD_w57_twostep_covariant_walk_and_1over16_factor (E0 : ℝ) :
    ((6 - E0) ^ 2 - 6 = 30 - 12 * E0 + E0 ^ 2) ∧
    ((2 * Real.sqrt 3) ^ 2 - 6 = 6) ∧
    ((1 : ℝ) / 16 < 1 / 12) ∧
    (((1 : ℝ) / 12) / ((1 : ℝ) / 16) = 4 / 3) ∧
    ((16 : ℝ) / 30 > 1 / 3) := by
  refine ⟨by ring, ?_, by norm_num, by norm_num, by norm_num⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- D57-2: Operator-midpoint identity, #103 Eq. (83) dominance identity, and pure-rational
    R_mid < 1 certificates at flat 0.7057 > 2/3, mild 0.7335 > 0.7305, and pi-flux 0.8900. -/
theorem routeD_w57_operator_midpoint_103_dom_and_rmid_certs :
    (∀ c1 c2 h : ℝ,
      c1 + h * c2 = (1 / 8) * (1 + h) + (c1 - 1 / 8) + h * (c2 - 1 / 8)) ∧
    (∀ p D : ℝ, 1 - D / 4 ≠ 0 → 1 - (1 - 3 * p) * D ≠ 0 →
      1 / (1 - D / 4) - (4 * p) / (1 - (1 - 3 * p) * D) =
        (1 - 4 * p) * (1 - D) / ((1 - D / 4) * (1 - (1 - 3 * p) * D))) ∧
    (let Rmid : ℝ → ℝ → ℝ := fun g η =>
        g ^ 2 * (6 + 24 * η) / (16 * (1 - (g ^ 2 / 2 * (1 + g ^ 2 / 8)) / 4));
      (7057 : ℝ) / 10000 > 2 / 3 ∧ Rmid (7057 / 10000) 1 < 1 ∧
      (7335 : ℝ) / 10000 > 7305 / 10000 ∧ Rmid (7335 / 10000) (9 / 10) < 1 ∧
      Rmid (8900 / 10000) (1 / 2) < 1 ∧
      (18 : ℝ) / 16 * ((94 : ℝ) / 100) ^ 2 < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c1 c2 h; ring
  · intro p D h1 h2
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
    ring
  · dsimp only
    norm_num

/-- D57-3: Block-Laplacian exponent (3/4)(d - 1) KT-1 catch (SU(2) 9/4 vs U(1) 3/4 > 0)
    and #116 sea-floor deficit > 700x. -/
theorem routeD_w57_block_laplacian_kt1_and_sea_floor_deficit (d : ℝ) :
    ((5 / 2 : ℝ) * ((d - 1) / 2) - (d - 1) / 2 = (3 / 4) * (d - 1)) ∧
    ((3 / 4 : ℝ) * (4 - 1) = 9 / 4) ∧
    ((3 / 4 : ℝ) * (2 - 1) = 3 / 4 ∧ (3 / 4 : ℝ) > 0) ∧
    (((369 : ℝ) / 100) ^ 2 > 3 * ((200 : ℝ) / 94) ^ 2) ∧
    ((231 : ℝ) / 100 > 700 * ((21 : ℝ) / 6400)) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- D57-4: Exact 1-line cubic factorization for #113 surface-area vs exponential tail domination. -/
theorem routeD_w57_cubic_surface_vs_tail_factorization (x c A : ℝ) (hc : c ≠ 0) :
    (c / 2) * x ^ 3 - A * x ^ 2 + (16 / 27) * A ^ 3 / c ^ 2 =
      (c / 2) * (x - 4 * A / (3 * c)) ^ 2 * (x + 2 * A / (3 * c)) ∧
    (0 < c → 0 ≤ x → 0 ≤ A →
      0 ≤ (c / 2) * x ^ 3 - A * x ^ 2 + (16 / 27) * A ^ 3 / c ^ 2) := by
  have hid :
      (c / 2) * x ^ 3 - A * x ^ 2 + (16 / 27) * A ^ 3 / c ^ 2 =
        (c / 2) * (x - 4 * A / (3 * c)) ^ 2 * (x + 2 * A / (3 * c)) := by
    field_simp [hc]
    ring
  refine ⟨hid, ?_⟩
  intro hcpos hx hA
  rw [hid]
  positivity

/-- D57-5: Exact variance-shift identity Cov(X,Y) = E[(X-c)(Y-c)] - (μ-c)^2 <= E[(X-c)(Y-c)]. -/
theorem routeD_w57_exact_variance_shift_identity (X Y μ c_s : ℝ) :
    (X - μ) * (Y - μ) - (X - c_s) * (Y - c_s) + (μ - c_s) ^ 2 =
      (c_s - μ) * ((X - μ) + (Y - μ)) := by
  ring

/-- D57-6: #107 open-slab bulk-gap certificate at L = 501, b = 2.30, γ = 0.26
    and KT-1 non-decay bounds (L-1)/(4L) ∈ [1/5, 1/4) and exp(-π/4) > 9/20. -/
theorem routeD_w57_open_slab_gap_cert_and_kt1_exp_bound :
    let M501 : ℝ := 6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3
    (16 * M501 ^ 2 * (Real.exp (-250 * ((26 : ℝ) / 100)) + Real.exp (-500 * ((26 : ℝ) / 100))) <
      1 / 15625) ∧
    (∀ L : ℝ, 5 ≤ L → (1 : ℝ) / 5 ≤ (L - 1) / (4 * L) ∧ (L - 1) / (4 * L) < 1 / 4) ∧
    (Real.exp (-(Real.pi / 4)) > 9 / 20) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow65 : (2.7182818283 : ℝ) ^ (65 : ℕ) < (Real.exp 1) ^ (65 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hexp65 : (Real.exp 1) ^ (65 : ℕ) = Real.exp 65 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp65] at hpow65
    have hpos65 : (0 : ℝ) < Real.exp 65 := Real.exp_pos 65
    have hinv65 : Real.exp (-65) = (Real.exp 65)⁻¹ := Real.exp_neg 65
    have hle130 : Real.exp (-130) ≤ Real.exp (-65) :=
      Real.exp_le_exp.mpr (by norm_num)
    have heq1 : (-250 : ℝ) * (26 / 100) = -65 := by norm_num
    have heq2 : (-500 : ℝ) * (26 / 100) = -130 := by norm_num
    rw [heq1, heq2]
    have hMpos : (0 : ℝ) < 16 * (6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3) ^ 2 := by positivity
    have hbound1 :
        16 * (6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3) ^ 2 * (Real.exp (-65) + Real.exp (-130)) ≤
          32 * (6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3) ^ 2 * (Real.exp 65)⁻¹ := by
      rw [← hinv65]
      nlinarith
    have hnum :
        15625 * (32 * (6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3) ^ 2) <
          (2.7182818283 : ℝ) ^ (65 : ℕ) := by norm_num
    have hnum2 :
        15625 * (32 * (6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3) ^ 2) < Real.exp 65 :=
      lt_trans hnum hpow65
    have hdiv :
        32 * (6 * ((23 : ℝ) / 10) * (4 * 501) ^ 3) ^ 2 * (Real.exp 65)⁻¹ < 1 / 15625 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hpos65 (by norm_num : (0 : ℝ) < 15625)]
      linarith
    linarith
  · intro L hL
    have hLpos : (0 : ℝ) < 4 * L := by linarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hLpos]
      linarith
    · rw [div_lt_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 4)]
      linarith
  · have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hx : Real.pi / 4 < 0.7854 := by linarith
    have hexp_mono : Real.exp (Real.pi / 4) < Real.exp (0.7854 : ℝ) :=
      Real.exp_lt_exp.mpr hx
    have hbd := Real.exp_bound (x := (0.7854 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hbd
    have hup : Real.exp (0.7854 : ℝ) < (20 : ℝ) / 9 := by
      have h1 := (abs_le.mp hbd).2
      norm_num at h1 ⊢
      linarith
    have hup2 : Real.exp (Real.pi / 4) < 20 / 9 := lt_trans hexp_mono hup
    have hpos : (0 : ℝ) < Real.exp (Real.pi / 4) := Real.exp_pos _
    rw [Real.exp_neg, gt_iff_lt, inv_eq_one_div,
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 20) hpos]
    linarith

#print axioms routeD_w57_twostep_covariant_walk_and_1over16_factor
#print axioms routeD_w57_operator_midpoint_103_dom_and_rmid_certs
#print axioms routeD_w57_block_laplacian_kt1_and_sea_floor_deficit
#print axioms routeD_w57_cubic_surface_vs_tail_factorization
#print axioms routeD_w57_exact_variance_shift_identity
#print axioms routeD_w57_open_slab_gap_cert_and_kt1_exp_bound

end SwarmWave50_D57
