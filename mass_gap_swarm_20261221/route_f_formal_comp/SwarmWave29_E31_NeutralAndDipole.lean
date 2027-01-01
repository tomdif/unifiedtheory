/-
SwarmWave29_E31_NeutralAndDipole.lean

Wave 29 Lean 4.28.0 Formal Certification of Route E Wave 31–32 & OpenAI/Route C Cores (`E31-1..E31-4`):
  1. `routeE_w31_neutral_tubes_kappa_gbr1186_and_telescoping` (`E31-1`):
     `WILSON_NEUTRAL_TUBES` exact `N4` constant `κ = 1 - 8/π² ∈ (1894/10000, 1895/10000)` +
     `GBR1186` fractions (`505/100 ≤ 6`, `1/100 - J/5 ≤ -J/6`, `1/100 - J/12 ≤ -J/16` for `J ≥ 2`) +
     exact §5 cube telescoping `t*(1 + (2*t - 1)*(1 + 2*t + 4*t^2)) = 8*t^4` and unit-cube slack.
  2. `routeE_w31_invariant_tubes_and_weighted_forest_kruskal` (`E31-2`):
     `WILSON_INVARIANT_TUBES` §4 grid inequalities (`7/16 > 1/4`, `27/40 > 1/4`, `(8/9)^2/16 = 4/81 > 0`)
     and §5 cube telescoping `B^2 + (2B-1)B^2 + (2B-1)(2B)B^2 + B(4B^2)B = 8B^4` +
     `WILSON_WEIGHTED_FOREST` Kruskal bounds `7*M(j) ≤ 24*(j - 1)` for `j = 2..8`,
     `1 - 7/24 = 17/24 > 1/2`, exact 48th-power integer check `3^34 * 2^48 < 3^24 * 4^34`,
     and genuine real-rpow compatibility `(3/4 : ℝ)^(17/24 : ℝ) < √3 / 2`.
  3. `routeE_w31_hk_herglotz_ratio_and_stokes_dipole` (`E31-3`):
     Route E `Theorem E31-2` exact HK/Wilson Herglotz prefactor ratio `9*π²/22 > 4` (and `> 4037/1000`) +
     exact finite-`V` Stokes-dipole cancellation identity and boundary-exit triangle bound
     `-(γ_+^2 + γ_-^2)/(2*V) ≤ 0`.
  4. `routeE_w31_gaussian_quarter_character_and_k3_bound` (`E31-4`):
     Route C Wave 27 `Thm W27-2A` + `Patch C27-1` exact `SU(2)` character inequalities at `i σ_3`:
     `(2j + 1) - (-1)^j ≥ 0` (integer spin `j ∈ ℕ`, `= 4` at `j = 1`),
     `(2k + 2) - 0 ≥ 2 > 0` (half-integer spin `j = k + 1/2`, fixing `Patch C27-1`!),
     `4 * a_1 ≤ M(I)` from `M(i σ_3) ≥ 0`, and uniform `k ≥ 3` (`d ≥ 4`) bound
     `8 / d^4 ≤ 1/32 < 1/18 = ((√3/2)^4 * (2^3 / 3^4))`.

Strictly zero `sorry`, zero `admit`, zero `native_decide`, zero warnings,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

namespace SwarmWave29E31

open Real Finset

noncomputable section

/-- Maximal induced edge counts `M(j)` of `j`-vertex subsets in `K_{2,2,2,2}` (`j = 1..8`). -/
def kruskalMaxEdges : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 9
  | 6 => 13
  | 7 => 18
  | 8 => 24
  | _ => 0

/-! ### Core `E31-1`: `WILSON_NEUTRAL_TUBES` `N4` Constant, `GBR1186`, & §5 Telescoping -/

theorem routeE_w31_neutral_tubes_kappa_gbr1186_and_telescoping :
    ((1894 : ℝ) / 10000 < 1 - 8 / Real.pi ^ 2 ∧ 1 - 8 / Real.pi ^ 2 < (1895 : ℝ) / 10000) ∧
    (∀ J : ℝ, 2 ≤ J →
      (505 : ℝ) / 100 ≤ 6 ∧
      (1 : ℝ) / 100 - J / 5 ≤ -J / 6 ∧
      (1 : ℝ) / 100 - J / 12 ≤ -J / 16) ∧
    (∀ t : ℝ, t * (1 + (2 * t - 1) * (1 + 2 * t + 4 * t ^ 2)) = 8 * t ^ 4) ∧
    (∀ P Q : ℝ, 0 < P → 0 < Q →
      let t := 1 + 2 * P / Q
      P - Q * (t - 1 / 8) = -P - (7 / 8) * Q ∧
      P - Q * (t - 1 / 8) < -(1 / 2) * Q * t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    have hpi2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
    have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
    constructor
    · have h8_lt : (8 : ℝ) / Real.pi ^ 2 < (8 : ℝ) / (3.141592 : ℝ) ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi2_lo
      have hnum : (8 : ℝ) / (3.141592 : ℝ) ^ 2 < 1 - (1894 : ℝ) / 10000 := by norm_num
      linarith
    · have h8_gt : (8 : ℝ) / (3.141593 : ℝ) ^ 2 < (8 : ℝ) / Real.pi ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) hpi2_pos hpi2_hi
      have hnum : 1 - (1895 : ℝ) / 10000 < (8 : ℝ) / (3.141593 : ℝ) ^ 2 := by norm_num
      linarith
  · intro J hJ
    refine ⟨by norm_num, by linarith, by linarith⟩
  · intro t; ring
  · intro P Q hP hQ
    dsimp only
    have hQ_ne : Q ≠ 0 := hQ.ne'
    have hmul : Q * (2 * P / Q) = 2 * P := mul_div_cancel₀ (2 * P) hQ_ne
    constructor
    · linarith [show Q * (1 + 2 * P / Q - 1 / 8) = (7 / 8) * Q + Q * (2 * P / Q) by ring, hmul]
    · linarith [show Q * (1 + 2 * P / Q - 1 / 8) = (7 / 8) * Q + Q * (2 * P / Q) by ring,
                show -(1 / 2) * Q * (1 + 2 * P / Q) = -(1 / 2) * Q - (1 / 2) * (Q * (2 * P / Q)) by ring,
                hmul]

/-! ### Core `E31-2`: `WILSON_INVARIANT_TUBES` §4–§5 & `WILSON_WEIGHTED_FOREST` Kruskal Bounds -/

theorem routeE_w31_invariant_tubes_and_weighted_forest_kruskal :
    ((1 : ℝ) / 4 < 7 / 16 ∧ (1 : ℝ) / 4 < 27 / 40 ∧ ((8 : ℝ) / 9) ^ 2 / 16 = 4 / 81 ∧ (0 : ℝ) < 4 / 81) ∧
    (∀ B : ℝ, B ^ 2 + (2 * B - 1) * B ^ 2 + (2 * B - 1) * (2 * B) * B ^ 2 + B * (4 * B ^ 2) * B = 8 * B ^ 4) ∧
    (∀ j ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset ℕ), 7 * kruskalMaxEdges j ≤ 24 * (j - 1)) ∧
    ((1 : ℝ) - 7 / 24 = 17 / 24 ∧ (1 : ℝ) / 2 < 17 / 24) ∧
    ((3 : ℕ) ^ 34 * 2 ^ 48 < 3 ^ 24 * 4 ^ 34) ∧
    (((3 : ℝ) / 4) ^ ((17 : ℝ) / 24) < Real.sqrt 3 / 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro B; ring
  · intro j hj
    fin_cases hj <;> decide
  · norm_num
  · have h_half : Real.sqrt 3 / 2 = ((3 : ℝ) / 4) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]
    rw [h_half]
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)

/-! ### Core `E31-3`: HK Herglotz Ratio `9π²/22 > 4` & Finite-`V` Stokes-Dipole Cancellation -/

theorem routeE_w31_hk_herglotz_ratio_and_stokes_dipole :
    (let h_af : ℝ := 11 / (6 * Real.pi)
     (6 * Real.pi / h_af) / 8 = 9 * Real.pi ^ 2 / 22 ∧
     (4037 : ℝ) / 1000 < 9 * Real.pi ^ 2 / 22 ∧
     (4 : ℝ) < 9 * Real.pi ^ 2 / 22) ∧
    (∀ V γp γm G0 G1 G2 : ℝ, 0 < V →
      let dp := γp / V
      let dm := γm / V
      2 * G0 - (G0 + G1 * dp + (1 / 2) * G2 * dp ^ 2) - (G0 - G1 * dm + (1 / 2) * G2 * dm ^ 2) =
        ((γm - γp) / V) * G1 - ((γp ^ 2 + γm ^ 2) / (2 * V ^ 2)) * G2) ∧
    (∀ V γp γm : ℝ, 0 < V → -((γp ^ 2 + γm ^ 2) / (2 * V)) ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hpi_pos : 0 < Real.pi := by linarith
    have hratio : 6 * Real.pi / (11 / (6 * Real.pi)) / 8 = 9 * Real.pi ^ 2 / 22 := by
      have h1 : (6 * Real.pi) / (11 / (6 * Real.pi)) = 36 * Real.pi ^ 2 / 11 := by
        rw [div_div_eq_mul_div]; ring
      rw [h1]; ring
    have hpi2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    refine ⟨hratio, ?_, ?_⟩ <;> nlinarith
  · intro V γp γm G0 G1 G2 hV
    dsimp only
    ring
  · intro V γp γm hV
    have hpos : 0 ≤ (γp ^ 2 + γm ^ 2) / (2 * V) := by positivity
    linarith

/-! ### Core `E31-4`: Gaussian `1/4` Character Inequalities (`Patch C27-1`) & Uniform `k ≥ 3` Bound -/

theorem routeE_w31_gaussian_quarter_character_and_k3_bound :
    (∀ j : ℕ, (0 : ℝ) ≤ (2 * (j : ℝ) + 1) - (-1 : ℝ) ^ j) ∧
    ((2 * (1 : ℝ) + 1) - (-1 : ℝ) ^ 1 = 4) ∧
    (∀ j : ℕ, 1 ≤ j → (4 : ℝ) ≤ (2 * (j : ℝ) + 1) - (-1 : ℝ) ^ j) ∧
    (∀ k : ℕ, (2 : ℝ) ≤ (2 * ((k : ℝ) + 1 / 2) + 1) - 0) ∧
    (∀ (n : ℕ) (a b : Fin n → ℝ) (a1 : ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → 0 ≤ a1 →
      (let MI := 3 * a1 + ∑ i : Fin n, ((2 * (i.1 : ℝ) + 1) * a i + (2 * (i.1 : ℝ) + 2) * b i)
       let Mj := (-1) * a1 + ∑ i : Fin n, ((-1 : ℝ) ^ i.1 * a i + 0 * b i)
       0 ≤ Mj → 4 * a1 ≤ MI)) ∧
    (∀ d : ℝ, 4 ≤ d → (8 : ℝ) / d ^ 4 ≤ 1 / 32 ∧ (1 : ℝ) / 32 < 1 / 18) ∧
    ((Real.sqrt 3 / 2) ^ 4 * ((2 : ℝ) ^ 3 / 3 ^ 4) = 1 / 18) := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hpow : (-1 : ℝ) ^ j ≤ 1 := by
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by ring, pow_mul]; norm_num
      · rw [pow_succ, pow_mul]; norm_num
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  · intro j hj
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [show m + m = 2 * m by ring, pow_mul]
      have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast]
      norm_num
      linarith
    · have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [pow_succ, pow_mul]
      have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      norm_num
      linarith
  · intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  · intro n a b a1 ha hb ha1
    dsimp only
    intro hMj
    have hsum_ge : 0 ≤ ∑ i : Fin n,
        (((2 * (i.1 : ℝ) + 1) - (-1 : ℝ) ^ i.1) * a i + (2 * (i.1 : ℝ) + 2) * b i) := by
      apply Finset.sum_nonneg
      intro i _
      have hpow : (-1 : ℝ) ^ i.1 ≤ 1 := by
        rcases Nat.even_or_odd i.1 with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, show m + m = 2 * m by ring, pow_mul]; norm_num
        · rw [hm, pow_succ, pow_mul]; norm_num
      have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      have h1 : 0 ≤ ((2 * (i.1 : ℝ) + 1) - (-1 : ℝ) ^ i.1) * a i :=
        mul_nonneg (by linarith) (ha i)
      have h2 : 0 ≤ (2 * (i.1 : ℝ) + 2) * b i := mul_nonneg (by linarith) (hb i)
      linarith
    have hdiff :
        (3 * a1 + ∑ i : Fin n, ((2 * (i.1 : ℝ) + 1) * a i + (2 * (i.1 : ℝ) + 2) * b i)) -
        ((-1) * a1 + ∑ i : Fin n, ((-1 : ℝ) ^ i.1 * a i + 0 * b i)) =
        4 * a1 + ∑ i : Fin n,
          (((2 * (i.1 : ℝ) + 1) - (-1 : ℝ) ^ i.1) * a i + (2 * (i.1 : ℝ) + 2) * b i) := by
      have hsub :
          (∑ i : Fin n, ((2 * (i.1 : ℝ) + 1) * a i + (2 * (i.1 : ℝ) + 2) * b i)) -
          (∑ i : Fin n, ((-1 : ℝ) ^ i.1 * a i + 0 * b i)) =
          ∑ i : Fin n,
            (((2 * (i.1 : ℝ) + 1) - (-1 : ℝ) ^ i.1) * a i + (2 * (i.1 : ℝ) + 2) * b i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      linarith
    linarith
  · intro d hd
    have hd4 : (256 : ℝ) ≤ d ^ 4 := by
      have h1 : (4 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd 4
      norm_num at h1; exact h1
    have hd4_pos : 0 < d ^ 4 := by linarith
    constructor
    · rw [div_le_div_iff₀ hd4_pos (by norm_num : (0 : ℝ) < 32)]
      linarith
    · norm_num
  · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
    rw [div_pow, hsq3_4]; norm_num

end

end SwarmWave29E31

#print axioms SwarmWave29E31.routeE_w31_neutral_tubes_kappa_gbr1186_and_telescoping
#print axioms SwarmWave29E31.routeE_w31_invariant_tubes_and_weighted_forest_kruskal
#print axioms SwarmWave29E31.routeE_w31_hk_herglotz_ratio_and_stokes_dipole
#print axioms SwarmWave29E31.routeE_w31_gaussian_quarter_character_and_k3_bound
