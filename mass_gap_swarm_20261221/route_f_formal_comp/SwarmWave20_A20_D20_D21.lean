import Mathlib

/-!
# Wave 20 Lean 4.28.0 Formal Certification (`SwarmWave20_A20_D20_D21.lean`)

Certifies all **13 / 13** Route-E-cleared algebraic, combinatorial, matrix, and calculus cores
from `route_e_redteam/AUDIT_WAVE20A_20D_21D_23C.md` (strictly zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms — strictly `[propext, Classical.choice, Quot.sound]`):

1. **Part I — Route A Wave 20 (`5 / 5`, `WAVE20_PILLAR4_Z2_VORTEX_PRESSURE_AND_TOMBOULIS_AUDIT.md`):**
   - `routeA_w20_t_hooft_twist_tanh_duality_and_el_gap_bound` (`A20-1`, Thm 20A-1)
   - `routeA_w20_su2_twisteater_zero_barrier_path` (`A20-2`, Thm 20A-3)
   - `routeA_w20_tv_dobrushin_cosh_tanh_sq` (`A20-3`, Thm 20B-1)
   - `routeA_w20_u1_r4_heat_kernel_strict_contraction` (`A20-4`, Thm 20C-1)
   - `routeA_w20_tomboulis_sign_flip_from_twist_comparison` (`A20-5`, Thm 20C-2)
2. **Part II — Route D Wave 20 (`4 / 4`, `WAVE20_SELF_CONTAINED_UV_FLOW_AND_MASK_REENTRY.md`):**
   - `routeD_w20_faddeev_popov_logdet_identity` (`D20-1`, Thm W20-1A Eq. 1.1)
   - `routeD_w20_longitudinal_ghost_intertwining` (`D20-2`, Thm W20-1A Eq. 1.2)
   - `routeD_w20_rank_k_gaussian_lem_det_bound` (`D20-3`, Thm W20-2D Eq. 2.4)
   - `routeD_w20_bspline_uv_tail_and_masked_threshold` (`D20-4`, Thm W20-1B & W20-2D)
3. **Part III — Route D Wave 21 (`4 / 4`, `WAVE21_PILLAR4_COVARIANT_UV_DIAGNOSIS_AND_CROSSOVER_FLOOR.md` + `Patch D21-1`):**
   - `routeD_w21_adjoint_tadpole_xi_cancellation` (`D21-1`, Obs W21-1 with exact 3D-in-4D `Patch D21-1`!)
   - `routeD_w21_cell_masked_rg_structural_floor` (`D21-2`, Thm W21-2A)
   - `routeD_w21_soft_pin_score_hessian_variance` (`D21-3`, Thm W21-2B Eq. 2.2)
   - `routeD_w21_gaussian_4ring_high_kappa_pinch` (`D21-4`, Thm W21-2B Block 3B)
-/

namespace SwarmWave20_A20_D20_D21

open scoped BigOperators

/-! ### Part I: Route A Wave 20 (`5 / 5`) -/

/-- **Theorem A20-1 (`routeA_w20_t_hooft_twist_tanh_duality_and_el_gap_bound`, Thm 20A-1).**
1. Exact 't Hooft duality: for `Z_even > Z_odd > 0`, `Z₊ = Z_even + Z_odd`, `Z₋ = Z_even - Z_odd`,
   and `ΔF = -log(Z₋ / Z₊)`, we have `tanh(ΔF / 2) = Z_odd / Z_even`;
2. Exact finite-`T` electric-flux gap bound: if `z_T ≥ 1`, `0 < z_2T ≤ z_T`, `P_even = z_2T / z_T²`,
   and `q_el ^ T ≤ (Z_odd / Z_even) * z_T`, then `q_el ^ T ≤ tanh(ΔF / 2) / P_even`;
3. Exact 63-twist degeneracy lock: if `Z_0 > 0`, `ε ≥ 0`, and `((1 + 7 e^{-ε}) / 8) Z_0 ≤ Z_elec0 ≤ Z_0`,
   then `(Z_0 - Z_elec0) / Z_elec0 ≤ 7 (1 - e^{-ε}) / (1 + 7 e^{-ε})`. -/
theorem routeA_w20_t_hooft_twist_tanh_duality_and_el_gap_bound
    (Z_even Z_odd z_T z_2T q_el Z_0 Z_elec0 ε : ℝ) (T : ℕ)
    (hZ_odd : 0 < Z_odd) (hZ_ord : Z_odd < Z_even)
    (hzT : 1 ≤ z_T) (hz2T_pos : 0 < z_2T) (hz_dec : z_2T ≤ z_T)
    (hq : q_el ^ T ≤ (Z_odd / Z_even) * z_T)
    (_hZ0 : 0 < Z_0)
    (hZel_lo : ((1 + 7 * Real.exp (-ε)) / 8) * Z_0 ≤ Z_elec0) :
    let Z_plus : ℝ := Z_even + Z_odd
    let Z_minus : ℝ := Z_even - Z_odd
    let ΔF : ℝ := -Real.log (Z_minus / Z_plus)
    let P_even : ℝ := z_2T / z_T ^ 2
    Real.tanh (ΔF / 2) = Z_odd / Z_even ∧
    q_el ^ T ≤ Real.tanh (ΔF / 2) / P_even ∧
    (Z_0 - Z_elec0) / Z_elec0 ≤ 7 * (1 - Real.exp (-ε)) / (1 + 7 * Real.exp (-ε)) := by
  intro Z_plus Z_minus ΔF P_even
  have hZp : 0 < Z_plus := by simp only [Z_plus]; linarith
  have hZm : 0 < Z_minus := by simp only [Z_minus]; linarith
  have hZe : 0 < Z_even := by linarith
  have hrat : 0 < Z_minus / Z_plus := div_pos hZm hZp
  have hrat_inv : 0 < Z_plus / Z_minus := div_pos hZp hZm
  -- Part 1: tanh(ΔF / 2) = Z_odd / Z_even
  have htanh : Real.tanh (ΔF / 2) = Z_odd / Z_even := by
    have hΔF : ΔF = Real.log (Z_plus / Z_minus) := by
      simp only [ΔF]
      rw [← Real.log_inv, inv_div]
    have hexp_pos : Real.exp (ΔF / 2) = Real.sqrt (Z_plus / Z_minus) := by
      rw [hΔF, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hrat_inv]
      congr 1; ring
    have hexp_neg : Real.exp (-(ΔF / 2)) = (Real.sqrt (Z_plus / Z_minus))⁻¹ := by
      rw [Real.exp_neg, hexp_pos]
    set s := Real.sqrt (Z_plus / Z_minus) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrat_inv
    have hs_sq : s ^ 2 = Z_plus / Z_minus := Real.sq_sqrt (le_of_lt hrat_inv)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp_pos, hexp_neg]
    have h1 : (s - s⁻¹) / 2 / ((s + s⁻¹) / 2) = (s ^ 2 - 1) / (s ^ 2 + 1) := by
      have hs0 : s ≠ 0 := ne_of_gt hs_pos
      have hs2p : s ^ 2 + 1 ≠ 0 := by positivity
      have hss : s + s⁻¹ ≠ 0 := by positivity
      field_simp [hs0, hs2p, hss]
    rw [h1, hs_sq]
    have hZpm : Z_plus / Z_minus + 1 ≠ 0 := by positivity
    have hZm0 : Z_minus ≠ 0 := ne_of_gt hZm
    have hZe0 : Z_even ≠ 0 := ne_of_gt hZe
    field_simp [hZm0, hZe0, hZpm]
    simp only [Z_plus, Z_minus]
    ring
  -- Part 2: finite-T electric-flux bound
  have hP_pos : 0 < P_even := by
    simp only [P_even]
    have : 0 < z_T := by linarith
    positivity
  have hinvP : z_T ≤ 1 / P_even := by
    simp only [P_even]
    have hzT_pos : 0 < z_T := by linarith
    rw [one_div_div, le_div_iff₀ hz2T_pos]
    nlinarith
  have hq_bd : q_el ^ T ≤ Real.tanh (ΔF / 2) / P_even := by
    rw [htanh]
    have hr_nn : 0 ≤ Z_odd / Z_even := by positivity
    calc q_el ^ T
        ≤ (Z_odd / Z_even) * z_T := hq
      _ ≤ (Z_odd / Z_even) * (1 / P_even) := mul_le_mul_of_nonneg_left hinvP hr_nn
      _ = (Z_odd / Z_even) / P_even := by ring
  -- Part 3: 63-twist lock
  have h17e : 0 < 1 + 7 * Real.exp (-ε) := by positivity
  have hZel_pos : 0 < Z_elec0 := by
    have h0 : 0 < ((1 + 7 * Real.exp (-ε)) / 8) * Z_0 := by positivity
    linarith
  have hlock : (Z_0 - Z_elec0) / Z_elec0 ≤ 7 * (1 - Real.exp (-ε)) / (1 + 7 * Real.exp (-ε)) := by
    rw [div_le_div_iff₀ hZel_pos h17e]
    nlinarith
  exact ⟨htanh, hq_bd, hlock⟩

/-- Quaternion multiplication on `ℝ⁴` (used for `A20-2` exact `SU(2)` twist-eater path). -/
private def qmul (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

private def qconj (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

/-- **Theorem A20-2 (`routeA_w20_su2_twisteater_zero_barrier_path`, Thm 20A-3).**
Along the explicit continuous `SU(2)` path `U₀(a) = cos a · I + i sin a · σ₁`,
`U₁(a) = cos a · I + i sin a · σ₂` (`a = π t / 2 ∈ [0, π/2]`):
1. Exact commutator trace `(1/2) Re Tr([U₀(a), U₁(a)]) = 1 - 2 sin⁴ a`;
2. Exact twisted plaquette cost `1 + (1/2) Re Tr([U₀(a), U₁(a)]) = 2 (1 - sin⁴ a)`;
3. Strictly barrier-free monotone descent from `2` (at `a = 0`) to `0` (at `a = π/2`). -/
theorem routeA_w20_su2_twisteater_zero_barrier_path (a a₁ a₂ : ℝ)
    (ha₁ : 0 ≤ a₁) (hle : a₁ ≤ a₂) (ha₂ : a₂ ≤ Real.pi / 2) :
    let U0 : ℝ × ℝ × ℝ × ℝ := (Real.cos a, Real.sin a, 0, 0)
    let U1 : ℝ × ℝ × ℝ × ℝ := (Real.cos a, 0, Real.sin a, 0)
    let comm := qmul (qmul (qmul U0 U1) (qconj U0)) (qconj U1)
    comm.1 = 1 - 2 * (Real.sin a) ^ 4 ∧
    1 + comm.1 = 2 * (1 - (Real.sin a) ^ 4) ∧
    2 * (1 - (Real.sin a₂) ^ 4) ≤ 2 * (1 - (Real.sin a₁) ^ 4) ∧
    2 * (1 - (Real.sin 0) ^ 4) = 2 ∧
    2 * (1 - (Real.sin (Real.pi / 2)) ^ 4) = 0 := by
  intro U0 U1 comm
  have hcomm : comm.1 = 1 - 2 * (Real.sin a) ^ 4 := by
    simp only [comm, U0, U1, qmul, qconj]
    have hsc := Real.sin_sq_add_cos_sq a
    linear_combination (Real.sin a ^ 2 + Real.cos a ^ 2 + 1) * hsc
  have hcost : 1 + comm.1 = 2 * (1 - (Real.sin a) ^ 4) := by linarith
  have hsin1_nn : 0 ≤ Real.sin a₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha₁ (by linarith [Real.pi_pos])
  have hsin_le : Real.sin a₁ ≤ Real.sin a₂ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ha₂ hle
  have hpow4 : (Real.sin a₁) ^ 4 ≤ (Real.sin a₂) ^ 4 :=
    pow_le_pow_left₀ hsin1_nn hsin_le 4
  have hdesc : 2 * (1 - (Real.sin a₂) ^ 4) ≤ 2 * (1 - (Real.sin a₁) ^ 4) := by linarith
  refine ⟨hcomm, hcost, hdesc, ?_, ?_⟩
  · simp [Real.sin_zero]
  · simp [Real.sin_pi_div_two]

/-- **Theorem A20-3 (`routeA_w20_tv_dobrushin_cosh_tanh_sq`, Thm 20B-1 TV Core).**
1. Exact two-state TV Dobrushin supremum: for all `M ≥ 1` and `p ∈ [0, 1]`,
   `p(1 - p)(M - M⁻¹) / (p M + (1 - p) M⁻¹) ≤ (M - 1) / (M + 1)` (with SOS gap `(p(M+1) - 1)²`);
2. Exact hyperbolic identity: `(cosh b - 1) / (cosh b + 1) = tanh(b / 2)²` for all `b ∈ ℝ`. -/
theorem routeA_w20_tv_dobrushin_cosh_tanh_sq (M p b : ℝ)
    (hM : 1 ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (1 - p) * (M - M⁻¹) / (p * M + (1 - p) * M⁻¹) ≤ (M - 1) / (M + 1) ∧
    (Real.cosh b - 1) / (Real.cosh b + 1) = (Real.tanh (b / 2)) ^ 2 := by
  have hM_pos : 0 < M := by linarith
  have hM0 : M ≠ 0 := ne_of_gt hM_pos
  have hMp1 : 0 < M + 1 := by linarith
  have hden : 0 < p * M + (1 - p) * M⁻¹ := by
    have hMinv : 0 < M⁻¹ := inv_pos.mpr hM_pos
    have h1 : 0 ≤ p * M := mul_nonneg hp0 (le_of_lt hM_pos)
    have h2 : 0 ≤ (1 - p) * M⁻¹ := mul_nonneg (by linarith) (le_of_lt hMinv)
    by_cases hpz : p = 0
    · rw [hpz]; nlinarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      nlinarith
  have htv : p * (1 - p) * (M - M⁻¹) / (p * M + (1 - p) * M⁻¹) ≤ (M - 1) / (M + 1) := by
    rw [div_le_div_iff₀ hden hMp1]
    have hgap :
        (M - 1) * (p * M + (1 - p) * M⁻¹) - p * (1 - p) * (M - M⁻¹) * (M + 1) =
        ((M - 1) / M) * (p * (M + 1) - 1) ^ 2 := by
      field_simp [hM0]
      ring
    have hnn : 0 ≤ ((M - 1) / M) * (p * (M + 1) - 1) ^ 2 := by
      have hM1 : 0 ≤ M - 1 := by linarith
      positivity
    linarith
  have hcosh : (Real.cosh b - 1) / (Real.cosh b + 1) = (Real.tanh (b / 2)) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
    set e := Real.exp (b / 2) with he_def
    have he_pos : 0 < e := Real.exp_pos (b / 2)
    have he0 : e ≠ 0 := ne_of_gt he_pos
    have heb : Real.exp b = e ^ 2 := by
      rw [he_def, sq, ← Real.exp_add]; congr 1; ring
    have henb : Real.exp (-b) = (e ^ 2)⁻¹ := by
      rw [Real.exp_neg, heb]
    have henh : Real.exp (-(b / 2)) = e⁻¹ := Real.exp_neg (b / 2)
    rw [heb, henb, henh]
    have h1 : (e ^ 2 + (e ^ 2)⁻¹) / 2 + 1 ≠ 0 := by positivity
    have h2 : (e + e⁻¹) / 2 ≠ 0 := by positivity
    field_simp [he0, h1, h2]
    ring
  exact ⟨htv, hcosh⟩

/-- **Theorem A20-4 (`routeA_w20_u1_r4_heat_kernel_strict_contraction`, Thm 20C-1 Core).**
For any finite collection of strictly positive weights `w i > 0` and cosines `|c i| ≤ 1` with at
least one wrap-around instanton index `i₀` where `c i₀ = 0`, we have the strict inequality
`|∑ w i * c i| < ∑ w i`, hence `((∑ w i * c i) / (∑ w i)) ^ 4 < 1`. -/
theorem routeA_w20_u1_r4_heat_kernel_strict_contraction
    {n : ℕ} (w c : Fin n → ℝ) (i₀ : Fin n)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, |c i| ≤ 1) (hc0 : c i₀ = 0) :
    |∑ i, w i * c i| < ∑ i, w i ∧
    ((∑ i, w i * c i) / (∑ i, w i)) ^ 4 < 1 := by
  have hsum_pos : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => hw i) ⟨i₀, Finset.mem_univ i₀⟩
  have hle_each : ∀ i : Fin n, |w i * c i| ≤ w i := by
    intro i
    rw [abs_mul, abs_of_pos (hw i)]
    calc w i * |c i| ≤ w i * 1 := mul_le_mul_of_nonneg_left (hc i) (le_of_lt (hw i))
      _ = w i := mul_one _
  have hlt_i0 : |w i₀ * c i₀| < w i₀ := by
    rw [hc0, mul_zero, abs_zero]
    exact hw i₀
  have hstrict : |∑ i, w i * c i| < ∑ i, w i := by
    calc |∑ i, w i * c i|
        ≤ ∑ i, |w i * c i| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ i, w i := Finset.sum_lt_sum (fun i _ => hle_each i) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
  have hratio_abs : |(∑ i, w i * c i) / (∑ i, w i)| < 1 := by
    rw [abs_div, abs_of_pos hsum_pos, div_lt_one hsum_pos]
    exact hstrict
  have hpow4 : ((∑ i, w i * c i) / (∑ i, w i)) ^ 4 < 1 := by
    set r := (∑ i, w i * c i) / (∑ i, w i)
    have hr1 : |r| ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ hratio_abs (abs_nonneg r) (by norm_num)
    have hsq : |r| ^ 4 = r ^ 4 := by
      have : |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    linarith
  exact ⟨hstrict, hpow4⟩

/-- **Theorem A20-5 (`routeA_w20_tomboulis_sign_flip_from_twist_comparison`, Thm 20C-2 Core).**
For strictly increasing positive partition functions `Z₊, Z₋ : ℝ → ℝ` with bulk-matching
exponents `Z₊ α₊ = Z₊_fine` and `Z₋ α₋ = Z₋_fine`, setting `ΔF_fine = -log(Z₋_fine / Z₊_fine)`
and `ΔF_coarse α = -log(Z₋ α / Z₊ α)`:
1. `α₋ ≥ α₊ ↔ ΔF_fine ≤ ΔF_coarse α₊`;
2. `ΔF_coarse α₊ < ΔF_fine → α₋ < α₊` strictly (exact sign-flip refutation criterion!). -/
theorem routeA_w20_tomboulis_sign_flip_from_twist_comparison
    (Zp Zm : ℝ → ℝ) (Zp_f Zm_f αp αm : ℝ)
    (hZm_mono : StrictMono Zm)
    (hZp_pos : ∀ α, 0 < Zp α) (hZm_pos : ∀ α, 0 < Zm α)
    (_hZpf_pos : 0 < Zp_f) (_hZmf_pos : 0 < Zm_f)
    (hmatch_p : Zp αp = Zp_f) (hmatch_m : Zm αm = Zm_f) :
    let ΔF_fine : ℝ := -Real.log (Zm_f / Zp_f)
    let ΔF_coarse : ℝ → ℝ := fun α => -Real.log (Zm α / Zp α)
    (αp ≤ αm ↔ ΔF_fine ≤ ΔF_coarse αp) ∧
    (ΔF_coarse αp < ΔF_fine → αm < αp) := by
  intro ΔF_fine ΔF_coarse
  have hiff : αp ≤ αm ↔ ΔF_fine ≤ ΔF_coarse αp := by
    simp only [ΔF_fine, ΔF_coarse]
    rw [← hmatch_p, ← hmatch_m, neg_le_neg_iff]
    rw [Real.log_le_log_iff (div_pos (hZm_pos αp) (hZp_pos αp)) (div_pos (hZm_pos αm) (hZp_pos αp))]
    rw [div_le_div_iff_of_pos_right (hZp_pos αp)]
    exact hZm_mono.le_iff_le.symm
  refine ⟨hiff, ?_⟩
  intro hlt
  by_contra hnot
  push_neg at hnot
  have := hiff.mp hnot
  linarith

/-! ### Part II: Route D Wave 20 (`4 / 4`) -/

/-- **Theorem D20-1 (`routeD_w20_faddeev_popov_logdet_identity`, Thm W20-1A Eq. 1.1).**
For positive determinants `d_ker, d_gh > 0` with `d_aug = d_gh * d_ker` and `d_free = d_ker / d_gh`,
`(1/2) log d_free = (1/2) log d_aug - log d_gh`. -/
theorem routeD_w20_faddeev_popov_logdet_identity
    (d_ker d_gh : ℝ) (hker : 0 < d_ker) (hgh : 0 < d_gh) :
    let d_aug : ℝ := d_gh * d_ker
    let d_free : ℝ := d_ker / d_gh
    (1 / 2 : ℝ) * Real.log d_free = (1 / 2 : ℝ) * Real.log d_aug - Real.log d_gh := by
  intro d_aug d_free
  simp only [d_aug, d_free]
  rw [Real.log_div (ne_of_gt hker) (ne_of_gt hgh), Real.log_mul (ne_of_gt hgh) (ne_of_gt hker)]
  ring

/-- **Theorem D20-2 (`routeD_w20_longitudinal_ghost_intertwining`, Thm W20-1A Eq. 1.2).**
Exact noncommutative matrix intertwining for on-shell gauge-fixing operators:
if `Q * D = 0`, `Ainv * (Q + D * Dt + μ • 1) = 1`, and `(Dt * D + μ • 1) * Ginv = 1`, then
1. `(Q + D * Dt + μ • 1) * D = D * (Dt * D + μ • 1)`;
2. `Ainv * D = D * Ginv`. -/
theorem routeD_w20_longitudinal_ghost_intertwining
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Q Ainv : Matrix m m ℝ) (D : Matrix m n ℝ) (Dt : Matrix n m ℝ) (Ginv : Matrix n n ℝ)
    (μ : ℝ)
    (hQD : Q * D = 0)
    (hAinv : Ainv * (Q + D * Dt + μ • (1 : Matrix m m ℝ)) = 1)
    (hGinv : (Dt * D + μ • (1 : Matrix n n ℝ)) * Ginv = 1) :
    (Q + D * Dt + μ • (1 : Matrix m m ℝ)) * D = D * (Dt * D + μ • (1 : Matrix n n ℝ)) ∧
    Ainv * D = D * Ginv := by
  have hinter :
      (Q + D * Dt + μ • (1 : Matrix m m ℝ)) * D = D * (Dt * D + μ • (1 : Matrix n n ℝ)) := by
    rw [Matrix.add_mul, Matrix.add_mul, hQD, zero_add, Matrix.mul_assoc,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨hinter, ?_⟩
  calc Ainv * D
      = Ainv * (D * (1 : Matrix n n ℝ)) := by rw [Matrix.mul_one]
    _ = Ainv * (D * ((Dt * D + μ • (1 : Matrix n n ℝ)) * Ginv)) := by rw [hGinv]
    _ = Ainv * ((D * (Dt * D + μ • (1 : Matrix n n ℝ))) * Ginv) := by rw [Matrix.mul_assoc]
    _ = Ainv * (((Q + D * Dt + μ • (1 : Matrix m m ℝ)) * D) * Ginv) := by rw [← hinter]
    _ = (Ainv * (Q + D * Dt + μ • (1 : Matrix m m ℝ))) * (D * Ginv) := by
        simp only [Matrix.mul_assoc]
    _ = (1 : Matrix m m ℝ) * (D * Ginv) := by rw [hAinv]
    _ = D * Ginv := Matrix.one_mul _

/-- **Theorem D20-3 (`routeD_w20_rank_k_gaussian_lem_det_bound`, Thm W20-2D Eq. 2.4).**
For `0 < η < 1` and `k` eigenvalues `lam i ∈ [0, 1]`:
`∏ i : Fin k, (1 - (1 - η) * lam i) ^ (-1/2) ≤ η ^ (-k/2)`. -/
theorem routeD_w20_rank_k_gaussian_lem_det_bound
    {k : ℕ} (η : ℝ) (lam : Fin k → ℝ)
    (hη0 : 0 < η) (_hη1 : η < 1)
    (_hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1) :
    (∀ i, 0 < 1 - (1 - η) * lam i) ∧
    ∏ i : Fin k, (1 - (1 - η) * lam i) ^ (-(1 / 2 : ℝ)) ≤ η ^ (-(k : ℝ) / 2) := by
  have hge : ∀ i : Fin k, η ≤ 1 - (1 - η) * lam i := by
    intro i
    have h1m : 0 ≤ 1 - η := by linarith
    have : (1 - η) * lam i ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left (hlam1 i) h1m
    linarith
  have hpos : ∀ i : Fin k, 0 < 1 - (1 - η) * lam i := fun i => lt_of_lt_of_le hη0 (hge i)
  refine ⟨hpos, ?_⟩
  have hterm : ∀ i : Fin k, (1 - (1 - η) * lam i) ^ (-(1 / 2 : ℝ)) ≤ η ^ (-(1 / 2 : ℝ)) := by
    intro i
    exact Real.rpow_le_rpow_of_nonpos hη0 (hge i) (by norm_num)
  have hprod :
      ∏ i : Fin k, (1 - (1 - η) * lam i) ^ (-(1 / 2 : ℝ)) ≤
      ∏ _i : Fin k, η ^ (-(1 / 2 : ℝ)) :=
    Finset.prod_le_prod (fun i _ => le_of_lt (Real.rpow_pos_of_pos (hpos i) _))
      (fun i _ => hterm i)
  have hrhs : (∏ _i : Fin k, η ^ (-(1 / 2 : ℝ))) = η ^ (-(k : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hη0)]
    congr 1; ring
  rw [hrhs] at hprod
  exact hprod

/-- **Theorem D20-4 (`routeD_w20_bspline_uv_tail_and_masked_threshold`, Thm W20-1B & W20-2D).**
1. Exact 4D B-spline Parseval UV-tail constant: `2 * (4π/3)³ * (2/5) = 256 π³ / 135`;
2. Exact upper envelope for all `R ≥ 5`: `(256 π³ / (135 R⁵)) * (1 + 5 sin R / R) ≤ 512 π³ / (135 R⁵)`;
3. Exact fixed-`δ₀ = 1/20` masked threshold: `60 / ((1/2) * (1/20)²) = 48000`. -/
theorem routeD_w20_bspline_uv_tail_and_masked_threshold (R : ℝ) (hR : 5 ≤ R) :
    2 * (4 * Real.pi / 3) ^ 3 * (2 / 5 : ℝ) = 256 * Real.pi ^ 3 / 135 ∧
    (256 * Real.pi ^ 3 / (135 * R ^ 5)) * (1 + 5 * Real.sin R / R) ≤
      512 * Real.pi ^ 3 / (135 * R ^ 5) ∧
    (60 : ℝ) / ((1 / 2 : ℝ) * (1 / 20 : ℝ) ^ 2) = 48000 := by
  refine ⟨by ring, ?_, by norm_num⟩
  have hR_pos : 0 < R := by linarith
  have hpi_nn : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hpre_nn : 0 ≤ 256 * Real.pi ^ 3 / (135 * R ^ 5) := by positivity
  have hsin_le1 : Real.sin R ≤ 1 := Real.sin_le_one R
  have h5sin : 5 * Real.sin R / R ≤ 1 := by
    rw [div_le_one hR_pos]
    linarith
  calc (256 * Real.pi ^ 3 / (135 * R ^ 5)) * (1 + 5 * Real.sin R / R)
      ≤ (256 * Real.pi ^ 3 / (135 * R ^ 5)) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hpre_nn
    _ = 512 * Real.pi ^ 3 / (135 * R ^ 5) := by ring

/-! ### Part III: Route D Wave 21 (`4 / 4`, with mandatory `Patch D21-1`) -/

/-- **Theorem D21-1 (`routeD_w21_adjoint_tadpole_xi_cancellation`, Obs W21-1 + `Patch D21-1`).**
Exact gauge-parameter `ξ`-cancellation in the 1-loop 4D lattice adjoint-scalar self-energy
`δm²_adj` for `g² = 4 / b`:
1. 4D bulk: `2(3 + ξ) g² G - 2 ξ g² G = 6 g² G = 24 G / b`;
2. 3D equal-time slice inside 4D `SU(2)` (exact `Patch D21-1` intermediate split using
   `∫ S₃ / S₄² = (3/4) G_4D(0)`):
   `2(9/4 + (3/4) ξ) g² G - 2(1/4 + (3/4) ξ) g² G = 4 g² G = 16 G / b`. -/
theorem routeD_w21_adjoint_tadpole_xi_cancellation
    (ξ g G b : ℝ) (hb : b ≠ 0) (hg : g ^ 2 = 4 / b) :
    2 * (3 + ξ) * g ^ 2 * G - 2 * ξ * g ^ 2 * G = 6 * g ^ 2 * G ∧
    6 * g ^ 2 * G = 24 * G / b ∧
    2 * (9 / 4 + 3 / 4 * ξ) * g ^ 2 * G - 2 * (1 / 4 + 3 / 4 * ξ) * g ^ 2 * G = 4 * g ^ 2 * G ∧
    4 * g ^ 2 * G = 16 * G / b := by
  refine ⟨by ring, ?_, by ring, ?_⟩
  · rw [hg]; field_simp [hb]; ring
  · rw [hg]; field_simp [hb]; ring

/-- **Theorem D21-2 (`routeD_w21_cell_masked_rg_structural_floor`, Thm W21-2A Block 2A).**
For any curvature ceiling `δ₀ ∈ (0, π/4]`, minimal `2⁴`-cell entropy `C_cell ≥ 56`, and
action fraction `κ ∈ (0, 1/2]`:
`181 < 112 / (π / 4)² ≤ C_cell / (κ * δ₀²)`. -/
theorem routeD_w21_cell_masked_rg_structural_floor
    (δ₀ C_cell κ : ℝ)
    (hδ0 : 0 < δ₀) (hδ_le : δ₀ ≤ Real.pi / 4)
    (hC : 56 ≤ C_cell) (hκ0 : 0 < κ) (hκ_le : κ ≤ 1 / 2) :
    181 < 112 / (Real.pi / 4) ^ 2 ∧
    112 / (Real.pi / 4) ^ 2 ≤ C_cell / (κ * δ₀ ^ 2) ∧
    181 < C_cell / (κ * δ₀ ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi4_pos : 0 < Real.pi / 4 := by linarith
  have h181 : 181 < 112 / (Real.pi / 4) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : (Real.pi / 4) ^ 2 < (3.1416 / 4) ^ 2 := by nlinarith
    nlinarith
  have hmono : 112 / (Real.pi / 4) ^ 2 ≤ C_cell / (κ * δ₀ ^ 2) := by
    have hden_pos : 0 < κ * δ₀ ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hδ2 : δ₀ ^ 2 ≤ (Real.pi / 4) ^ 2 := by nlinarith
    have hκδ2 : κ * δ₀ ^ 2 ≤ (1 / 2 : ℝ) * (Real.pi / 4) ^ 2 :=
      mul_le_mul hκ_le hδ2 (by positivity) (by norm_num)
    have h112 : 112 * (κ * δ₀ ^ 2) ≤ 56 * (Real.pi / 4) ^ 2 := by linarith
    have h56 : 56 * (Real.pi / 4) ^ 2 ≤ C_cell * (Real.pi / 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    linarith
  exact ⟨h181, hmono, lt_of_lt_of_le h181 hmono⟩

/-- **Theorem D21-3 (`routeD_w21_soft_pin_score_hessian_variance`, Thm W21-2B Eq. 2.2).**
Exact `HasDerivAt` proof of the non-perturbative soft-pin score-Hessian covariance identity:
for finite positive Boltzmann weights `w i > 0`, observables `Be, Bf : Fin n → ℝ`, and `κ ∈ ℝ`,
setting `Z(ve, vf) = ∑ i, w i * exp(κ (ve * Be i + vf * Bf i))` and `F(ve, vf) = log Z(ve, vf)`:
1. `∂_{ve} F(0, vf) = κ * (∑ i, w i * exp(κ vf Bf i) * Be i) / Z(0, vf)`;
2. Differentiating `vf ↦ ∂_{ve} F(0, vf)` at `vf = 0` yields the exact covariance
   `κ² * (E_w[Be * Bf] - E_w[Be] * E_w[Bf])`! -/
theorem routeD_w21_soft_pin_score_hessian_variance
    {n : ℕ} (w Be Bf : Fin n → ℝ) (κ : ℝ)
    (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    let Z : ℝ → ℝ → ℝ := fun ve vf => ∑ i, w i * Real.exp (κ * (ve * Be i + vf * Bf i))
    let F : ℝ → ℝ → ℝ := fun ve vf => Real.log (Z ve vf)
    let g1 : ℝ → ℝ := fun vf =>
      κ * (∑ i, w i * Real.exp (κ * vf * Bf i) * Be i) / Z 0 vf
    let Z0 : ℝ := ∑ i, w i
    (∀ vf, HasDerivAt (fun ve => F ve vf) (g1 vf) 0) ∧
    HasDerivAt g1
      (κ ^ 2 * ((∑ i, w i * (Be i * Bf i)) / Z0 -
                ((∑ i, w i * Be i) / Z0) * ((∑ i, w i * Bf i) / Z0))) 0 := by
  intro Z F g1 Z0
  have i0 : Fin n := ⟨0, hn⟩
  have hZ_pos : ∀ ve vf, 0 < Z ve vf := fun ve vf =>
    Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) ⟨i0, Finset.mem_univ i0⟩
  have hZ0_pos : 0 < Z0 :=
    Finset.sum_pos (fun i _ => hw i) ⟨i0, Finset.mem_univ i0⟩
  have hZ0_eq : Z 0 0 = Z0 := by
    simp only [Z, Z0, zero_mul, zero_add, mul_zero, Real.exp_zero, mul_one]
  -- Part 1: exact HasDerivAt of ve ↦ F ve vf at ve = 0
  have hpart1 : ∀ vf, HasDerivAt (fun ve => F ve vf) (g1 vf) 0 := by
    intro vf
    have hZ_deriv :
        HasDerivAt (fun ve => Z ve vf)
          (∑ i, w i * (Real.exp (κ * (0 * Be i + vf * Bf i)) * (κ * Be i))) 0 := by
      simpa only [Z] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
          have hlin : HasDerivAt (fun ve : ℝ => κ * (ve * Be i + vf * Bf i)) (κ * Be i) 0 := by
            have h1 : HasDerivAt (fun ve : ℝ => ve * Be i) (1 * Be i) 0 :=
              (hasDerivAt_id 0).mul_const (Be i)
            have h2 := h1.add_const (vf * Bf i)
            simpa only [one_mul] using h2.const_mul κ
          exact (hlin.exp).const_mul (w i))
    have hlog := hZ_deriv.log (ne_of_gt (hZ_pos 0 vf))
    convert hlog using 1
    simp only [g1]
    have hnum :
        ∑ i, w i * (Real.exp (κ * (0 * Be i + vf * Bf i)) * (κ * Be i)) =
        κ * ∑ i, w i * Real.exp (κ * vf * Bf i) * Be i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have harg : κ * (0 * Be i + vf * Bf i) = κ * vf * Bf i := by ring
      rw [harg]; ring
    rw [hnum]
  -- Part 2: exact HasDerivAt of vf ↦ g1 vf at vf = 0
  have hN_deriv :
      HasDerivAt (fun vf => κ * ∑ i, w i * Real.exp (κ * vf * Bf i) * Be i)
        (κ * ∑ i, w i * (Real.exp (κ * 0 * Bf i) * (κ * Bf i)) * Be i) 0 := by
    have hsum :
        HasDerivAt (fun vf => ∑ i, w i * Real.exp (κ * vf * Bf i) * Be i)
          (∑ i, w i * (Real.exp (κ * 0 * Bf i) * (κ * Bf i)) * Be i) 0 := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
        have hlin : HasDerivAt (fun vf : ℝ => κ * vf * Bf i) (κ * Bf i) 0 := by
          have h1 : HasDerivAt (fun vf : ℝ => κ * vf) (κ * 1) 0 :=
            (hasDerivAt_id 0).const_mul κ
          simpa only [mul_one] using h1.mul_const (Bf i)
        exact ((hlin.exp).const_mul (w i)).mul_const (Be i)
    exact hsum.const_mul κ
  have hD_deriv :
      HasDerivAt (fun vf => Z 0 vf)
        (∑ i, w i * (Real.exp (κ * (0 * Be i + 0 * Bf i)) * (κ * Bf i))) 0 := by
    simpa only [Z] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
        have hlin : HasDerivAt (fun vf : ℝ => κ * (0 * Be i + vf * Bf i)) (κ * Bf i) 0 := by
          have h1 : HasDerivAt (fun vf : ℝ => vf * Bf i) (1 * Bf i) 0 :=
            (hasDerivAt_id 0).mul_const (Bf i)
          have h2 := h1.const_add (0 * Be i)
          simpa only [one_mul] using h2.const_mul κ
        exact (hlin.exp).const_mul (w i))
  have hquot := hN_deriv.div hD_deriv (ne_of_gt (hZ_pos 0 0))
  refine ⟨hpart1, ?_⟩
  convert hquot using 1
  rw [hZ0_eq]
  have hN0 :
      (κ * ∑ i, w i * Real.exp (κ * 0 * Bf i) * Be i) = κ * ∑ i, w i * Be i := by
    congr 1; refine Finset.sum_congr rfl (fun i _ => by simp)
  have hN'0 :
      (κ * ∑ i, w i * (Real.exp (κ * 0 * Bf i) * (κ * Bf i)) * Be i) =
      κ ^ 2 * ∑ i, w i * (Be i * Bf i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
    ring
  have hD'0 :
      (∑ i, w i * (Real.exp (κ * (0 * Be i + 0 * Bf i)) * (κ * Bf i))) =
      κ * ∑ i, w i * Bf i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [zero_mul, add_zero, mul_zero, Real.exp_zero, one_mul]
    ring
  rw [hN0, hN'0, hD'0]
  have hZ0ne : Z0 ≠ 0 := ne_of_gt hZ0_pos
  field_simp [hZ0ne]

/-- **Theorem D21-4 (`routeD_w21_gaussian_4ring_high_kappa_pinch`, Thm W21-2B Block 3B).**
Exact `4 × 4` Gaussian 4-ring soft-pin pinch for `H_cond(κ) = b₀ Q + κ Pᵀ P`
(`Q` = 4-ring Laplacian, `P = (1/2)[[1,1,0,0],[0,0,1,1]]`, `b₀ > 0, κ > 0`):
1. Exact Rayleigh quotient on the unit constant vector `e₊ = (1/2,1/2,1/2,1/2)`:
   `H_cond(κ) e₊ = (κ/2) e₊` (so `λ_min(H_cond(κ)) ≤ κ/2 → 0` as `κ → 0⁺`!);
2. Exact inverse solve `H_cond(κ) x = v₁` (`v₁ = (0,0,1/2,1/2) = Pᵀ e₁`) giving exact closed-form
   off-diagonal coarse score Hessian `-κ² ⟨v₀, H_cond(κ)⁻¹ v₁⟩ = -2 b₀ κ / (4 b₀ + κ)`;
3. Exact high-`κ` limit: `lim_{κ → ∞} (-2 b₀ κ / (4 b₀ + κ)) = -2 b₀` (`κ` cancels identically!). -/
theorem routeD_w21_gaussian_4ring_high_kappa_pinch (b₀ : ℝ) (hb₀ : 0 < b₀) :
    let Q : Matrix (Fin 4) (Fin 4) ℝ :=
      !![2, -1, 0, -1; -1, 2, -1, 0; 0, -1, 2, -1; -1, 0, -1, 2]
    let PtP : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1/4, 1/4, 0, 0; 1/4, 1/4, 0, 0; 0, 0, 1/4, 1/4; 0, 0, 1/4, 1/4]
    let H : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun κ => b₀ • Q + κ • PtP
    let e_plus : Fin 4 → ℝ := fun _ => 1 / 2
    let v0 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    let v1 : Fin 4 → ℝ := ![0, 0, 1 / 2, 1 / 2]
    let xsol : ℝ → Fin 4 → ℝ := fun κ =>
      ![1 / (2 * κ) - 1 / (2 * (4 * b₀ + κ)),
        1 / (2 * κ) - 1 / (2 * (4 * b₀ + κ)),
        1 / (2 * κ) + 1 / (2 * (4 * b₀ + κ)),
        1 / (2 * κ) + 1 / (2 * (4 * b₀ + κ))]
    (∀ κ, (H κ).mulVec e_plus = (κ / 2) • e_plus) ∧
    (∀ κ, 0 < κ → (H κ).mulVec (xsol κ) = v1 ∧
      -(κ ^ 2) * (∑ i : Fin 4, v0 i * xsol κ i) = -(2 * b₀ * κ) / (4 * b₀ + κ)) ∧
    Filter.Tendsto (fun κ : ℝ => -(2 * b₀ * κ) / (4 * b₀ + κ)) Filter.atTop (nhds (-2 * b₀)) := by
  intro Q PtP H e_plus v0 v1 xsol
  -- Part 1: exact eigenvector H(κ) e₊ = (κ/2) e₊
  have heig : ∀ κ, (H κ).mulVec e_plus = (κ / 2) • e_plus := by
    intro κ
    ext i
    fin_cases i <;>
      simp [H, Q, PtP, e_plus, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  -- Part 2: exact solve H(κ) (xsol κ) = v1 and closed-form off-diagonal score Hessian
  have hsolve : ∀ κ, 0 < κ → (H κ).mulVec (xsol κ) = v1 ∧
      -(κ ^ 2) * (∑ i : Fin 4, v0 i * xsol κ i) = -(2 * b₀ * κ) / (4 * b₀ + κ) := by
    intro κ hκ
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have h4b : 4 * b₀ + κ ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [H, Q, PtP, xsol, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        field_simp [hκ0, h4b] <;> ring
    · simp [v0, xsol, Fin.sum_univ_four]
      field_simp [hκ0, h4b]
      ring
  -- Part 3: exact κ → ∞ limit = -2 b₀
  have hlim :
      Filter.Tendsto (fun κ : ℝ => -(2 * b₀ * κ) / (4 * b₀ + κ)) Filter.atTop (nhds (-2 * b₀)) := by
    have h1 : Filter.Tendsto (fun κ : ℝ => 4 * b₀ / κ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h2 : Filter.Tendsto (fun κ : ℝ => -(2 * b₀) / (4 * b₀ / κ + 1)) Filter.atTop
        (nhds (-(2 * b₀) / (0 + 1))) :=
      tendsto_const_nhds.div (h1.add tendsto_const_nhds) (by norm_num)
    have h3 : -(2 * b₀) / (0 + 1 : ℝ) = -2 * b₀ := by ring
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have h4b : 4 * b₀ + κ ≠ 0 := by linarith
    field_simp [hκ0, h4b]
  exact ⟨heig, hsolve, hlim⟩

end SwarmWave20_A20_D20_D21

/-! ### Mandatory `#print axioms` Audit Block (All 13 Theorems) -/
#print axioms SwarmWave20_A20_D20_D21.routeA_w20_t_hooft_twist_tanh_duality_and_el_gap_bound
#print axioms SwarmWave20_A20_D20_D21.routeA_w20_su2_twisteater_zero_barrier_path
#print axioms SwarmWave20_A20_D20_D21.routeA_w20_tv_dobrushin_cosh_tanh_sq
#print axioms SwarmWave20_A20_D20_D21.routeA_w20_u1_r4_heat_kernel_strict_contraction
#print axioms SwarmWave20_A20_D20_D21.routeA_w20_tomboulis_sign_flip_from_twist_comparison
#print axioms SwarmWave20_A20_D20_D21.routeD_w20_faddeev_popov_logdet_identity
#print axioms SwarmWave20_A20_D20_D21.routeD_w20_longitudinal_ghost_intertwining
#print axioms SwarmWave20_A20_D20_D21.routeD_w20_rank_k_gaussian_lem_det_bound
#print axioms SwarmWave20_A20_D20_D21.routeD_w20_bspline_uv_tail_and_masked_threshold
#print axioms SwarmWave20_A20_D20_D21.routeD_w21_adjoint_tadpole_xi_cancellation
#print axioms SwarmWave20_A20_D20_D21.routeD_w21_cell_masked_rg_structural_floor
#print axioms SwarmWave20_A20_D20_D21.routeD_w21_soft_pin_score_hessian_variance
#print axioms SwarmWave20_A20_D20_D21.routeD_w21_gaussian_4ring_high_kappa_pinch
