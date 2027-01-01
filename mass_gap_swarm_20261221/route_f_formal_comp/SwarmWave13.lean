/-
Formal Lean 4.28.0 certification of ALL 18 Red-Team-Cleared Wave 13 Algebraic, Analytic,
Spectral & Combinatorial Cores (strictly inside `route_f_formal_comp/`):

  - Part I  — Route A Wave 13 (`route_a_pressure/WAVE13_WINDOW_REFLECTION_AND_UV_NONTRIVIALITY.md` §4
              + Red-Team `AUDIT_WAVE13_AD_C14_AND_COLUMN_RETURNS.md` `Patch A13-1`, 5 theorems):
      1. `routeA_p0_one_minus_p0_le_half_delta`: Lemma 13.1 Part 2 exact `2 p₀(1 - p₀) ≤ 1 - ∑ pᵢ²`.
      2. `routeA_lambda_pow_one_minus_sq_max`: Lemma 13.1 Part 2 exact AM–GM maximum
         `λ^(m-2) (1 - λ)² ≤ (1 - 2/m)^(m-2) (4/m²)` (`m ≥ 3`) + `L²(q)` finite-sum corollary.
      3. `routeA_delta_min_monotone_floor`: Lemma 13.1 Part 1 WITH MANDATORY `Patch A13-1` (`max`!):
         exact piecewise formula, strict monotonicity on `[0, ∞)`, and universal spectral floor
         `max (2u/(1+u)²) (u/(1+u)) ≤ 1 - (1 + ∑ xᵢ²)/(1 + u)²`.
      4. `routeA_l4_clip_covariance_stability`: Lemma 13.2 exact `|Cov(X, Y) - Cov(X_M, Y_M)| ≤ 2 K₄^(3/4)/M`.
      5. `routeA_l6_clip_kappa3_stability`: Lemma 13.3 exact `|κ₃(X₁,X₂,X₃) - κ₃(Y₁,Y₂,Y₃)| ≤ 14 K₆^(2/3)/M`.

  - Part II — Route B Wave 13 (`route_b_affinity/WAVE13_EVEN_STAR_W2_GAP.md` §6
              + Red-Team `AUDIT_WAVE13B_AND_OPENAI_SYM27_PACK.md` `Patch B13-4`, 8 theorems):
      6. `routeB_barta_sn_l1_identity`: Theorem W13-1 exact `ℓ = 1` Barta `Sⁿ` differential quotient
         `n + (n+1)/(n+2)² r² sin²θ ≥ n` at `a = -r/(n+2)`.
      7. `routeB_barta_sn_l0_susy_identity`: Theorem W13-1 exact `ℓ = 0` SUSY-intertwined Barta `Sⁿ`
         differential quotient `n + 2n/(n+2)² r² sin²θ ≥ n` at `a = -2r/(n+2)`.
      8. `routeB_bessel_series_f1_f2_f3_identity`: Theorem W13-3 termwise factorial & exact `tsum`
         identity `f₁(x) - 2 f₂(x) = x f₃(x)` + singularity-free derivative identity.
      9. `routeB_L8_pinv_exact_rational`: Exact `8 × 8` rational Moore–Penrose pseudoinverse
         `L₈⁺ = (1/6) I₈ - (1/48) P_opp - (1/64) J₈`, `R_eff = 7/24`, and `[1/8, 1/6]` bracket on `1^⊥`.
     10. `routeB_k2222_rho_A7_exact`: Exact `7 × 7` Perron eigenvector of `A₇` with `ρ(A₇) = 2 + √10`
         and `3/4 < 4/(2 + √10) = 2(√10 - 2)/3 < 0.7749`.
     11. `routeB_commutator_quadratic_closure`: Exact commutator quadratic closure + `q`-monotonicity.
     12. `routeB_w_cancel_rayleigh_sqrt3_and_sqrt6`: Theorem W13-4 exact `L₈ e₀ = 6 v`, `vᵀ L₈⁺ v = 1/6`,
         original Haar-`S³` slope `√3`, AND Red-Team `Patch B13-4` equatorial-`S²` slope `√6 > √3`!
     13. `routeB_axial_gauge_gap_two_sevenths`: 4D axial-gauge gap `b < 2/7` vs KT-1 `U(1)` `b < 1/7`.

  - Part III — Route D Wave 13 (`route_d_rg_bridge/WAVE13_MULTISCALE_INDUCTION_I1_I2.md` §3.2
               + Red-Team `AUDIT_WAVE13B_AND_OPENAI_SYM27_PACK.md` `Patch D13-2`, 5 theorems):
     14. `routeD_coreD13_1_parallelogram_and_secular_root`: Parallelogram lower bound in any real
         inner-product space + unique 3D `ℤ₂³` Kato secular root `λ_D ∈ (0.190249, 0.190250)`.
     15. `routeD_coreD13_2_k4_clique_and_lorenz_threshold`: Vertex `K₄`-clique Schur bound `6√(2δ)`
         and Lorenz-subspace Weitzenböck positivity for `δ ≤ 2.045 × 10⁻⁴`.
     16. `routeD_coreD13_3_nonneg_majorization_and_symmetrization`: Nonnegative matrix majorization
         `‖A‖_{2→2} ≤ ‖B‖_{2→2}` and real quadratic-form symmetrization `⟨f, M f⟩ = ⟨f, (M+Mᵀ)/2 f⟩`.
     17. `routeD_coreD13_4_layer_cake_holder_convexity`: Genuine `intervalIntegral` Layer-Cake
         identities + discrete convex-combination lift of `{0, r_max}` bounds even when `A₀ > 0`!
     18. `routeD_coreD13_5_sym27_symanzik_and_fixed_point_one_sixth`: Exact rational Lüscher–Weisz
         `sym27` identities (`c₁ = -3/16, c₂+c₃ = -1/8`) + MANDATORY `Patch D13-2` axis recurrence
         `g₀ = -1/12, g_{j+1} = g_j/4 + 1/8 ⟹ g_j = 1/6 - 4^{-(j+1)} → 1/6 > 5/36`!

Standalone audit file. Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace SwarmWave13

noncomputable section

open Finset BigOperators Real

/-! ============================================================================
    PART I — ROUTE A WAVE 13 (5 Theorems, WITH `Patch A13-1`)
    ============================================================================ -/

/-- Auxiliary: for nonnegative finite reals, `∑ x_i^2 ≤ (∑ x_i)^2`. -/
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have hterm : ∀ i ∈ s, (f i) ^ 2 ≤ f i * ∑ j ∈ s, f j := by
    intro i hi
    have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum hf hi
    nlinarith [hf i hi]
  calc
    ∑ i ∈ s, (f i) ^ 2 ≤ ∑ i ∈ s, f i * ∑ j ∈ s, f j := Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := by rw [← Finset.sum_mul]
    _ = (∑ i ∈ s, f i) ^ 2 := by ring

/-- **Theorem 1 (`p0_one_minus_p0_le_half_delta`, Route A Wave 13 Lemma 13.1 Part 2):**
    For any finite probability distribution `p : Fin (N + 1) → ℝ` with largest atom `p 0`,
    `2 p₀(1 - p₀) ≤ 1 - ∑ pᵢ²`. -/
theorem routeA_p0_one_minus_p0_le_half_delta {N : ℕ} (p : Fin (N + 1) → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_max : ∀ i, p i ≤ p 0) (hp_sum : ∑ i, p i = 1) :
    2 * p 0 * (1 - p 0) ≤ 1 - ∑ i, (p i) ^ 2 := by
  let S : Finset (Fin (N + 1)) := Finset.univ.erase 0
  have hsplit : ∑ i : Fin (N + 1), p i = p 0 + ∑ i ∈ S, p i :=
    (Finset.add_sum_erase Finset.univ p (Finset.mem_univ 0)).symm
  have hsplit_sq : ∑ i : Fin (N + 1), (p i) ^ 2 = (p 0) ^ 2 + ∑ i ∈ S, (p i) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i => (p i) ^ 2) (Finset.mem_univ 0)).symm
  have hs_eq : ∑ i ∈ S, p i = 1 - p 0 := by linarith
  have hs_nn : 0 ≤ 1 - p 0 := by
    rw [← hs_eq]
    exact Finset.sum_nonneg (fun i _ => hp_nn i)
  by_cases hhalf : (1 / 2 : ℝ) ≤ p 0
  · have hsq : ∑ i ∈ S, (p i) ^ 2 ≤ (1 - p 0) ^ 2 := by
      rw [← hs_eq]
      exact sum_sq_le_sq_sum S p (fun i _ => hp_nn i)
    linarith [hsplit_sq, hsq]
  · push_neg at hhalf
    have hsq : ∑ i ∈ S, (p i) ^ 2 ≤ p 0 * (1 - p 0) := by
      calc
        ∑ i ∈ S, (p i) ^ 2 ≤ ∑ i ∈ S, p 0 * p i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          nlinarith [hp_nn i, hp_max i]
        _ = p 0 * ∑ i ∈ S, p i := by rw [← Finset.mul_sum]
        _ = p 0 * (1 - p 0) := by rw [hs_eq]
    nlinarith [hsplit_sq, hsq, hhalf, hs_nn]

/-- **Theorem 2 (`lambda_pow_one_minus_sq_max`, Route A Wave 13 Lemma 13.1 Part 2):**
    For all `m ≥ 3` and `λ ∈ [0, 1]`, weighted AM–GM gives the exact sharp bound
    `λ^(m - 2) (1 - λ)² ≤ (1 - 2/m)^(m - 2) (4/m²)` (attained at `λ = 1 - 2/m`),
    together with the finite-spectrum `L²(q)` operator-difference corollary. -/
theorem routeA_lambda_pow_one_minus_sq_max (m : ℕ) (hm : 3 ≤ m) :
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      lam ^ (m - 2) * (1 - lam) ^ 2 ≤ (1 - 2 / (m : ℝ)) ^ (m - 2) * (4 / (m : ℝ) ^ 2)) ∧
    (∀ (N : ℕ) (p lam : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ p 0) → (∑ i, p i = 1) →
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      p 0 * ∑ i ∈ Finset.univ.erase 0, p i * (lam i) ^ (m - 2) * (1 - lam i) ^ 2 ≤
        (2 / (m : ℝ) ^ 2) * (1 - 2 / (m : ℝ)) ^ (m - 2) * (1 - ∑ i, (p i) ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by
    have : 0 < m - 2 := by omega
    exact_mod_cast this
  have hcast_m2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
  have hmain : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      lam ^ (m - 2) * (1 - lam) ^ 2 ≤ (1 - 2 / (m : ℝ)) ^ (m - 2) * (4 / (m : ℝ) ^ 2) := by
    intro lam h0 h1
    set a : ℝ := ((m - 2 : ℕ) : ℝ) / (m : ℝ)
    set b : ℝ := 2 / (m : ℝ)
    have ha_pos : 0 < a := div_pos hm2_pos hm_pos
    have hb_pos : 0 < b := div_pos (by norm_num) hm_pos
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [hcast_m2]
      field_simp
      ring
    have ha_eq : a = 1 - 2 / (m : ℝ) := by
      dsimp [a]; rw [hcast_m2]; field_simp
    set x : ℝ := lam / a
    set y : ℝ := (1 - lam) / b
    have hx_nn : 0 ≤ x := div_nonneg h0 ha_pos.le
    have hy_nn : 0 ≤ y := div_nonneg (sub_nonneg.mpr h1) hb_pos.le
    have hamgm : x ^ a * y ^ b ≤ a * x + b * y :=
      Real.geom_mean_le_arith_mean2_weighted ha_pos.le hb_pos.le hx_nn hy_nn hab
    have hsum1 : a * x + b * y = 1 := by
      dsimp [x, y]
      rw [mul_div_cancel₀ _ ha_pos.ne', mul_div_cancel₀ _ hb_pos.ne']
      ring
    rw [hsum1] at hamgm
    have hpow : (x ^ a * y ^ b) ^ m ≤ (1 : ℝ) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hx_nn _) (Real.rpow_nonneg hy_nn _)) hamgm m
    rw [one_pow, mul_pow, ← Real.rpow_natCast (x ^ a) m, ← Real.rpow_natCast (y ^ b) m,
        ← Real.rpow_mul hx_nn, ← Real.rpow_mul hy_nn] at hpow
    have ham : a * (m : ℝ) = ((m - 2 : ℕ) : ℝ) := by
      dsimp [a]; exact div_mul_cancel₀ _ hm_pos.ne'
    have hbm : b * (m : ℝ) = ((2 : ℕ) : ℝ) := by
      dsimp [b]; exact div_mul_cancel₀ _ hm_pos.ne'
    rw [ham, hbm, Real.rpow_natCast, Real.rpow_natCast] at hpow
    have hden_pos : 0 < a ^ (m - 2) * b ^ 2 := mul_pos (pow_pos ha_pos _) (pow_pos hb_pos _)
    have hrewrite : x ^ (m - 2) * y ^ 2 = (lam ^ (m - 2) * (1 - lam) ^ 2) / (a ^ (m - 2) * b ^ 2) := by
      dsimp [x, y]; rw [div_pow, div_pow]; ring
    rw [hrewrite, div_le_one hden_pos] at hpow
    have hb2 : b ^ 2 = 4 / (m : ℝ) ^ 2 := by dsimp [b]; ring
    rw [ha_eq, hb2] at hpow
    exact hpow
  refine ⟨hmain, ?_⟩
  intro N p lam hp_nn hp_max hp_sum hlam
  set C : ℝ := (1 - 2 / (m : ℝ)) ^ (m - 2) * (4 / (m : ℝ) ^ 2)
  have h1 : ∑ i ∈ Finset.univ.erase 0, p i * (lam i) ^ (m - 2) * (1 - lam i) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase 0, p i * C := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hli := hmain (lam i) (hlam i).1 (hlam i).2
    have hpi := hp_nn i
    nlinarith
  have hs_eq : ∑ i ∈ Finset.univ.erase 0, p i = 1 - p 0 := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (0 : Fin (N + 1)))
    linarith
  have h2 : ∑ i ∈ Finset.univ.erase 0, p i * C = (1 - p 0) * C := by
    rw [← Finset.sum_mul, hs_eq]
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have h12 : 0 ≤ 1 - 2 / (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      rw [sub_nonneg, div_le_one hm_pos]; exact this
    positivity
  have hdel := routeA_p0_one_minus_p0_le_half_delta p hp_nn hp_max hp_sum
  have h3 : p 0 * ∑ i ∈ Finset.univ.erase 0, p i * (lam i) ^ (m - 2) * (1 - lam i) ^ 2 ≤
      p 0 * (1 - p 0) * C := by
    have := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (hp_nn 0)
    linarith
  have h4 : p 0 * (1 - p 0) * C ≤ (1 / 2) * (1 - ∑ i, (p i) ^ 2) * C := by
    nlinarith
  have h5 : (1 / 2) * (1 - ∑ i, (p i) ^ 2) * C =
      (2 / (m : ℝ) ^ 2) * (1 - 2 / (m : ℝ)) ^ (m - 2) * (1 - ∑ i, (p i) ^ 2) := by
    dsimp [C]; ring
  linarith

/-- Route A Wave 13 Lemma 13.1 monotone `Δ`-floor (WITH MANDATORY `Patch A13-1`: `max`, NOT `min`!). -/
def deltaMin (u : ℝ) : ℝ := max (2 * u / (1 + u) ^ 2) (u / (1 + u))

/-- **Theorem 3 (`delta_min_monotone_floor`, Route A Wave 13 Lemma 13.1 Part 1 + `Patch A13-1`):**
    1. Exact piecewise formula: `deltaMin u = 2u/(1+u)²` on `[0, 1]` and `u/(1+u)` on `[1, ∞)`
       (certifying `Patch A13-1`: `max` is strictly increasing while `min` decreases for `u > 1`).
    2. Strict monotonicity `StrictMonoOn deltaMin (Set.Ici 0)`.
    3. Universal spectral floor: for any finite excited spectrum `x_i ∈ [0, 1]` summing to `u`,
       `deltaMin u ≤ 1 - (1 + ∑ x_i²) / (1 + u)²`. -/
theorem routeA_delta_min_monotone_floor :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → deltaMin u = 2 * u / (1 + u) ^ 2) ∧
    (∀ u : ℝ, 1 ≤ u → deltaMin u = u / (1 + u)) ∧
    StrictMonoOn deltaMin (Set.Ici (0 : ℝ)) ∧
    (∀ (N : ℕ) (x : Fin N → ℝ) (u : ℝ),
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∑ i, x i = u) →
      deltaMin u ≤ 1 - (1 + ∑ i, (x i) ^ 2) / (1 + u) ^ 2) := by
  have hle1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → deltaMin u = 2 * u / (1 + u) ^ 2 := by
    intro u hu0 hu1
    unfold deltaMin
    apply max_eq_left
    have hpos : (0 : ℝ) < (1 + u) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by linarith : 0 < 1 + u) hpos]
    have hfac : 2 * u * (1 + u) - u * (1 + u) ^ 2 = u * (1 + u) * (1 - u) := by ring
    have hnn : 0 ≤ u * (1 + u) * (1 - u) := mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
    linarith
  have hge1 : ∀ u : ℝ, 1 ≤ u → deltaMin u = u / (1 + u) := by
    intro u hu1
    unfold deltaMin
    apply max_eq_right
    have hpos : (0 : ℝ) < (1 + u) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos (by linarith : 0 < 1 + u)]
    have hfac : u * (1 + u) ^ 2 - 2 * u * (1 + u) = u * (1 + u) * (u - 1) := by ring
    have hnn : 0 ≤ u * (1 + u) * (u - 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hmono_le1 : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      2 * u / (1 + u) ^ 2 < 2 * v / (1 + v) ^ 2 := by
    intro u v hu0 huv hv1
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + u)) (sq_pos_of_pos (by linarith : 0 < 1 + v))]
    have : 2 * v * (1 + u) ^ 2 - 2 * u * (1 + v) ^ 2 = 2 * (v - u) * (1 - u * v) := by ring
    have huv_lt1 : u * v < 1 := by nlinarith
    nlinarith
  have hmono_ge1 : ∀ u v : ℝ, 1 ≤ u → u < v → u / (1 + u) < v / (1 + v) := by
    intro u v hu1 huv
    rw [div_lt_div_iff₀ (by linarith : 0 < 1 + u) (by linarith : 0 < 1 + v)]
    nlinarith
  have hstrict : StrictMonoOn deltaMin (Set.Ici (0 : ℝ)) := by
    intro u hu v hv huv
    simp only [Set.mem_Ici] at hu hv
    by_cases hv1 : v ≤ 1
    · rw [hle1 u hu (huv.le.trans hv1), hle1 v hv hv1]
      exact hmono_le1 u v hu huv hv1
    · push_neg at hv1
      by_cases hu1 : 1 ≤ u
      · rw [hge1 u hu1, hge1 v hv1.le]
        exact hmono_ge1 u v hu1 huv
      · push_neg at hu1
        have h1 : deltaMin u < deltaMin 1 := by
          rw [hle1 u hu hu1.le, hle1 1 (by norm_num) le_rfl]
          exact hmono_le1 u 1 hu hu1 le_rfl
        have h2 : deltaMin 1 < deltaMin v := by
          rw [hge1 1 le_rfl, hge1 v hv1.le]
          exact hmono_ge1 1 v le_rfl hv1
        exact h1.trans h2
  refine ⟨hle1, hge1, hstrict, ?_⟩
  intro N x u hx hsum
  have hu_nn : 0 ≤ u := by rw [← hsum]; exact Finset.sum_nonneg (fun i _ => (hx i).1)
  have h1u_pos : 0 < (1 + u) ^ 2 := by positivity
  unfold deltaMin
  apply max_le
  · -- Branch 1: `∑ x_i^2 ≤ u^2`
    have hsq : ∑ i, (x i) ^ 2 ≤ u ^ 2 := by
      rw [← hsum]
      exact sum_sq_le_sq_sum Finset.univ x (fun i _ => (hx i).1)
    have hnum : 2 * u ≤ (1 + u) ^ 2 - (1 + ∑ i, (x i) ^ 2) := by nlinarith
    rw [le_sub_iff_add_le, ← add_div, div_le_one h1u_pos]
    linarith
  · -- Branch 2: `x_i ≤ 1 → x_i^2 ≤ x_i → ∑ x_i^2 ≤ u`
    have hsq : ∑ i, (x i) ^ 2 ≤ u := by
      rw [← hsum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      nlinarith [(hx i).1, (hx i).2]
    have hfrac : (1 + ∑ i, (x i) ^ 2) / (1 + u) ^ 2 ≤ 1 / (1 + u) := by
      rw [div_le_div_iff₀ h1u_pos (by linarith : 0 < 1 + u)]
      nlinarith
    have hsub : u / (1 + u) = 1 - 1 / (1 + u) := by
      field_simp [show (1 + u) ≠ 0 by linarith]; ring
    linarith

/-- Symmetric bounded clipping `clipM M x = max (-M) (min M x)`. -/
def clipM (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma clipM_abs_le (M x : ℝ) (hM : 0 ≤ M) : |clipM M x| ≤ |x| := by
  unfold clipM
  rw [abs_le]
  rcases le_total x (-M) with h1 | h1
  · have h2 : min M x = x := min_eq_right (by linarith)
    rw [h2, max_eq_left h1]
    have hx_abs : |x| = -x := abs_of_nonpos (by linarith)
    rw [hx_abs]; constructor <;> linarith
  · rcases le_total x M with h2 | h2
    · have h3 : min M x = x := min_eq_right h2
      rw [h3, max_eq_right h1]
      exact ⟨neg_abs_le x, le_abs_self x⟩
    · have h3 : min M x = M := min_eq_left h2
      rw [h3, max_eq_right (by linarith)]
      have hx_abs : |x| = x := abs_of_nonneg (by linarith)
      rw [hx_abs]; constructor <;> linarith

private lemma clipM_diff_sq_le (M x : ℝ) (hM : 0 < M) :
    (x - clipM M x) ^ 2 ≤ x ^ 4 / M ^ 2 := by
  unfold clipM
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  rw [le_div_iff₀ hM2]
  rcases le_total x (-M) with h1 | h1
  · have hmin : min M x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1]
    have hdiff : (x - -M) ^ 2 ≤ x ^ 2 := by nlinarith
    have hx2 : M ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith
  · rcases le_total x M with h2 | h2
    · have hmin : min M x = x := min_eq_right h2
      rw [hmin, max_eq_right h1, sub_self, zero_pow (by norm_num), zero_mul]
      positivity
    · have hmin : min M x = M := min_eq_left h2
      rw [hmin, max_eq_right (by linarith)]
      have hdiff : (x - M) ^ 2 ≤ x ^ 2 := by nlinarith
      have hx2 : M ^ 2 ≤ x ^ 2 := by nlinarith
      nlinarith

private lemma clipM_diff_abs_cube_le (M x : ℝ) (hM : 0 < M) :
    |x - clipM M x| ^ 3 ≤ x ^ 6 / M ^ 3 := by
  unfold clipM
  have hM3 : 0 < M ^ 3 := pow_pos hM 3
  rw [le_div_iff₀ hM3]
  rcases le_total x (-M) with h1 | h1
  · have hmin : min M x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1]
    have habs : |x - -M| = -(x + M) := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have hle1 : -(x + M) ≤ -x := by linarith
    have hnn1 : 0 ≤ -(x + M) := by linarith
    have hc1 : (-(x + M)) ^ 3 ≤ (-x) ^ 3 := pow_le_pow_left₀ hnn1 hle1 3
    have hm3 : M ^ 3 ≤ (-x) ^ 3 := pow_le_pow_left₀ hM.le (by linarith) 3
    have hkey : (-(x + M)) ^ 3 * M ^ 3 ≤ (-x) ^ 3 * (-x) ^ 3 :=
      mul_le_mul hc1 hm3 (pow_nonneg hM.le 3) (pow_nonneg (by linarith) 3)
    linarith [show (-x) ^ 3 * (-x) ^ 3 = x ^ 6 by ring]
  · rcases le_total x M with h2 | h2
    · have hmin : min M x = x := min_eq_right h2
      rw [hmin, max_eq_right h1, sub_self, abs_zero, zero_pow (by norm_num), zero_mul]
      positivity
    · have hmin : min M x = M := min_eq_left h2
      rw [hmin, max_eq_right (by linarith)]
      have habs : |x - M| = x - M := abs_of_nonneg (by linarith)
      rw [habs]
      have hc1 : (x - M) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hm3 : M ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hM.le h2 3
      have hkey : (x - M) ^ 3 * M ^ 3 ≤ x ^ 3 * x ^ 3 :=
        mul_le_mul hc1 hm3 (pow_nonneg hM.le 3) (pow_nonneg (by linarith) 3)
      linarith [show x ^ 3 * x ^ 3 = x ^ 6 by ring]

/-- Weighted finite-sum Cauchy–Schwarz: `(∑ w a b)² ≤ (∑ w a²)(∑ w b²)`. -/
private lemma weighted_cauchy_schwarz {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * a i * b i) ^ 2 ≤ (∑ i, w i * (a i) ^ 2) * (∑ i, w i * (b i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (w i) * a i) (g := fun i => Real.sqrt (w i) * b i)
  have hL : ∑ i, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) = ∑ i, w i * a i * b i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := Real.mul_self_sqrt (hw i)
    calc (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * a i * b i := by ring
      _ = w i * a i * b i := by rw [this]
  have hR1 : ∑ i, (Real.sqrt (w i) * a i) ^ 2 = ∑ i, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hR2 : ∑ i, (Real.sqrt (w i) * b i) ^ 2 = ∑ i, w i * (b i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rwa [hL, hR1, hR2] at h

/-- Weighted finite-sum variance ≤ second moment. -/
private lemma weighted_var_le_second_moment {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∑ i, w i * (f i - ∑ j, w j * f j) ^ 2 ≤ ∑ i, w i * (f i) ^ 2 := by
  set μ : ℝ := ∑ j, w j * f j
  have hexp : ∑ i, w i * (f i - μ) ^ 2 = ∑ i, w i * (f i) ^ 2 - μ ^ 2 := by
    have h1 : ∀ i, w i * (f i - μ) ^ 2 = w i * (f i) ^ 2 - 2 * μ * (w i * f i) + μ ^ 2 * w i := by
      intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    change ∑ i, w i * (f i) ^ 2 - 2 * μ * μ + μ ^ 2 * 1 = ∑ i, w i * (f i) ^ 2 - μ ^ 2
    ring
  rw [hexp]
  nlinarith [sq_nonneg μ]

/-- Weighted finite-sum covariance bound `|Cov(A, B)| ≤ √(E[A²]) √(E[B²])`. -/
private lemma weighted_cov_le_l2 {ι : Type*} [Fintype ι]
    (w A B : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    |∑ i, w i * (A i - ∑ j, w j * A j) * (B i - ∑ j, w j * B j)| ≤
      Real.sqrt (∑ i, w i * (A i) ^ 2) * Real.sqrt (∑ i, w i * (B i) ^ 2) := by
  set μA := ∑ j, w j * A j
  set μB := ∑ j, w j * B j
  have hcs := weighted_cauchy_schwarz w (fun i => A i - μA) (fun i => B i - μB) hw
  have hvA := weighted_var_le_second_moment w A hw hsum
  have hvB := weighted_var_le_second_moment w B hw hsum
  have hnnA : 0 ≤ ∑ i, w i * (A i - μA) ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hnnB : 0 ≤ ∑ i, w i * (B i - μB) ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hnnA2 : 0 ≤ ∑ i, w i * (A i) ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hnnB2 : 0 ≤ ∑ i, w i * (B i) ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hsq : (∑ i, w i * (A i - μA) * (B i - μB)) ^ 2 ≤
      (Real.sqrt (∑ i, w i * (A i) ^ 2) * Real.sqrt (∑ i, w i * (B i) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnnA2, Real.sq_sqrt hnnB2]
    exact hcs.trans (mul_le_mul hvA hvB hnnB hnnA2)
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i, w i * (A i) ^ 2) * Real.sqrt (∑ i, w i * (B i) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs_nn] at this

/-- **Theorem 4 (`l4_clip_covariance_stability`, Route A Wave 13 Lemma 13.2):**
    For any finite probability measure `w`, centered `X, Y` with `E[X⁴], E[Y⁴] ≤ K₄`, and `M > 0`,
    `|Cov(X, Y) - Cov(clip_M(X), clip_M(Y))| ≤ 2 K₄^(3/4) / M`. -/
theorem routeA_l4_clip_covariance_stability {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) (K4 M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hM : 0 < M) (hK4 : 0 ≤ K4)
    (hX0 : ∑ i, w i * X i = 0) (hY0 : ∑ i, w i * Y i = 0)
    (hX4 : ∑ i, w i * (X i) ^ 4 ≤ K4) (hY4 : ∑ i, w i * (Y i) ^ 4 ≤ K4) :
    |(∑ i, w i * X i * Y i) -
      (∑ i, w i * (clipM M (X i) - ∑ j, w j * clipM M (X j)) *
        (clipM M (Y i) - ∑ j, w j * clipM M (Y j)))| ≤
      2 * K4 ^ ((3 : ℝ) / 4) / M := by
  let XM : ι → ℝ := fun i => clipM M (X i)
  let YM : ι → ℝ := fun i => clipM M (Y i)
  let RX : ι → ℝ := fun i => X i - XM i
  let RY : ι → ℝ := fun i => Y i - YM i
  set μXM := ∑ j, w j * XM j
  set μYM := ∑ j, w j * YM j
  -- Bilinear covariance split: Cov(X, Y) - Cov(XM, YM) = Cov(RX, Y) + Cov(XM, RY)
  have hcov_split :
      (∑ i, w i * X i * Y i) - (∑ i, w i * (XM i - μXM) * (YM i - μYM)) =
      (∑ i, w i * (RX i - ∑ j, w j * RX j) * (Y i - ∑ j, w j * Y j)) +
      (∑ i, w i * (XM i - μXM) * (RY i - ∑ j, w j * RY j)) := by
    have hμRX : ∑ j, w j * RX j = -μXM := by
      have : ∀ j, w j * RX j = w j * X j - w j * XM j := fun j => by dsimp [RX]; ring
      simp_rw [this, Finset.sum_sub_distrib, hX0]; ring
    have hμRY : ∑ j, w j * RY j = -μYM := by
      have : ∀ j, w j * RY j = w j * Y j - w j * YM j := fun j => by dsimp [RY]; ring
      simp_rw [this, Finset.sum_sub_distrib, hY0]; ring
    rw [hμRX, hμRY, hY0]
    have h1 : ∀ i,
        w i * (RX i - -μXM) * (Y i - 0) + w i * (XM i - μXM) * (RY i - -μYM) =
        w i * X i * Y i - w i * (XM i - μXM) * (YM i - μYM) := by
      intro i; dsimp [RX, RY]; ring
    rw [← Finset.sum_add_distrib]
    simp_rw [h1, Finset.sum_sub_distrib]
  rw [hcov_split]
  -- Bound E[RX²], E[RY²] ≤ K4 / M² and E[Y²], E[XM²] ≤ √K4
  have hRX2 : ∑ i, w i * (RX i) ^ 2 ≤ K4 / M ^ 2 := by
    calc ∑ i, w i * (RX i) ^ 2
        ≤ ∑ i, w i * ((X i) ^ 4 / M ^ 2) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (clipM_diff_sq_le M (X i) hM) (hw i))
      _ = (∑ i, w i * (X i) ^ 4) / M ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ K4 / M ^ 2 := div_le_div_of_nonneg_right hX4 (sq_nonneg M)
  have hRY2 : ∑ i, w i * (RY i) ^ 2 ≤ K4 / M ^ 2 := by
    calc ∑ i, w i * (RY i) ^ 2
        ≤ ∑ i, w i * ((Y i) ^ 4 / M ^ 2) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (clipM_diff_sq_le M (Y i) hM) (hw i))
      _ = (∑ i, w i * (Y i) ^ 4) / M ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ K4 / M ^ 2 := div_le_div_of_nonneg_right hY4 (sq_nonneg M)
  have h2_le_sqrt4 : ∀ Z : ι → ℝ, ∑ i, w i * (Z i) ^ 4 ≤ K4 →
      ∑ i, w i * (Z i) ^ 2 ≤ Real.sqrt K4 := by
    intro Z hZ4
    have hcs := weighted_cauchy_schwarz w (fun i => (Z i) ^ 2) (fun _ => 1) hw
    have h1 : ∑ i, w i * (Z i) ^ 2 * 1 = ∑ i, w i * (Z i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have h2 : ∑ i, w i * ((Z i) ^ 2) ^ 2 = ∑ i, w i * (Z i) ^ 4 := by
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have h3 : ∑ i, w i * (1 : ℝ) ^ 2 = 1 := by simp [hsum]
    rw [h1, h2, h3, mul_one] at hcs
    have hnn : 0 ≤ ∑ i, w i * (Z i) ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    have := Real.sqrt_le_sqrt (hcs.trans hZ4)
    rwa [Real.sqrt_sq hnn] at this
  have hY2 : ∑ i, w i * (Y i) ^ 2 ≤ Real.sqrt K4 := h2_le_sqrt4 Y hY4
  have hXM2 : ∑ i, w i * (XM i) ^ 2 ≤ Real.sqrt K4 := by
    have hle : ∑ i, w i * (XM i) ^ 2 ≤ ∑ i, w i * (X i) ^ 2 := by
      refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
      have ha := clipM_abs_le M (X i) hM.le
      nlinarith [sq_abs (XM i), sq_abs (X i), abs_nonneg (XM i)]
    exact hle.trans (h2_le_sqrt4 X hX4)
  -- Product of square roots equals K4^(3/4) / M
  have hprod : Real.sqrt (K4 / M ^ 2) * Real.sqrt (Real.sqrt K4) = K4 ^ ((3 : ℝ) / 4) / M := by
    rw [Real.sqrt_div hK4, Real.sqrt_sq hM.le]
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hK4]
    have hdiv : K4 ^ ((1 : ℝ) / 2) / M * K4 ^ ((1 : ℝ) / 2 * ((1 : ℝ) / 2)) =
        (K4 ^ ((1 : ℝ) / 2) * K4 ^ ((1 : ℝ) / 4)) / M := by
      have hexp : ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = (1 : ℝ) / 4 := by norm_num
      rw [hexp]; ring
    rw [hdiv, ← Real.rpow_add' hK4 (by norm_num : (1 : ℝ) / 2 + 1 / 4 ≠ 0)]
    norm_num
  have hterm1 : |∑ i, w i * (RX i - ∑ j, w j * RX j) * (Y i - ∑ j, w j * Y j)| ≤ K4 ^ ((3 : ℝ) / 4) / M := by
    calc |∑ i, w i * (RX i - ∑ j, w j * RX j) * (Y i - ∑ j, w j * Y j)|
        ≤ Real.sqrt (∑ i, w i * (RX i) ^ 2) * Real.sqrt (∑ i, w i * (Y i) ^ 2) :=
          weighted_cov_le_l2 w RX Y hw hsum
      _ ≤ Real.sqrt (K4 / M ^ 2) * Real.sqrt (Real.sqrt K4) :=
          mul_le_mul (Real.sqrt_le_sqrt hRX2) (Real.sqrt_le_sqrt hY2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = K4 ^ ((3 : ℝ) / 4) / M := hprod
  have hterm2 : |∑ i, w i * (XM i - μXM) * (RY i - ∑ j, w j * RY j)| ≤ K4 ^ ((3 : ℝ) / 4) / M := by
    calc |∑ i, w i * (XM i - μXM) * (RY i - ∑ j, w j * RY j)|
        ≤ Real.sqrt (∑ i, w i * (XM i) ^ 2) * Real.sqrt (∑ i, w i * (RY i) ^ 2) :=
          weighted_cov_le_l2 w XM RY hw hsum
      _ ≤ Real.sqrt (Real.sqrt K4) * Real.sqrt (K4 / M ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hXM2) (Real.sqrt_le_sqrt hRY2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = K4 ^ ((3 : ℝ) / 4) / M := by rw [mul_comm, hprod]
  calc |(∑ i, w i * (RX i - ∑ j, w j * RX j) * (Y i - ∑ j, w j * Y j)) +
        (∑ i, w i * (XM i - μXM) * (RY i - ∑ j, w j * RY j))|
      ≤ |∑ i, w i * (RX i - ∑ j, w j * RX j) * (Y i - ∑ j, w j * Y j)| +
        |∑ i, w i * (XM i - μXM) * (RY i - ∑ j, w j * RY j)| := abs_add_le _ _
    _ ≤ K4 ^ ((3 : ℝ) / 4) / M + K4 ^ ((3 : ℝ) / 4) / M := add_le_add hterm1 hterm2
    _ = 2 * K4 ^ ((3 : ℝ) / 4) / M := by ring

/-- 3-term AM–GM for nonnegative reals: `x * y * z ≤ (x³ + y³ + z³) / 3`. -/
private lemma amgm3_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-- Weighted finite-sum 3-factor Hölder inequality (`1/3 + 1/3 + 1/3 = 1`). -/
private lemma weighted_holder3 {ι : Type*} [Fintype ι]
    (w a b c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |∑ i, w i * a i * b i * c i| ≤
      (∑ i, w i * |a i| ^ 3) ^ ((1 : ℝ) / 3) *
      (∑ i, w i * |b i| ^ 3) ^ ((1 : ℝ) / 3) *
      (∑ i, w i * |c i| ^ 3) ^ ((1 : ℝ) / 3) := by
  set A := (∑ i, w i * |a i| ^ 3) ^ ((1 : ℝ) / 3)
  set B := (∑ i, w i * |b i| ^ 3) ^ ((1 : ℝ) / 3)
  set C := (∑ i, w i * |c i| ^ 3) ^ ((1 : ℝ) / 3)
  have hSA_nn : 0 ≤ ∑ i, w i * |a i| ^ 3 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))
  have hSB_nn : 0 ≤ ∑ i, w i * |b i| ^ 3 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))
  have hSC_nn : 0 ≤ ∑ i, w i * |c i| ^ 3 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hSA_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hSB_nn _
  have hC_nn : 0 ≤ C := Real.rpow_nonneg hSC_nn _
  have hA3 : A ^ 3 = ∑ i, w i * |a i| ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSA_nn]; norm_num
  have hB3 : B ^ 3 = ∑ i, w i * |b i| ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSB_nn]; norm_num
  have hC3 : C ^ 3 = ∑ i, w i * |c i| ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSC_nn]; norm_num
  -- Zero-norm case
  by_cases hzero : A = 0 ∨ B = 0 ∨ C = 0
  · have hsum0 : ∑ i, w i * a i * b i * c i = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rcases hzero with hA0 | hB0 | hC0
      · have hS0 : ∑ j, w j * |a j| ^ 3 = 0 := by rw [← hA3, hA0]; norm_num
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (pow_nonneg (abs_nonneg _) 3))).mp hS0 i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi0 with hw0 | ha0
        · simp [hw0]
        · have : a i = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero ha0)
          simp [this]
      · have hS0 : ∑ j, w j * |b j| ^ 3 = 0 := by rw [← hB3, hB0]; norm_num
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (pow_nonneg (abs_nonneg _) 3))).mp hS0 i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi0 with hw0 | hb0
        · simp [hw0]
        · have : b i = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero hb0)
          simp [this]
      · have hS0 : ∑ j, w j * |c j| ^ 3 = 0 := by rw [← hC3, hC0]; norm_num
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (pow_nonneg (abs_nonneg _) 3))).mp hS0 i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi0 with hw0 | hc0
        · simp [hw0]
        · have : c i = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero hc0)
          simp [this]
    rw [hsum0, abs_zero]
    positivity
  · push_neg at hzero
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hzero.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hzero.2.1)
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hzero.2.2)
    have hABC_pos : 0 < A * B * C := mul_pos (mul_pos hA_pos hB_pos) hC_pos
    have hbound : ∑ i, w i * (|a i| / A) * (|b i| / B) * (|c i| / C) ≤ 1 := by
      calc ∑ i, w i * (|a i| / A) * (|b i| / B) * (|c i| / C)
          = ∑ i, w i * ((|a i| / A) * (|b i| / B) * (|c i| / C)) := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ ∑ i, w i * (((|a i| / A) ^ 3 + (|b i| / B) ^ 3 + (|c i| / C) ^ 3) / 3) := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
              (amgm3_cube (div_nonneg (abs_nonneg _) hA_pos.le)
                          (div_nonneg (abs_nonneg _) hB_pos.le)
                          (div_nonneg (abs_nonneg _) hC_pos.le)) (hw i))
        _ = ((∑ i, w i * |a i| ^ 3) / A ^ 3 + (∑ i, w i * |b i| ^ 3) / B ^ 3 +
             (∑ i, w i * |c i| ^ 3) / C ^ 3) / 3 := by
            have hexp : ∀ i, w i * (((|a i| / A) ^ 3 + (|b i| / B) ^ 3 + (|c i| / C) ^ 3) / 3) =
                (w i * |a i| ^ 3 / A ^ 3 + w i * |b i| ^ 3 / B ^ 3 + w i * |c i| ^ 3 / C ^ 3) / 3 :=
              fun i => by ring
            simp_rw [hexp, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div]
        _ = 1 := by
            rw [← hA3, ← hB3, ← hC3, div_self (pow_pos hA_pos 3).ne',
                div_self (pow_pos hB_pos 3).ne', div_self (pow_pos hC_pos 3).ne']
            norm_num
    have hpull : ∑ i, w i * (|a i| / A) * (|b i| / B) * (|c i| / C) =
        (∑ i, w i * |a i| * |b i| * |c i|) / (A * B * C) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpull, div_le_one hABC_pos] at hbound
    calc |∑ i, w i * a i * b i * c i|
        ≤ ∑ i, |w i * a i * b i * c i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, w i * |a i| * |b i| * |c i| := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [abs_mul, abs_of_nonneg (hw i)]
      _ ≤ A * B * C := hbound

/-- Weighted finite-sum `L³` triangle inequality (Minkowski for `p = 3`). -/
private lemma weighted_l3_triangle {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * |a i + b i| ^ 3) ^ ((1 : ℝ) / 3) ≤
      (∑ i, w i * |a i| ^ 3) ^ ((1 : ℝ) / 3) + (∑ i, w i * |b i| ^ 3) ^ ((1 : ℝ) / 3) := by
  set S := (∑ i, w i * |a i + b i| ^ 3) ^ ((1 : ℝ) / 3)
  set A := (∑ i, w i * |a i| ^ 3) ^ ((1 : ℝ) / 3)
  set B := (∑ i, w i * |b i| ^ 3) ^ ((1 : ℝ) / 3)
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))) _
  by_cases hS0 : S = 0
  · rw [hS0]; linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hS3 : S ^ 3 = ∑ i, w i * |a i + b i| ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3)))]; norm_num
    have h1 := weighted_holder3 w (fun i => |a i|) (fun i => |a i + b i|) (fun i => |a i + b i|) hw
    have h2 := weighted_holder3 w (fun i => |b i|) (fun i => |a i + b i|) (fun i => |a i + b i|) hw
    simp only [abs_abs] at h1 h2
    have h1_nn : 0 ≤ ∑ i, w i * |a i| * |a i + b i| * |a i + b i| :=
      Finset.sum_nonneg (fun i _ => by positivity [hw i])
    have h2_nn : 0 ≤ ∑ i, w i * |b i| * |a i + b i| * |a i + b i| :=
      Finset.sum_nonneg (fun i _ => by positivity [hw i])
    rw [abs_of_nonneg h1_nn] at h1
    rw [abs_of_nonneg h2_nn] at h2
    have hstep : S ^ 3 ≤ (A + B) * S ^ 2 := by
      calc S ^ 3 = ∑ i, w i * |a i + b i| ^ 3 := hS3
        _ ≤ ∑ i, w i * (|a i| + |b i|) * |a i + b i| * |a i + b i| := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have htr := abs_add_le (a i) (b i)
            have hwi := hw i
            have hab := abs_nonneg (a i + b i)
            calc w i * |a i + b i| ^ 3
                = w i * |a i + b i| * |a i + b i| * |a i + b i| := by ring
              _ ≤ w i * (|a i| + |b i|) * |a i + b i| * |a i + b i| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr hwi) hab) hab
        _ = (∑ i, w i * |a i| * |a i + b i| * |a i + b i|) +
            (∑ i, w i * |b i| * |a i + b i| * |a i + b i|) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ A * S * S + B * S * S := add_le_add h1 h2
        _ = (A + B) * S ^ 2 := by ring
    nlinarith [sq_pos_of_pos hS_pos]

/-- **Theorem 5 (`l6_clip_kappa3_stability`, Route A Wave 13 Lemma 13.3):**
    For any finite probability measure `w`, centered `X₁, X₂, X₃` with `E[X_r⁶] ≤ K₆`, and `M > 0`,
    `|κ₃(X₁, X₂, X₃) - κ₃(clip_M(X₁), clip_M(X₂), clip_M(X₃))| ≤ 14 K₆^(2/3) / M`. -/
theorem routeA_l6_clip_kappa3_stability {ι : Type*} [Fintype ι]
    (w X1 X2 X3 : ι → ℝ) (K6 M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hM : 0 < M) (hK6 : 0 ≤ K6)
    (h10 : ∑ i, w i * X1 i = 0) (h20 : ∑ i, w i * X2 i = 0) (h30 : ∑ i, w i * X3 i = 0)
    (h16 : ∑ i, w i * (X1 i) ^ 6 ≤ K6) (h26 : ∑ i, w i * (X2 i) ^ 6 ≤ K6)
    (h36 : ∑ i, w i * (X3 i) ^ 6 ≤ K6) :
    |(∑ i, w i * X1 i * X2 i * X3 i) -
      (∑ i, w i * (clipM M (X1 i) - ∑ j, w j * clipM M (X1 j)) *
        (clipM M (X2 i) - ∑ j, w j * clipM M (X2 j)) *
        (clipM M (X3 i) - ∑ j, w j * clipM M (X3 j)))| ≤
      14 * K6 ^ ((2 : ℝ) / 3) / M := by
  let norm3 : (ι → ℝ) → ℝ := fun f => (∑ i, w i * |f i| ^ 3) ^ ((1 : ℝ) / 3)
  have hmean_le : ∀ f : ι → ℝ, |∑ i, w i * f i| ≤ norm3 f := by
    intro f
    have h := weighted_holder3 w f (fun _ => 1) (fun _ => 1) hw
    simp only [mul_one, abs_one, one_pow, hsum, Real.one_rpow] at h
    exact h
  have hconst_n3 : ∀ c : ℝ, norm3 (fun _ => c) = |c| := by
    intro c
    dsimp [norm3]
    rw [← Finset.sum_mul, hsum, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
    norm_num
  have hX_n3 : ∀ X : ι → ℝ, ∑ i, w i * (X i) ^ 6 ≤ K6 → norm3 X ≤ K6 ^ ((1 : ℝ) / 6) := by
    intro X hX6
    have hcs := weighted_cauchy_schwarz w (fun i => |X i| ^ 3) (fun _ => 1) hw
    have h1 : ∑ i, w i * |X i| ^ 3 * 1 = ∑ i, w i * |X i| ^ 3 := Finset.sum_congr rfl (fun i _ => by ring)
    have h2 : ∑ i, w i * (|X i| ^ 3) ^ 2 = ∑ i, w i * (X i) ^ 6 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : (|X i| ^ 3) ^ 2 = (|X i| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    have h3 : ∑ i, w i * (1 : ℝ) ^ 2 = 1 := by simp [hsum]
    rw [h1, h2, h3, mul_one] at hcs
    have hS_nn : 0 ≤ ∑ i, w i * |X i| ^ 3 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))
    have hle_sqrt : ∑ i, w i * |X i| ^ 3 ≤ K6 ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have := Real.sqrt_le_sqrt (hcs.trans hX6)
      rwa [Real.sqrt_sq hS_nn] at this
    calc norm3 X = (∑ i, w i * |X i| ^ 3) ^ ((1 : ℝ) / 3) := rfl
      _ ≤ (K6 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hS_nn hle_sqrt (by norm_num)
      _ = K6 ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_mul hK6]; norm_num
  have hR_n3 : ∀ X : ι → ℝ, ∑ i, w i * (X i) ^ 6 ≤ K6 →
      norm3 (fun i => X i - clipM M (X i)) ≤ K6 ^ ((1 : ℝ) / 3) / M := by
    intro X hX6
    have hS_nn : 0 ≤ ∑ i, w i * |X i - clipM M (X i)| ^ 3 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))
    have hle : ∑ i, w i * |X i - clipM M (X i)| ^ 3 ≤ K6 / M ^ 3 := by
      calc ∑ i, w i * |X i - clipM M (X i)| ^ 3
          ≤ ∑ i, w i * ((X i) ^ 6 / M ^ 3) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (clipM_diff_abs_cube_le M (X i) hM) (hw i))
        _ = (∑ i, w i * (X i) ^ 6) / M ^ 3 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ K6 / M ^ 3 := div_le_div_of_nonneg_right hX6 (pow_nonneg hM.le 3)
    calc norm3 (fun i => X i - clipM M (X i))
        ≤ (K6 / M ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hS_nn hle (by norm_num)
      _ = K6 ^ ((1 : ℝ) / 3) / (M ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := Real.div_rpow hK6 (pow_nonneg hM.le 3) _
      _ = K6 ^ ((1 : ℝ) / 3) / M := by
          rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le]; norm_num
  have hdiff_n3 : ∀ X : ι → ℝ, ∑ i, w i * X i = 0 → ∑ i, w i * (X i) ^ 6 ≤ K6 →
      norm3 (fun i => X i - (clipM M (X i) - ∑ j, w j * clipM M (X j))) ≤ 2 * K6 ^ ((1 : ℝ) / 3) / M := by
    intro X hX0 hX6
    let R : ι → ℝ := fun i => X i - clipM M (X i)
    have hmean_eq : ∑ j, w j * clipM M (X j) = -(∑ j, w j * R j) := by
      have : ∀ j, w j * R j = w j * X j - w j * clipM M (X j) := fun j => by dsimp [R]; ring
      simp_rw [this, Finset.sum_sub_distrib, hX0]; ring
    have hfun : (fun i => X i - (clipM M (X i) - ∑ j, w j * clipM M (X j))) =
        (fun i => R i + (-(∑ j, w j * R j))) := by
      ext i; dsimp [R]; rw [hmean_eq]; ring
    rw [hfun]
    have htr := weighted_l3_triangle w R (fun _ => -(∑ j, w j * R j)) hw
    have hc : norm3 (fun _ => -(∑ j, w j * R j)) = |∑ j, w j * R j| := by
      rw [hconst_n3, abs_neg]
    have h1 : norm3 (fun i => R i + -(∑ j, w j * R j)) ≤ norm3 R + norm3 (fun _ => -(∑ j, w j * R j)) := htr
    have h2 := hmean_le R
    have h3 : norm3 R ≤ K6 ^ ((1 : ℝ) / 3) / M := hR_n3 X hX6
    have h2sum : K6 ^ ((1 : ℝ) / 3) / M + K6 ^ ((1 : ℝ) / 3) / M = 2 * K6 ^ ((1 : ℝ) / 3) / M := by ring
    linarith
  have hYt_n3 : ∀ X : ι → ℝ, ∑ i, w i * (X i) ^ 6 ≤ K6 →
      norm3 (fun i => clipM M (X i) - ∑ j, w j * clipM M (X j)) ≤ 2 * K6 ^ ((1 : ℝ) / 6) := by
    intro X hX6
    let Y : ι → ℝ := fun i => clipM M (X i)
    have hY_le_X : norm3 Y ≤ norm3 X := by
      apply Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3)))
      · refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (clipM_abs_le M (X i) hM.le) 3) (hw i))
      · norm_num
    have hfun : (fun i => Y i - ∑ j, w j * Y j) = (fun i => Y i + (-(∑ j, w j * Y j))) := by ext i; ring
    rw [hfun]
    have htr := weighted_l3_triangle w Y (fun _ => -(∑ j, w j * Y j)) hw
    have hc : norm3 (fun _ => -(∑ j, w j * Y j)) = |∑ j, w j * Y j| := by
      rw [hconst_n3, abs_neg]
    have h1 : norm3 (fun i => Y i + -(∑ j, w j * Y j)) ≤ norm3 Y + norm3 (fun _ => -(∑ j, w j * Y j)) := htr
    have h2 := hmean_le Y
    have h3 := hX_n3 X hX6
    linarith
  -- Telescope 3-product into 3 terms and apply 3-factor Hölder!
  let Yt1 : ι → ℝ := fun i => clipM M (X1 i) - ∑ j, w j * clipM M (X1 j)
  let Yt2 : ι → ℝ := fun i => clipM M (X2 i) - ∑ j, w j * clipM M (X2 j)
  let Yt3 : ι → ℝ := fun i => clipM M (X3 i) - ∑ j, w j * clipM M (X3 j)
  have htele :
      (∑ i, w i * X1 i * X2 i * X3 i) - (∑ i, w i * Yt1 i * Yt2 i * Yt3 i) =
      (∑ i, w i * (X1 i - Yt1 i) * X2 i * X3 i) +
      (∑ i, w i * Yt1 i * (X2 i - Yt2 i) * X3 i) +
      (∑ i, w i * Yt1 i * Yt2 i * (X3 i - Yt3 i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [htele]
  have hn3_nn : ∀ f, 0 ≤ norm3 f := fun f =>
    Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) 3))) _
  have hKprod : K6 ^ ((1 : ℝ) / 3) * K6 ^ ((1 : ℝ) / 6) * K6 ^ ((1 : ℝ) / 6) = K6 ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add' hK6 (by norm_num), ← Real.rpow_add' hK6 (by norm_num)]
    norm_num
  have ht1 : |∑ i, w i * (X1 i - Yt1 i) * X2 i * X3 i| ≤ 2 * K6 ^ ((2 : ℝ) / 3) / M := by
    calc |∑ i, w i * (X1 i - Yt1 i) * X2 i * X3 i|
        ≤ norm3 (fun i => X1 i - Yt1 i) * norm3 X2 * norm3 X3 := weighted_holder3 w _ _ _ hw
      _ ≤ (2 * K6 ^ ((1 : ℝ) / 3) / M) * K6 ^ ((1 : ℝ) / 6) * K6 ^ ((1 : ℝ) / 6) :=
          mul_le_mul (mul_le_mul (hdiff_n3 X1 h10 h16) (hX_n3 X2 h26) (hn3_nn _) (by positivity))
                     (hX_n3 X3 h36) (hn3_nn _) (by positivity)
      _ = 2 * (K6 ^ ((1 : ℝ) / 3) * K6 ^ ((1 : ℝ) / 6) * K6 ^ ((1 : ℝ) / 6)) / M := by ring
      _ = 2 * K6 ^ ((2 : ℝ) / 3) / M := by rw [hKprod]
  have ht2 : |∑ i, w i * Yt1 i * (X2 i - Yt2 i) * X3 i| ≤ 4 * K6 ^ ((2 : ℝ) / 3) / M := by
    calc |∑ i, w i * Yt1 i * (X2 i - Yt2 i) * X3 i|
        ≤ norm3 Yt1 * norm3 (fun i => X2 i - Yt2 i) * norm3 X3 := weighted_holder3 w _ _ _ hw
      _ ≤ (2 * K6 ^ ((1 : ℝ) / 6)) * (2 * K6 ^ ((1 : ℝ) / 3) / M) * K6 ^ ((1 : ℝ) / 6) :=
          mul_le_mul (mul_le_mul (hYt_n3 X1 h16) (hdiff_n3 X2 h20 h26) (hn3_nn _) (by positivity))
                     (hX_n3 X3 h36) (hn3_nn _) (by positivity)
      _ = 4 * (K6 ^ ((1 : ℝ) / 3) * K6 ^ ((1 : ℝ) / 6) * K6 ^ ((1 : ℝ) / 6)) / M := by ring
      _ = 4 * K6 ^ ((2 : ℝ) / 3) / M := by rw [hKprod]
  have ht3 : |∑ i, w i * Yt1 i * Yt2 i * (X3 i - Yt3 i)| ≤ 8 * K6 ^ ((2 : ℝ) / 3) / M := by
    calc |∑ i, w i * Yt1 i * Yt2 i * (X3 i - Yt3 i)|
        ≤ norm3 Yt1 * norm3 Yt2 * norm3 (fun i => X3 i - Yt3 i) := weighted_holder3 w _ _ _ hw
      _ ≤ (2 * K6 ^ ((1 : ℝ) / 6)) * (2 * K6 ^ ((1 : ℝ) / 6)) * (2 * K6 ^ ((1 : ℝ) / 3) / M) :=
          mul_le_mul (mul_le_mul (hYt_n3 X1 h16) (hYt_n3 X2 h26) (hn3_nn _) (by positivity))
                     (hdiff_n3 X3 h30 h36) (hn3_nn _) (by positivity)
      _ = 8 * (K6 ^ ((1 : ℝ) / 3) * K6 ^ ((1 : ℝ) / 6) * K6 ^ ((1 : ℝ) / 6)) / M := by ring
      _ = 8 * K6 ^ ((2 : ℝ) / 3) / M := by rw [hKprod]
  calc |(∑ i, w i * (X1 i - Yt1 i) * X2 i * X3 i) +
        (∑ i, w i * Yt1 i * (X2 i - Yt2 i) * X3 i) +
        (∑ i, w i * Yt1 i * Yt2 i * (X3 i - Yt3 i))|
      ≤ |(∑ i, w i * (X1 i - Yt1 i) * X2 i * X3 i) +
          (∑ i, w i * Yt1 i * (X2 i - Yt2 i) * X3 i)| +
        |∑ i, w i * Yt1 i * Yt2 i * (X3 i - Yt3 i)| := abs_add_le _ _
    _ ≤ |∑ i, w i * (X1 i - Yt1 i) * X2 i * X3 i| +
        |∑ i, w i * Yt1 i * (X2 i - Yt2 i) * X3 i| +
        |∑ i, w i * Yt1 i * Yt2 i * (X3 i - Yt3 i)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * K6 ^ ((2 : ℝ) / 3) / M + 4 * K6 ^ ((2 : ℝ) / 3) / M + 8 * K6 ^ ((2 : ℝ) / 3) / M := by linarith
    _ = 14 * K6 ^ ((2 : ℝ) / 3) / M := by ring


/-! ============================================================================
    PART II — ROUTE B WAVE 13 (8 Theorems, WITH `Patch B13-4`)
    ============================================================================ -/

/-- Barta trial function `φ_a(θ) = sin θ * exp(a cos θ)` on `Sⁿ`. -/
def bartaPhi (a θ : ℝ) : ℝ := Real.sin θ * Real.exp (a * Real.cos θ)

private lemma hasDerivAt_bartaPhi (a θ : ℝ) :
    HasDerivAt (bartaPhi a)
      ((Real.cos θ - a * (Real.sin θ) ^ 2) * Real.exp (a * Real.cos θ)) θ := by
  unfold bartaPhi
  have h1 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have h2 : HasDerivAt (fun t => Real.exp (a * Real.cos t))
      (Real.exp (a * Real.cos θ) * (a * (-Real.sin θ))) θ := by
    have hc : HasDerivAt (fun t => a * Real.cos t) (a * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul a
    exact hc.exp
  convert h1.mul h2 using 1
  ring

private lemma hasDerivAt_bartaPhi_deriv (a θ : ℝ) :
    HasDerivAt (fun t => (Real.cos t - a * (Real.sin t) ^ 2) * Real.exp (a * Real.cos t))
      ((-Real.sin θ - 2 * a * Real.sin θ * Real.cos θ -
        a * Real.sin θ * (Real.cos θ - a * (Real.sin θ) ^ 2)) * Real.exp (a * Real.cos θ)) θ := by
  have h1 : HasDerivAt (fun t => Real.cos t - a * (Real.sin t) ^ 2)
      (-Real.sin θ - a * (2 * Real.sin θ * Real.cos θ)) θ := by
    have hsin2 : HasDerivAt (fun t => (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      have := (Real.hasDerivAt_sin θ).pow 2
      simpa [mul_comm, mul_assoc] using this
    exact (Real.hasDerivAt_cos θ).sub (hsin2.const_mul a)
  have h2 : HasDerivAt (fun t => Real.exp (a * Real.cos t))
      (Real.exp (a * Real.cos θ) * (a * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul a).exp
  convert h1.mul h2 using 1
  ring

/-- **Theorem 6 (`barta_sn_l1_identity`, Route B Wave 13 Theorem W13-1):**
    Exact `ℓ = 1` Barta differential quotient on `Sⁿ` for `φ_a(θ) = sin θ * exp(a cos θ)`
    and exact positivity `n + ((n + 1)/(n + 2)²) r² sin²θ ≥ n` at `a = -r / (n + 2)`! -/
theorem routeB_barta_sn_l1_identity (n r θ : ℝ) (hn : 0 ≤ n) (hsin : Real.sin θ ≠ 0) :
    let a : ℝ := -r / (n + 2)
    let φ := bartaPhi a θ
    let φ' := (Real.cos θ - a * (Real.sin θ) ^ 2) * Real.exp (a * Real.cos θ)
    let φ'' := (-Real.sin θ - 2 * a * Real.sin θ * Real.cos θ -
      a * Real.sin θ * (Real.cos θ - a * (Real.sin θ) ^ 2)) * Real.exp (a * Real.cos θ)
    ((-φ'' - ((n - 1) * (Real.cos θ / Real.sin θ) - r * Real.sin θ) * φ' +
      ((n - 1) / (Real.sin θ) ^ 2) * φ) / φ =
      n + (r + (n + 2) * a) * Real.cos θ - a * (a + r) * (Real.sin θ) ^ 2) ∧
    (n + (r + (n + 2) * a) * Real.cos θ - a * (a + r) * (Real.sin θ) ^ 2 =
      n + (n + 1) / (n + 2) ^ 2 * r ^ 2 * (Real.sin θ) ^ 2) ∧
    (n ≤ n + (n + 1) / (n + 2) ^ 2 * r ^ 2 * (Real.sin θ) ^ 2) := by
  intro a φ φ' φ''
  have hn2 : n + 2 ≠ 0 := by linarith
  have hexp : Real.exp (a * Real.cos θ) ≠ 0 := (Real.exp_pos _).ne'
  have hφ_ne : φ ≠ 0 := mul_ne_zero hsin hexp
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · dsimp [φ, φ', φ'', bartaPhi]
    field_simp [hsin, hexp]
    nlinarith [hsc]
  · dsimp [a]
    field_simp [hn2]
    ring
  · have : 0 ≤ (n + 1) / (n + 2) ^ 2 * r ^ 2 * (Real.sin θ) ^ 2 := by positivity
    linarith

/-- **Theorem 7 (`barta_sn_l0_susy_identity`, Route B Wave 13 Theorem W13-1):**
    Exact `ℓ = 0` SUSY-intertwined Barta differential quotient on `Sⁿ` (`+ r cos θ` shift)
    and exact positivity `n + (2n/(n + 2)²) r² sin²θ ≥ n` at `a = -2r / (n + 2)`! -/
theorem routeB_barta_sn_l0_susy_identity (n r θ : ℝ) (hn : 0 ≤ n) (hsin : Real.sin θ ≠ 0) :
    let a : ℝ := -2 * r / (n + 2)
    let φ := bartaPhi a θ
    let φ' := (Real.cos θ - a * (Real.sin θ) ^ 2) * Real.exp (a * Real.cos θ)
    let φ'' := (-Real.sin θ - 2 * a * Real.sin θ * Real.cos θ -
      a * Real.sin θ * (Real.cos θ - a * (Real.sin θ) ^ 2)) * Real.exp (a * Real.cos θ)
    ((-φ'' - ((n - 1) * (Real.cos θ / Real.sin θ) - r * Real.sin θ) * φ' +
      ((n - 1) / (Real.sin θ) ^ 2 + r * Real.cos θ) * φ) / φ =
      n + (2 * r + (n + 2) * a) * Real.cos θ - a * (a + r) * (Real.sin θ) ^ 2) ∧
    (n + (2 * r + (n + 2) * a) * Real.cos θ - a * (a + r) * (Real.sin θ) ^ 2 =
      n + 2 * n / (n + 2) ^ 2 * r ^ 2 * (Real.sin θ) ^ 2) ∧
    (n ≤ n + 2 * n / (n + 2) ^ 2 * r ^ 2 * (Real.sin θ) ^ 2) := by
  intro a φ φ' φ''
  have hn2 : n + 2 ≠ 0 := by linarith
  have hexp : Real.exp (a * Real.cos θ) ≠ 0 := (Real.exp_pos _).ne'
  have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · dsimp [φ, φ', φ'', bartaPhi]
    field_simp [hsin, hexp]
    nlinarith [hsc]
  · dsimp [a]
    field_simp [hn2]
    ring
  · have : 0 ≤ 2 * n / (n + 2) ^ 2 * r ^ 2 * (Real.sin θ) ^ 2 := by positivity
    linarith

/-- Singularity-free Bessel power series `f_m(x) = ∑_{k=0}^∞ x^k / (k! (k + m)!)`. -/
noncomputable def besselFm (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

private lemma summable_besselFm (m : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => x ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) := by
  have hexp : Summable (fun k : ℕ => |x| ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |x|
  refine Summable.of_norm_bounded hexp (fun k => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul]
  have hka : |(k.factorial : ℝ)| = k.factorial := abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hkma : |((k + m).factorial : ℝ)| = (k + m).factorial :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (k + m)))
  rw [hka, hkma]
  have hge1 : (1 : ℝ) ≤ ((k + m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + m)
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_div_iff₀ (mul_pos hkf (by linarith)) hkf]
  have hfac : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((k + m).factorial : ℝ) := by nlinarith
  exact mul_le_mul_of_nonneg_left hfac (pow_nonneg (abs_nonneg x) k)

/-- **Theorem 8 (`bessel_series_f1_f2_f3_identity`, Route B Wave 13 Theorem W13-3):**
    1. Exact termwise factorial identity `1/((k+1)!(k+2)!) - 2/((k+1)!(k+3)!) = 1/(k!(k+3)!)`.
    2. Exact convergent `tsum` identity `f₁(x) - 2 f₂(x) = x f₃(x)` for ALL `x ∈ ℝ`.
    3. Exact singularity-free derivative identity `4p + 4x p² - 1 = x (f₂² - f₁ f₃) / f₁²`
       for `p = f₂ / (2 f₁)`! -/
theorem routeB_bessel_series_f1_f2_f3_identity :
    (∀ k : ℕ,
      (1 : ℝ) / (((k + 1).factorial : ℝ) * ((k + 2).factorial : ℝ)) -
      2 / (((k + 1).factorial : ℝ) * ((k + 3).factorial : ℝ)) =
      1 / ((k.factorial : ℝ) * ((k + 3).factorial : ℝ))) ∧
    (∀ x : ℝ, besselFm 1 x - 2 * besselFm 2 x = x * besselFm 3 x) ∧
    (∀ x f1 f2 f3 : ℝ, f1 ≠ 0 → f1 - 2 * f2 = x * f3 →
      let p := f2 / (2 * f1)
      4 * p + 4 * x * p ^ 2 - 1 = x * (f2 ^ 2 - f1 * f3) / f1 ^ 2) := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / (((k + 1).factorial : ℝ) * ((k + 2).factorial : ℝ)) -
      2 / (((k + 1).factorial : ℝ) * ((k + 3).factorial : ℝ)) =
      1 / ((k.factorial : ℝ) * ((k + 3).factorial : ℝ)) := by
    intro k
    have hfk : ((k.factorial : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    have hfk1 : (((k + 1).factorial : ℝ)) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfk2 : (((k + 2).factorial : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))).ne'
    have hfk3 : (((k + 3).factorial : ℝ)) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
      rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hfk1, hfk3]
    have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk3ne : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hfk, hfk2, hk1ne, hk3ne]
    ring
  refine ⟨hterm, ?_, ?_⟩
  · intro x
    unfold besselFm
    have hs1 := summable_besselFm 1 x
    have hs2 := summable_besselFm 2 x
    have hs3 := summable_besselFm 3 x
    rw [← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left 2)]
    rw [(hs1.sub (hs2.mul_left 2)).tsum_eq_zero_add]
    have h0 : x ^ 0 / (((0 : ℕ).factorial : ℝ) * (((0 + 1 : ℕ).factorial : ℝ))) -
        2 * (x ^ 0 / (((0 : ℕ).factorial : ℝ) * (((0 + 2 : ℕ).factorial : ℝ)))) = 0 := by
      norm_num [Nat.factorial]
    rw [h0, zero_add, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    have ht := hterm k
    calc x ^ (k + 1) / (((k + 1).factorial : ℝ) * ((k + 1 + 1).factorial : ℝ)) -
          2 * (x ^ (k + 1) / (((k + 1).factorial : ℝ) * ((k + 1 + 2).factorial : ℝ)))
        = x ^ (k + 1) * (1 / (((k + 1).factorial : ℝ) * ((k + 2).factorial : ℝ)) -
          2 / (((k + 1).factorial : ℝ) * ((k + 3).factorial : ℝ))) := by
          have : k + 1 + 1 = k + 2 := by omega
          have : k + 1 + 2 = k + 3 := by omega
          simp only [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega]
          ring
      _ = x ^ (k + 1) * (1 / ((k.factorial : ℝ) * ((k + 3).factorial : ℝ))) := by rw [ht]
      _ = x * (x ^ k / ((k.factorial : ℝ) * ((k + 3).factorial : ℝ))) := by
          rw [pow_succ']; ring
  · intro x f1 f2 f3 hf1 hrel p
    dsimp [p]
    field_simp [hf1]
    have hf1_eq : f1 = 2 * f2 + x * f3 := by linarith
    rw [hf1_eq]
    ring

/-- Exact `8 × 8` Laplacian of `K_{2,2,2,2}` (`a ∼ b` iff `a / 2 ≠ b / 2`). -/
def matL8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun a b =>
    if a = b then 6
    else if a.val / 2 = b.val / 2 then 0
    else -1

/-- Exact `8 × 8` opposite-pair `2 × 2`-block matrix `P_opp` (`(P_opp)_{ab} = 1` iff `a / 2 = b / 2`,
    including the diagonal `a = b`, so `P_opp² = 2 P_opp` with eigenvalues `0` and `2`). -/
def matPopp : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun a b => if a.val / 2 = b.val / 2 then 1 else 0

/-- Exact `8 × 8` all-ones matrix `J₈`. -/
def matJ8 : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun _ _ => 1

/-- Exact closed-form rational Moore–Penrose pseudoinverse `L₈⁺ = (1/6) I - (1/48) P_opp - (1/64) J₈`. -/
def matL8Pinv : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 6 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 48 : ℝ) • matPopp - (1 / 64 : ℝ) • matJ8

/-- **Theorem 9 (`L8_pinv_exact_rational`, Route B Wave 13 Theorem W13-2):**
    1. Exact `8 × 8` rational matrix identities `L₈ L₈⁺ = I₈ - (1/8) J₈ = L₈⁺ L₈` and `L₈⁺ L₈ L₈⁺ = L₈⁺`.
    2. Exact effective resistance `R_eff(0, 2) = 7 / 24`.
    3. Exact spectral bracket on `1^⊥`: `(1/8) ‖x‖² ≤ xᵀ L₈⁺ x ≤ (1/6) ‖x‖²` (certifying `λ₁^pair ≥ (3/8) λ₁^{Gl,inv}`). -/
theorem routeB_L8_pinv_exact_rational :
    (matL8 * matL8Pinv = (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 8 : ℝ) • matJ8) ∧
    (matL8Pinv * matL8 = (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 8 : ℝ) • matJ8) ∧
    (matL8Pinv * matL8 * matL8Pinv = matL8Pinv) ∧
    (matL8Pinv 0 0 + matL8Pinv 2 2 - 2 * matL8Pinv 0 2 = 7 / 24) ∧
    (∀ x : Fin 8 → ℝ, (∑ i, x i = 0) →
      (1 / 8 : ℝ) * ∑ i, (x i) ^ 2 ≤ ∑ i, x i * (matL8Pinv.mulVec x i) ∧
      ∑ i, x i * (matL8Pinv.mulVec x i) ≤ (1 / 6 : ℝ) * ∑ i, (x i) ^ 2) := by
  have hL8_sym : matL8.transpose = matL8 := by
    ext i j
    simp only [Matrix.transpose_apply, matL8, Matrix.of_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, eq_comm]
  have hPinv_sym : matL8Pinv.transpose = matL8Pinv := by
    ext i j
    simp only [Matrix.transpose_apply, matL8Pinv, matPopp, matJ8, Matrix.sub_apply,
               Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, eq_comm]
  have hJ8_sym : matJ8.transpose = matJ8 := by
    ext i j; simp [matJ8]
  have h1 : matL8 * matL8Pinv = (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 8 : ℝ) • matJ8 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matL8, matL8Pinv, matPopp, matJ8, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
  have h2 : matL8Pinv * matL8 = (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 8 : ℝ) • matJ8 := by
    have ht := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        hL8_sym, hPinv_sym, hJ8_sym] at ht
    exact ht
  have hJ_pinv : matJ8 * matL8Pinv = 0 := by
    ext i j
    have hcol : ∑ k : Fin 8, matL8Pinv k j = 0 := by
      fin_cases j <;> simp [matL8Pinv, matPopp, matJ8, Fin.sum_univ_eight] <;> norm_num
    simpa [Matrix.mul_apply, matJ8] using hcol
  have h3 : matL8Pinv * matL8 * matL8Pinv = matL8Pinv := by
    rw [h2, sub_mul, one_mul, Matrix.smul_mul, hJ_pinv, smul_zero, sub_zero]
  have h4 : matL8Pinv 0 0 + matL8Pinv 2 2 - 2 * matL8Pinv 0 2 = 7 / 24 := by
    simp [matL8Pinv, matPopp, matJ8]; norm_num
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro x hx
  have hquad : ∑ i : Fin 8, x i * (matL8Pinv.mulVec x i) =
      (1 / 6 : ℝ) * ∑ i : Fin 8, (x i) ^ 2 -
      (1 / 48 : ℝ) * ((x 0 + x 1) ^ 2 + (x 2 + x 3) ^ 2 + (x 4 + x 5) ^ 2 + (x 6 + x 7) ^ 2) := by
    simp [Matrix.mulVec, dotProduct, matL8Pinv, matPopp, matJ8, Fin.sum_univ_eight] at hx ⊢
    have hx0 : x 0 = -(x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7) := by linarith
    rw [hx0]
    ring
  rw [hquad]
  have hsum_sq : ∑ i : Fin 8, (x i) ^ 2 =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 +
      (x 4) ^ 2 + (x 5) ^ 2 + (x 6) ^ 2 + (x 7) ^ 2 := by
    simp [Fin.sum_univ_eight]
  rw [hsum_sq]
  constructor
  · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3),
               sq_nonneg (x 4 - x 5), sq_nonneg (x 6 - x 7)]
  · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2 + x 3),
               sq_nonneg (x 4 + x 5), sq_nonneg (x 6 + x 7)]

/-- Exact `7 × 7` adjacency matrix `A₇` of the 7-spoke graph `K_{2,2,2,2} \ {0}`
    (vertex `0` is spoke `1` with degree 6; vertices `1..6` are spokes `2..7` in 3 opposite pairs). -/
def matA7 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    if i = j then 0
    else if i = 0 ∨ j = 0 then 1
    else if (i.val - 1) / 2 = (j.val - 1) / 2 then 0
    else 1

/-- **Theorem 10 (`k2222_rho_A7_exact`, Route B Wave 13 Theorem W13-2):**
    1. Exact Perron eigenvector `v = (√10 - 2, 1, 1, 1, 1, 1, 1) > 0` with `A₇ v = (2 + √10) v`.
    2. Exact Perron–Rayleigh upper bound `wᵀ A₇ w ≤ (2 + √10) ‖w‖²` for ALL `w ∈ ℝ⁷`,
       certifying `ρ(A₇) = 2 + √10`.
    3. Exact 7-spoke Glauber threshold `4 / (2 + √10) = 2(√10 - 2) / 3 ∈ (3/4, 0.7749)`. -/
theorem routeB_k2222_rho_A7_exact :
    let ρ : ℝ := 2 + Real.sqrt 10
    let v : Fin 7 → ℝ := fun i => if i = 0 then Real.sqrt 10 - 2 else 1
    (∀ i, 0 < v i) ∧
    (matA7.mulVec v = ρ • v) ∧
    (ρ ^ 2 - 4 * ρ - 6 = 0) ∧
    (∀ w : Fin 7 → ℝ, ∑ i, w i * (matA7.mulVec w i) ≤ ρ * ∑ i, (w i) ^ 2) ∧
    (4 / ρ = 2 * (Real.sqrt 10 - 2) / 3) ∧
    ((3 / 4 : ℝ) < 4 / ρ ∧ 4 / ρ < 7749 / 10000) := by
  intro ρ v
  have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (3162 / 1000 : ℝ) < Real.sqrt 10 := by
    have h : (3162 / 1000 : ℝ) ^ 2 < 10 := by norm_num
    calc (3162 / 1000 : ℝ) = Real.sqrt ((3162 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 10 := Real.sqrt_lt_sqrt (by positivity) h
  have hsqrt_lt : Real.sqrt 10 < (31623 / 10000 : ℝ) := by
    have h : (10 : ℝ) < (31623 / 10000 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 10 < Real.sqrt ((31623 / 10000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
      _ = 31623 / 10000 := Real.sqrt_sq (by norm_num)
  have hv_pos : ∀ i : Fin 7, 0 < v i := by
    intro i; fin_cases i <;> dsimp [v] <;> linarith
  have heig : matA7.mulVec v = ρ • v := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, matA7, v, ρ, Fin.sum_univ_seven] <;>
      nlinarith [hsq10]
  have hquad_rho : ρ ^ 2 - 4 * ρ - 6 = 0 := by
    dsimp [ρ]; nlinarith [hsq10]
  have hA7_sym : ∀ i j : Fin 7, matA7 i j = matA7 j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matA7]
  have hA7_nn : ∀ i j : Fin 7, 0 ≤ matA7 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matA7]
  have hray : ∀ w : Fin 7 → ℝ, ∑ i, w i * (matA7.mulVec w i) ≤ ρ * ∑ i, (w i) ^ 2 := by
    intro w
    have h1 : ∑ i : Fin 7, w i * (matA7.mulVec w i) =
        ∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * w i * w j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : ∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * w i * w j ≤
        ∑ i : Fin 7, ∑ j : Fin 7,
          matA7 i j * ((v j / (2 * v i)) * (w i) ^ 2 + (v i / (2 * v j)) * (w j) ^ 2) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have hvi := hv_pos i
      have hvj := hv_pos j
      have hnn : 0 ≤ (Real.sqrt (v j / v i) * w i - Real.sqrt (v i / v j) * w j) ^ 2 := sq_nonneg _
      have hsq_ij : (Real.sqrt (v j / v i) * w i - Real.sqrt (v i / v j) * w j) ^ 2 =
          (v j / v i) * (w i) ^ 2 + (v i / v j) * (w j) ^ 2 - 2 * w i * w j := by
        have h1sq : (Real.sqrt (v j / v i)) ^ 2 = v j / v i := Real.sq_sqrt (div_nonneg hvj.le hvi.le)
        have h2sq : (Real.sqrt (v i / v j)) ^ 2 = v i / v j := Real.sq_sqrt (div_nonneg hvi.le hvj.le)
        have hprod : Real.sqrt (v j / v i) * Real.sqrt (v i / v j) = 1 := by
          rw [← Real.sqrt_mul (div_nonneg hvj.le hvi.le)]
          have : (v j / v i) * (v i / v j) = 1 := by field_simp [hvi.ne', hvj.ne']
          rw [this, Real.sqrt_one]
        calc (Real.sqrt (v j / v i) * w i - Real.sqrt (v i / v j) * w j) ^ 2
            = (Real.sqrt (v j / v i)) ^ 2 * (w i) ^ 2 + (Real.sqrt (v i / v j)) ^ 2 * (w j) ^ 2 -
              2 * (Real.sqrt (v j / v i) * Real.sqrt (v i / v j)) * w i * w j := by ring
          _ = (v j / v i) * (w i) ^ 2 + (v i / v j) * (w j) ^ 2 - 2 * w i * w j := by
              rw [h1sq, h2sq, hprod]; ring
      have hpoint : w i * w j ≤ (v j / (2 * v i)) * (w i) ^ 2 + (v i / (2 * v j)) * (w j) ^ 2 := by
        have hhalf : (v j / (2 * v i)) * (w i) ^ 2 + (v i / (2 * v j)) * (w j) ^ 2 =
            ((v j / v i) * (w i) ^ 2 + (v i / v j) * (w j) ^ 2) / 2 := by ring
        linarith
      calc matA7 i j * w i * w j = matA7 i j * (w i * w j) := by ring
        _ ≤ matA7 i j * ((v j / (2 * v i)) * (w i) ^ 2 + (v i / (2 * v j)) * (w j) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoint (hA7_nn i j)
    have h3 : ∑ i : Fin 7, ∑ j : Fin 7,
          matA7 i j * ((v j / (2 * v i)) * (w i) ^ 2 + (v i / (2 * v j)) * (w j) ^ 2) =
        ρ * ∑ i : Fin 7, (w i) ^ 2 := by
      have hsplit : ∑ i : Fin 7, ∑ j : Fin 7,
            matA7 i j * ((v j / (2 * v i)) * (w i) ^ 2 + (v i / (2 * v j)) * (w j) ^ 2) =
          (∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * (v j / (2 * v i)) * (w i) ^ 2) +
          (∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * (v i / (2 * v j)) * (w j) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have hswap : ∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * (v i / (2 * v j)) * (w j) ^ 2 =
          ∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * (v j / (2 * v i)) * (w i) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hA7_sym j i]
      have hhalf : ∑ i : Fin 7, ∑ j : Fin 7, matA7 i j * (v j / (2 * v i)) * (w i) ^ 2 =
          (ρ / 2) * ∑ i : Fin 7, (w i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hei : ∑ j : Fin 7, matA7 i j * v j = ρ * v i := by
          have := congr_fun heig i
          simpa [Matrix.mulVec, dotProduct] using this
        have hvi : v i ≠ 0 := (hv_pos i).ne'
        calc ∑ j : Fin 7, matA7 i j * (v j / (2 * v i)) * (w i) ^ 2
            = (∑ j : Fin 7, matA7 i j * v j) * ((w i) ^ 2 / (2 * v i)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = (ρ * v i) * ((w i) ^ 2 / (2 * v i)) := by rw [hei]
          _ = ρ / 2 * (w i) ^ 2 := by field_simp [hvi]
      rw [hsplit, hswap, hhalf]; ring
    linarith
  have hrho_pos : 0 < ρ := by dsimp [ρ]; linarith
  have h4div : 4 / ρ = 2 * (Real.sqrt 10 - 2) / 3 := by
    rw [div_eq_div_iff hrho_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
    dsimp [ρ]; nlinarith [hsq10]
  refine ⟨hv_pos, heig, hquad_rho, hray, h4div, ?_, ?_⟩
  · rw [h4div]; linarith
  · rw [h4div]; linarith

/-- **Theorem 11 (`commutator_quadratic_closure`, Route B Wave 13 Theorem W13-2 Part 3):**
    Exact commutator quadratic closure and `q`-monotonicity:
    if `E² ≤ 6 g² (6 - q + 2 E)` (`g ≥ 0`, `q ∈ [0, 6]`), then
    `q + s - E ≥ q + s - 6 g² - √(36 g⁴ + 6 g²(6 - q)) ≥ s - 6 g² - 6 g √(1 + g²)`,
    with the lower bound strictly nondecreasing in `q ∈ [0, 6]`! -/
theorem routeB_commutator_quadratic_closure (g q s E : ℝ)
    (hg : 0 ≤ g) (hq0 : 0 ≤ q) (hq6 : q ≤ 6)
    (hE : E ^ 2 ≤ 6 * g ^ 2 * (6 - q + 2 * E)) :
    (E ≤ 6 * g ^ 2 + Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q))) ∧
    (q + s - 6 * g ^ 2 - Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q)) ≤ q + s - E) ∧
    (∀ q1 q2 : ℝ, 0 ≤ q1 → q1 ≤ q2 → q2 ≤ 6 →
      q1 - Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q1)) ≤
      q2 - Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q2))) ∧
    (s - 6 * g ^ 2 - 6 * g * Real.sqrt (1 + g ^ 2) ≤
      q + s - 6 * g ^ 2 - Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q))) := by
  have hrad_nn : 0 ≤ 36 * g ^ 4 + 6 * g ^ 2 * (6 - q) := by
    have : 0 ≤ 6 - q := by linarith
    positivity
  have hE_ub : E ≤ 6 * g ^ 2 + Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q)) := by
    have hsq : (E - 6 * g ^ 2) ^ 2 ≤ 36 * g ^ 4 + 6 * g ^ 2 * (6 - q) := by nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hrt
    linarith [le_abs_self (E - 6 * g ^ 2)]
  have hmono : ∀ q1 q2 : ℝ, 0 ≤ q1 → q1 ≤ q2 → q2 ≤ 6 →
      q1 - Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q1)) ≤
      q2 - Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - q2)) := by
    intro q1 q2 _ h12 _
    have hrad : 36 * g ^ 4 + 6 * g ^ 2 * (6 - q2) ≤ 36 * g ^ 4 + 6 * g ^ 2 * (6 - q1) := by
      nlinarith [sq_nonneg g]
    have hrt := Real.sqrt_le_sqrt hrad
    linarith
  have h0eq : Real.sqrt (36 * g ^ 4 + 6 * g ^ 2 * (6 - 0)) = 6 * g * Real.sqrt (1 + g ^ 2) := by
    have hfac : 36 * g ^ 4 + 6 * g ^ 2 * (6 - 0) = (6 * g) ^ 2 * (1 + g ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg (6 * g)), Real.sqrt_sq (by linarith)]
  refine ⟨hE_ub, by linarith, hmono, ?_⟩
  have hm0 := hmono 0 q le_rfl hq0 hq6
  rw [h0eq] at hm0
  linarith

/-- Explicit corner-spoke test vector `v = (1, 0, -1/6, -1/6, -1/6, -1/6, -1/6, -1/6)`. -/
def vCancel : Fin 8 → ℝ :=
  fun i => if i = 0 then 1 else if i = 1 then 0 else -(1 / 6 : ℝ)

/-- Standard basis vector `e₀` on `Fin 8`. -/
def e0Vec : Fin 8 → ℝ := fun i => if i = 0 then 1 else 0

/-- **Theorem 12 (`w_cancel_rayleigh_sqrt3_and_sqrt6`, Route B W13 Thm W13-4 + Red-Team `Patch B13-4`):**
    1. Exact algebraic identities `L₈ e₀ = 6 v`, `∑ v = 0`, and `vᵀ L₈⁺ v = 1/6`.
    2. Original Haar-`S³` Rayleigh slope: `(√6 / 4) / √((1/6) · (3/4)) = √3`.
    3. **Red-Team `Patch B13-4` upgrade** (equatorial-`S²` imaginary-mode slope):
       `(√6 / 3) / √((1/6) · (2/3)) = √6` and `√3 < √6`! -/
theorem routeB_w_cancel_rayleigh_sqrt3_and_sqrt6 :
    (matL8.mulVec e0Vec = (6 : ℝ) • vCancel) ∧
    (∑ i : Fin 8, vCancel i = 0) ∧
    (∑ i : Fin 8, vCancel i * (matL8Pinv.mulVec vCancel i) = 1 / 6) ∧
    ((Real.sqrt 6 / 4) / Real.sqrt ((1 / 6 : ℝ) * (3 / 4)) = Real.sqrt 3) ∧
    ((Real.sqrt 6 / 3) / Real.sqrt ((1 / 6 : ℝ) * (2 / 3)) = Real.sqrt 6) ∧
    (Real.sqrt 3 < Real.sqrt 6) := by
  have h1 : matL8.mulVec e0Vec = (6 : ℝ) • vCancel := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, matL8, e0Vec, vCancel]
  have h2 : ∑ i : Fin 8, vCancel i = 0 := by
    simp [vCancel, Fin.sum_univ_eight]; norm_num
  have h3 : ∑ i : Fin 8, vCancel i * (matL8Pinv.mulVec vCancel i) = 1 / 6 := by
    simp [Matrix.mulVec, dotProduct, matL8Pinv, matPopp, matJ8, vCancel, Fin.sum_univ_eight]
    norm_num
  have h4 : (Real.sqrt 6 / 4) / Real.sqrt ((1 / 6 : ℝ) * (3 / 4)) = Real.sqrt 3 := by
    have hden_pos : 0 < Real.sqrt ((1 / 6 : ℝ) * (3 / 4)) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_iff hden_pos.ne']
    have hnnL : 0 ≤ Real.sqrt 6 / 4 := by positivity
    have hnnR : 0 ≤ Real.sqrt 3 * Real.sqrt ((1 / 6 : ℝ) * (3 / 4)) := by positivity
    rw [← Real.sqrt_sq hnnL, ← Real.sqrt_sq hnnR]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
    norm_num
  have h5 : (Real.sqrt 6 / 3) / Real.sqrt ((1 / 6 : ℝ) * (2 / 3)) = Real.sqrt 6 := by
    have hden : Real.sqrt ((1 / 6 : ℝ) * (2 / 3)) = 1 / 3 := by
      have : (1 / 6 : ℝ) * (2 / 3) = (1 / 3 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hden]; ring
  have h6 : Real.sqrt 3 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Theorem 13 (`axial_gauge_gap_two_sevenths`, Route B Wave 13 Theorem W13-2):**
    10-line 4D axial-gauge gap threshold `1 - (b/4) · 14 > 0 ↔ b < 2/7`,
    contrasted with KT-1 4D `U(1)` (`1 - (b/2) · 14 > 0 ↔ b < 1/7`, strictly half). -/
theorem routeB_axial_gauge_gap_two_sevenths (b : ℝ) :
    (0 < 1 - (b / 4) * 14 ↔ b < 2 / 7) ∧
    (0 < 1 - (b / 2) * 14 ↔ b < 1 / 7) ∧
    ((1 / 7 : ℝ) < 2 / 7) := by
  refine ⟨?_, ?_, by norm_num⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith


/-! ============================================================================
    PART III — ROUTE D WAVE 13 (5 Theorems, WITH `Patch D13-2`)
    ============================================================================ -/

/-- 3D `ℤ₂³` Kato secular function `f(λ) = 1/λ - 4 - 3/(4-λ) - 3/(8-λ) - 1/(12-λ)`. -/
def katoSecular (lam : ℝ) : ℝ :=
  1 / lam - 4 - 3 / (4 - lam) - 3 / (8 - lam) - 1 / (12 - lam)

/-- **Theorem 14 (`Core D13-1`, Route D Wave 13 Theorem W13-1A):**
    1. Universal 1-line parallelogram lower bound in ANY real inner product space:
       `‖b - a‖² + a_p ‖b + a‖² ≥ 2(‖a‖² + ‖b‖²)` for all `a_p ≥ 1`.
    2. `katoSecular` is strictly decreasing on `(0, 4)` with a UNIQUE root `λ_D^line ∈ (0, 4)`,
       explicitly bracketed in `(0.190249, 0.190250)`! -/
theorem routeD_coreD13_1_parallelogram_and_secular_root :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a_p : ℝ) (a b : E),
      1 ≤ a_p → 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖b - a‖ ^ 2 + a_p * ‖b + a‖ ^ 2) ∧
    StrictAntiOn katoSecular (Set.Ioo (0 : ℝ) 4) ∧
    (∃! lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 4 ∧ katoSecular lam = 0) ∧
    (∀ lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 4 → katoSecular lam = 0 →
      (190249 / 1000000 : ℝ) < lam ∧ lam < 190250 / 1000000) := by
  have hanti : StrictAntiOn katoSecular (Set.Ioo (0 : ℝ) 4) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ioo] at hx hy
    unfold katoSecular
    have h1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx.1 hxy
    have h2 : 3 / (4 - x) < 3 / (4 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h3 : 3 / (8 - x) < 3 / (8 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h4 : 1 / (12 - x) < 1 / (12 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hlo : 0 < katoSecular (190249 / 1000000) := by
    unfold katoSecular; norm_num
  have hhi : katoSecular (190250 / 1000000) < 0 := by
    unfold katoSecular; norm_num
  have hcont : ContinuousOn katoSecular (Set.Icc (190249 / 1000000 : ℝ) (190250 / 1000000)) := by
    unfold katoSecular
    have hne0 : ∀ x ∈ Set.Icc (190249 / 1000000 : ℝ) (190250 / 1000000), x ≠ 0 := by
      intro x hx; linarith [hx.1]
    have hne4 : ∀ x ∈ Set.Icc (190249 / 1000000 : ℝ) (190250 / 1000000), 4 - x ≠ 0 := by
      intro x hx; linarith [hx.2]
    have hne8 : ∀ x ∈ Set.Icc (190249 / 1000000 : ℝ) (190250 / 1000000), 8 - x ≠ 0 := by
      intro x hx; linarith [hx.2]
    have hne12 : ∀ x ∈ Set.Icc (190249 / 1000000 : ℝ) (190250 / 1000000), 12 - x ≠ 0 := by
      intro x hx; linarith [hx.2]
    exact ((((continuousOn_const.div continuousOn_id hne0).sub continuousOn_const).sub
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne4)).sub
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne8)).sub
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne12)
  have hex : ∃ lam ∈ Set.Icc (190249 / 1000000 : ℝ) (190250 / 1000000), katoSecular lam = 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (katoSecular (190250 / 1000000)) (katoSecular (190249 / 1000000)) :=
      ⟨hhi.le, hlo.le⟩
    exact intermediate_value_Icc' (by norm_num) hcont h0mem
  rcases hex with ⟨lam0, hlam0_mem, hlam0_eq⟩
  have hlam0_ioo : lam0 ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hlam0_mem.1], by linarith [hlam0_mem.2]⟩
  have huniq : ∃! lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 4 ∧ katoSecular lam = 0 := by
    refine ⟨lam0, ⟨hlam0_ioo, hlam0_eq⟩, ?_⟩
    intro lam ⟨hlam_ioo, hlam_eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti hlam_ioo hlam0_ioo hlt; linarith
    · have := hanti hlam0_ioo hlam_ioo hgt; linarith
  refine ⟨?_, hanti, huniq, ?_⟩
  · intro E _ _ a_p a b hap
    have h1 := norm_sub_sq_real b a
    have h2 := norm_add_sq_real b a
    nlinarith [sq_nonneg ‖b + a‖]
  intro lam hlam_ioo hlam_eq
  have hlo_mem : (190249 / 1000000 : ℝ) ∈ Set.Ioo (0 : ℝ) 4 := by norm_num
  have hhi_mem : (190250 / 1000000 : ℝ) ∈ Set.Ioo (0 : ℝ) 4 := by norm_num
  constructor
  · by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hanti hlam_ioo hlo_mem hlt; linarith
  · by_contra hge; push_neg at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have := hanti hhi_mem hlam_ioo hgt; linarith

/-- **Theorem 15 (`Core D13-2`, Route D Wave 13 Theorem W13-1A):**
    1. Exact vertex-disjoint `K₄`-clique Schur operator-norm bound: any zero-diagonal `4 × 4`
       real matrix `B` with `|B i j| ≤ 2√(2δ)` obeys `‖B y‖₂² ≤ (6√(2δ))² ‖y‖₂²`.
    2. Exact Lorenz-subspace Weitzenböck positivity thresholds for ALL `λ ≥ 0.190249`:
       - Full nonlinear Wilson + straight-pin (`E ≤ 8.34 δ`, `Patch P2` `-7δ`): strictly positive
         for ALL `0 ≤ δ ≤ 2.045 × 10⁻⁴`!
       - Pure `H_sq` (`λ - 6√(2δ)`): strictly positive for ALL `0 ≤ δ ≤ 5.027 × 10⁻⁴`! -/
theorem routeD_coreD13_2_k4_clique_and_lorenz_threshold :
    (∀ (B : Matrix (Fin 4) (Fin 4) ℝ) (δ : ℝ) (y : Fin 4 → ℝ),
      0 ≤ δ → (∀ i, B i i = 0) → (∀ i j, |B i j| ≤ 2 * Real.sqrt (2 * δ)) →
      ∑ i : Fin 4, (B.mulVec y i) ^ 2 ≤ (6 * Real.sqrt (2 * δ)) ^ 2 * ∑ j : Fin 4, (y j) ^ 2) ∧
    (∀ lam δ : ℝ, (190249 / 1000000 : ℝ) ≤ lam → 0 ≤ δ → δ ≤ 2045 / 10000000 →
      0 < lam - (6 * Real.sqrt 2 + Real.sqrt ((8 / 3 : ℝ) * (834 / 100))) * Real.sqrt δ - 7 * δ) ∧
    (∀ lam δ : ℝ, (190249 / 1000000 : ℝ) ≤ lam → 0 ≤ δ → δ ≤ 5027 / 10000000 →
      0 < lam - 6 * Real.sqrt (2 * δ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B δ y hδ hdiag hoff
    set M : ℝ := 2 * Real.sqrt (2 * δ)
    have hM_nn : 0 ≤ M := by positivity
    have hrow : ∀ i : Fin 4, (B.mulVec y i) ^ 2 ≤ 3 * M ^ 2 * ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by
      intro i
      have hmul : B.mulVec y i = ∑ j ∈ Finset.univ.erase i, B i j * y j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ (fun j => B i j * y j) (Finset.mem_univ i),
            hdiag i, zero_mul, zero_add]
      rw [hmul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ.erase i)
        (f := fun j => B i j) (g := fun j => y j)
      have hBsq : ∑ j ∈ Finset.univ.erase i, (B i j) ^ 2 ≤ 3 * M ^ 2 := by
        calc ∑ j ∈ Finset.univ.erase i, (B i j) ^ 2
            ≤ ∑ _j ∈ Finset.univ.erase i, M ^ 2 := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have h := hoff i j
              nlinarith [sq_abs (B i j), abs_nonneg (B i j)]
          _ = ((Finset.univ.erase i).card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 3 * M ^ 2 := by
              have hc : (Finset.univ.erase i).card = 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              rw [hc]; norm_num
      have hy_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right hBsq hy_nn)
    have hsum_er : ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 = 3 * ∑ j : Fin 4, (y j) ^ 2 := by
      have h1 : ∀ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 = (∑ j : Fin 4, (y j) ^ 2) - (y i) ^ 2 := by
        intro i
        have := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => (y j) ^ 2) (Finset.mem_univ i)
        linarith
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc ∑ i : Fin 4, (B.mulVec y i) ^ 2
        ≤ ∑ i : Fin 4, 3 * M ^ 2 * ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := Finset.sum_le_sum (fun i _ => hrow i)
      _ = 3 * M ^ 2 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by rw [← Finset.mul_sum]
      _ = 3 * M ^ 2 * (3 * ∑ j : Fin 4, (y j) ^ 2) := by rw [hsum_er]
      _ = (6 * Real.sqrt (2 * δ)) ^ 2 * ∑ j : Fin 4, (y j) ^ 2 := by dsimp [M]; ring
  · intro lam δ hlam hδ0 hδ1
    have hsq2 : Real.sqrt 2 < 141422 / 100000 := by
      calc Real.sqrt 2 < Real.sqrt ((141422 / 100000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 141422 / 100000 := Real.sqrt_sq (by norm_num)
    have hsqZ : Real.sqrt ((8 / 3 : ℝ) * (834 / 100)) < 4716 / 1000 := by
      calc Real.sqrt ((8 / 3 : ℝ) * (834 / 100))
          < Real.sqrt ((4716 / 1000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 4716 / 1000 := Real.sqrt_sq (by norm_num)
    have hsqd : Real.sqrt δ ≤ 14301 / 1000000 := by
      calc Real.sqrt δ ≤ Real.sqrt (2045 / 10000000) := Real.sqrt_le_sqrt hδ1
        _ ≤ Real.sqrt ((14301 / 1000000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 14301 / 1000000 := Real.sqrt_sq (by norm_num)
    have hcoef_lt : 6 * Real.sqrt 2 + Real.sqrt ((8 / 3 : ℝ) * (834 / 100)) < 132014 / 10000 := by linarith
    have hprod : (6 * Real.sqrt 2 + Real.sqrt ((8 / 3 : ℝ) * (834 / 100))) * Real.sqrt δ ≤
        (132014 / 10000 : ℝ) * (14301 / 1000000) := by
      have h1 : 0 ≤ 6 * Real.sqrt 2 + Real.sqrt ((8 / 3 : ℝ) * (834 / 100)) := by positivity
      have h2 : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
      nlinarith
    linarith
  · intro lam δ hlam hδ0 hδ1
    have hsq : Real.sqrt (2 * δ) < 317081 / 10000000 := by
      calc Real.sqrt (2 * δ) ≤ Real.sqrt (2 * (5027 / 10000000)) := Real.sqrt_le_sqrt (by linarith)
        _ < Real.sqrt ((317081 / 10000000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 317081 / 10000000 := Real.sqrt_sq (by norm_num)
    linarith

/-- **Theorem 16 (`Core D13-3`, Route D Wave 13 Theorem W13-1B):**
    1. Nonnegative matrix majorization: if `|A i j| ≤ B i j` entrywise, then
       `‖A x‖₂² ≤ ‖B |x|‖₂²` for every vector `x` (so `‖A‖_{2→2} ≤ ‖B‖_{2→2}`).
    2. Real quadratic-form symmetrization: `⟨f, M f⟩ = ⟨f, ((M + Mᵀ)/2) f⟩` identically. -/
theorem routeD_coreD13_3_nonneg_majorization_and_symmetrization :
    (∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
      (∀ i j, |A i j| ≤ B i j) →
      ∑ i : Fin m, (A.mulVec x i) ^ 2 ≤ ∑ i : Fin m, (B.mulVec (fun j => |x j|) i) ^ 2) ∧
    (∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (C : ℝ),
      0 ≤ C → (∀ i j, |A i j| ≤ B i j) →
      (∀ y : Fin n → ℝ, ∑ i : Fin m, (B.mulVec y i) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (y j) ^ 2) →
      ∀ x : Fin n → ℝ, ∑ i : Fin m, (A.mulVec x i) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (x j) ^ 2) ∧
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ),
      ∑ i : Fin n, f i * (M.mulVec f i) =
      ∑ i : Fin n, f i * ((((1 / 2 : ℝ) • (M + M.transpose)).mulVec f) i)) := by
  have hmaj : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
      (∀ i j, |A i j| ≤ B i j) →
      ∑ i : Fin m, (A.mulVec x i) ^ 2 ≤ ∑ i : Fin m, (B.mulVec (fun j => |x j|) i) ^ 2 := by
    intro m n A B x hAB
    refine Finset.sum_le_sum (fun i _ => ?_)
    have habs : |A.mulVec x i| ≤ B.mulVec (fun j => |x j|) i := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ j : Fin n, A i j * x j|
          ≤ ∑ j : Fin n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |A i j| * |x j| := Finset.sum_congr rfl (fun j _ => abs_mul _ _)
        _ ≤ ∑ j : Fin n, B i j * |x j| :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _))
    nlinarith [sq_abs (A.mulVec x i), abs_nonneg (A.mulVec x i)]
  refine ⟨@hmaj, ?_, ?_⟩
  · intro m n A B C _ hAB hB x
    calc ∑ i : Fin m, (A.mulVec x i) ^ 2
        ≤ ∑ i : Fin m, (B.mulVec (fun j => |x j|) i) ^ 2 := hmaj A B x hAB
      _ ≤ C ^ 2 * ∑ j : Fin n, |x j| ^ 2 := hB (fun j => |x j|)
      _ = C ^ 2 * ∑ j : Fin n, (x j) ^ 2 := by simp_rw [sq_abs]
  · intro n M f
    have hL : ∑ i : Fin n, f i * (M.mulVec f i) = ∑ i : Fin n, ∑ j : Fin n, f i * M i j * f j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hT : ∑ i : Fin n, ∑ j : Fin n, f i * M j i * f j = ∑ i : Fin n, ∑ j : Fin n, f i * M i j * f j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hR : ∑ i : Fin n, f i * ((((1 / 2 : ℝ) • (M + M.transpose)).mulVec f) i) =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, f i * M i j * f j) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, f i * M j i * f j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
                 Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hL, hR, hT]; ring

/-- Auxiliary `intervalIntegral` of a step indicator `θ < c` on `[0, 1]` for `c ∈ [0, 1]`. -/
private lemma intervalIntegral_ite_lt_const (c val : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ θ in (0 : ℝ)..1, (if θ < c then val else 0) = c * val := by
  have hne_ae : ∀ᵐ θ : ℝ ∂MeasureTheory.volume, θ ≠ c := by
    rw [MeasureTheory.ae_iff]
    have : {a : ℝ | ¬a ≠ c} = {c} := by ext x; simp
    rw [this]; simp
  have h1 : IntervalIntegrable (fun θ : ℝ => if θ < c then val else 0) MeasureTheory.volume 0 c := by
    refine (intervalIntegrable_const (c := val)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hc0]
    filter_upwards [hne_ae] with θ hθ hmem
    have hlt : θ < c := lt_of_le_of_ne hmem.2 hθ
    simp [hlt]
  have h2 : IntervalIntegrable (fun θ : ℝ => if θ < c then val else 0) MeasureTheory.volume c 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro θ hθ
    rw [Set.uIoc_of_le hc1] at hθ
    have hnot : ¬(θ < c) := not_lt.mpr hθ.1.le
    simp [hnot]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hi1 : ∫ θ in (0 : ℝ)..c, (if θ < c then val else 0) = c * val := by
    have hcongr : ∫ θ in (0 : ℝ)..c, (if θ < c then val else 0) = ∫ _θ in (0 : ℝ)..c, val := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne_ae] with θ hθ hmem
      rw [Set.uIoc_of_le hc0] at hmem
      have hlt : θ < c := lt_of_le_of_ne hmem.2 hθ
      simp [hlt]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hi2 : ∫ θ in c..1, (if θ < c then val else 0) = 0 := by
    have hcongr : ∫ θ in c..1, (if θ < c then val else 0) = ∫ _θ in c..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hmem
      rw [Set.uIoc_of_le hc1] at hmem
      have hnot : ¬(θ < c) := not_lt.mpr hmem.1.le
      simp [hnot]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hi1, hi2, add_zero]

/-- **Theorem 17 (`Core D13-4`, Route D Wave 13 Lemma W13-2.1):**
    1. Genuine `MeasureTheory` `intervalIntegral` Layer-Cake identity:
       `∫₀¹ (if θ < r/r_max then r_max else 0) dθ = r`.
    2. Summed support integral identity:
       `∫₀¹ (∑ p, if θ < r_p/r_max then 1 else 0) dθ = (∑ p, r_p) / r_max`.
    3. Exact convex-combination Layer-Cake lift for ANY convex functional `Λ : (Fin N → ℝ) → ℝ`
       obeying the `{0, r_max}` support bound `Λ w ≤ |supp(w)| · A_arb` (even when `A_arb(b, 0) > 0`!):
       `Λ r ≤ ((∑ p, r_p) / r_max) · A_arb` for EVERY `r ∈ [0, r_max]^N`! -/
theorem routeD_coreD13_4_layer_cake_holder_convexity :
    (∀ r rmax : ℝ, 0 < rmax → 0 ≤ r → r ≤ rmax →
      ∫ θ in (0 : ℝ)..1, (if θ < r / rmax then rmax else 0) = r) ∧
    (∀ {N : ℕ} (r : Fin N → ℝ) (rmax : ℝ), 0 < rmax → (∀ p, 0 ≤ r p ∧ r p ≤ rmax) →
      ∫ θ in (0 : ℝ)..1, (∑ p : Fin N, if θ < r p / rmax then (1 : ℝ) else 0) =
        (∑ p : Fin N, r p) / rmax) ∧
    (∀ {N : ℕ} (Λ : (Fin N → ℝ) → ℝ) (r : Fin N → ℝ) (rmax A_arb : ℝ),
      0 < rmax → ConvexOn ℝ Set.univ Λ →
      (∀ p, 0 ≤ r p ∧ r p ≤ rmax) →
      (∀ w : Fin N → ℝ, (∀ p, w p = 0 ∨ w p = rmax) →
        Λ w ≤ (∑ p : Fin N, if w p = 0 then (0 : ℝ) else 1) * A_arb) →
      Λ r ≤ ((∑ p : Fin N, r p) / rmax) * A_arb) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r rmax hrmax hr0 hr1
    have hc0 : 0 ≤ r / rmax := div_nonneg hr0 hrmax.le
    have hc1 : r / rmax ≤ 1 := (div_le_one hrmax).mpr hr1
    rw [intervalIntegral_ite_lt_const (r / rmax) rmax hc0 hc1, div_mul_cancel₀ _ hrmax.ne']
  · intro N r rmax hrmax hr
    have hint : ∀ p ∈ (Finset.univ : Finset (Fin N)),
        IntervalIntegrable (fun θ : ℝ => if θ < r p / rmax then (1 : ℝ) else 0) MeasureTheory.volume 0 1 := by
      intro p _
      have hc0 : 0 ≤ r p / rmax := div_nonneg (hr p).1 hrmax.le
      have hc1 : r p / rmax ≤ 1 := (div_le_one hrmax).mpr (hr p).2
      have hne_ae : ∀ᵐ θ : ℝ ∂MeasureTheory.volume, θ ≠ r p / rmax := by
        rw [MeasureTheory.ae_iff]
        have : {a : ℝ | ¬a ≠ r p / rmax} = {r p / rmax} := by ext x; simp
        rw [this]; simp
      have h1 : IntervalIntegrable (fun θ : ℝ => if θ < r p / rmax then (1 : ℝ) else 0) MeasureTheory.volume 0 (r p / rmax) := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hc0]
        filter_upwards [hne_ae] with θ hθ hmem
        simp [lt_of_le_of_ne hmem.2 hθ]
      have h2 : IntervalIntegrable (fun θ : ℝ => if θ < r p / rmax then (1 : ℝ) else 0) MeasureTheory.volume (r p / rmax) 1 := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
        intro θ hθ
        rw [Set.uIoc_of_le hc1] at hθ
        simp [not_lt.mpr hθ.1.le]
      exact h1.trans h2
    rw [intervalIntegral.integral_finset_sum hint, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hc0 : 0 ≤ r p / rmax := div_nonneg (hr p).1 hrmax.le
    have hc1 : r p / rmax ≤ 1 := (div_le_one hrmax).mpr (hr p).2
    rw [intervalIntegral_ite_lt_const (r p / rmax) 1 hc0 hc1, mul_one]
  · intro N Λ r rmax A_arb hrmax hconv hr hbin
    -- Exact finite Layer-Cake convex combination over sorted breakpoints in `S ⊆ [0, 1]`!
    let S : Finset ℝ := insert (0 : ℝ) (insert (1 : ℝ) (Finset.univ.image (fun p : Fin N => r p / rmax)))
    have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hcard_ge2 : 2 ≤ S.card := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0S
        · exact h1S
      calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
        _ ≤ S.card := Finset.card_le_card hsub
    set k : ℕ := S.card - 1 with hk_def
    have hk_eq : k + 1 = S.card := by omega
    let e : Fin (k + 1) ≃o S := (S.orderIsoOfFin hk_eq.symm)
    let a : Fin (k + 1) → ℝ := fun i => (e i).val
    have ha_strict : StrictMono a := fun i j hij => e.strictMono hij
    have ha_bounds : ∀ x ∈ S, (0 : ℝ) ≤ x ∧ x ≤ 1 := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | ⟨p, rfl⟩
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
      · exact ⟨div_nonneg (hr p).1 hrmax.le, (div_le_one hrmax).mpr (hr p).2⟩
    have ha0 : a 0 = 0 := by
      have hle0 : 0 ≤ a 0 := (ha_bounds (a 0) (e 0).property).1
      have hge0 : a 0 ≤ 0 := by
        let i0 := e.symm ⟨0, h0S⟩
        have : a 0 ≤ a i0 := ha_strict.monotone (Fin.zero_le i0)
        simpa [a, i0] using this
      linarith
    have ha_last : a (Fin.last k) = 1 := by
      have hle1 : a (Fin.last k) ≤ 1 := (ha_bounds (a (Fin.last k)) (e (Fin.last k)).property).2
      have hge1 : 1 ≤ a (Fin.last k) := by
        let i1 := e.symm ⟨1, h1S⟩
        have : a i1 ≤ a (Fin.last k) := ha_strict.monotone (Fin.le_last i1)
        simpa [a, i1] using this
      linarith
    let wt : Fin k → ℝ := fun j => a j.succ - a j.castSucc
    let v : Fin k → (Fin N → ℝ) := fun j p =>
      if a j.succ ≤ r p / rmax then rmax else 0
    have hwt_nn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ wt j := by
      intro j _
      have hlt : j.castSucc < j.succ := Fin.castSucc_lt_succ
      exact sub_nonneg.mpr (ha_strict hlt).le
    have hstep : ∀ n : ℕ, ∀ (hn : n ≤ k),
        ∑ j : Fin k, (if j.val < n then wt j else 0) = a ⟨n, by omega⟩ - a 0 := by
      intro n
      induction n with
      | zero =>
        intro _; simp
      | succ m ih =>
        intro hm
        have hm_le : m ≤ k := by omega
        have hdiff : ∀ j : Fin k,
            (if j.val < m + 1 then wt j else 0) =
            (if j.val < m then wt j else 0) + (if j.val = m then wt j else 0) := by
          intro j
          by_cases h1 : j.val < m
          · have h2 : j.val < m + 1 := by omega
            have h3 : j.val ≠ m := by omega
            simp [h1, h2, h3]
          · by_cases h2 : j.val = m
            · simp [h2]
            · have h3 : ¬(j.val < m + 1) := by omega
              simp [h1, h2, h3]
        simp_rw [hdiff, Finset.sum_add_distrib]
        rw [ih hm_le]
        let jm : Fin k := ⟨m, by omega⟩
        have hsingle : ∑ j : Fin k, (if j.val = m then wt j else 0) = wt jm := by
          have : ∀ j : Fin k, (if j.val = m then wt j else 0) = (if j = jm then wt j else 0) := by
            intro j; by_cases h : j = jm
            · subst h; simp [jm]
            · have hne : j.val ≠ m := fun hv => h (Fin.ext hv)
              simp [h, hne]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hsingle]
        dsimp [wt, jm]
        ring
    have hwt_sum : ∑ j : Fin k, wt j = 1 := by
      have hall := hstep k le_rfl
      have hcongr : ∑ j : Fin k, (if j.val < k then wt j else 0) = ∑ j : Fin k, wt j := by
        refine Finset.sum_congr rfl (fun j _ => if_pos j.isLt)
      rw [hcongr] at hall
      change ∑ j : Fin k, wt j = a (Fin.last k) - a 0 at hall
      rw [hall, ha_last, ha0]; ring
    have hrep : ∑ j : Fin k, wt j • v j = r := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hpS : r p / rmax ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      let ip : Fin (k + 1) := e.symm ⟨r p / rmax, hpS⟩
      have hip_val : a ip = r p / rmax := by simp [a, ip]
      have hsum_ind : ∑ j : Fin k, wt j * (if a j.succ ≤ a ip then rmax else 0) = a ip * rmax := by
        have hiff : ∀ j : Fin k, (a j.succ ≤ a ip) ↔ (j.val < ip.val) := by
          intro j
          rw [ha_strict.le_iff_le]
          constructor <;> intro h
          · exact Nat.lt_of_succ_le h
          · exact Nat.succ_le_of_lt h
        calc ∑ j : Fin k, wt j * (if a j.succ ≤ a ip then rmax else 0)
            = (∑ j : Fin k, if j.val < ip.val then wt j else 0) * rmax := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simp only [hiff j]; split_ifs <;> ring
          _ = (a ⟨ip.val, ip.isLt⟩ - a 0) * rmax := by rw [hstep ip.val (by omega)]
          _ = a ip * rmax := by rw [Fin.eta, ha0]; ring
      calc ∑ j : Fin k, wt j * v j p
          = ∑ j : Fin k, wt j * (if a j.succ ≤ a ip then rmax else 0) := by
            refine Finset.sum_congr rfl (fun j _ => by dsimp [v]; rw [hip_val])
        _ = a ip * rmax := hsum_ind
        _ = r p := by rw [hip_val, div_mul_cancel₀ _ hrmax.ne']
    have hjensen : Λ r ≤ ∑ j : Fin k, wt j * Λ (v j) := by
      rw [← hrep]
      exact hconv.map_sum_le hwt_nn hwt_sum (fun j _ => Set.mem_univ _)
    have hbin_j : ∀ j : Fin k, Λ (v j) ≤ (∑ p : Fin N, if v j p = 0 then (0 : ℝ) else 1) * A_arb := by
      intro j
      refine hbin (v j) (fun p => ?_)
      dsimp [v]; split_ifs
      · right; rfl
      · left; rfl
    have hsupp_eq : ∀ j : Fin k, ∀ p : Fin N,
        (if v j p = 0 then (0 : ℝ) else 1) = (v j p) / rmax := by
      intro j p
      by_cases h : a j.succ ≤ r p / rmax
      · simp [v, h, hrmax.ne']
      · simp [v, h]
    calc Λ r ≤ ∑ j : Fin k, wt j * Λ (v j) := hjensen
      _ ≤ ∑ j : Fin k, wt j * ((∑ p : Fin N, if v j p = 0 then (0 : ℝ) else 1) * A_arb) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hbin_j j) (hwt_nn j (Finset.mem_univ j)))
      _ = (∑ j : Fin k, wt j * (∑ p : Fin N, (v j p) / rmax)) * A_arb := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp_rw [hsupp_eq j]; ring
      _ = ((∑ p : Fin N, (∑ j : Fin k, wt j * v j p)) / rmax) * A_arb := by
          congr 1
          rw [Finset.sum_div]
          have h1 : ∑ j : Fin k, wt j * ∑ p : Fin N, v j p / rmax =
              ∑ j : Fin k, ∑ p : Fin N, (wt j * v j p) / rmax := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => by ring)
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => (Finset.sum_div _ _ _).symm)
      _ = ((∑ p : Fin N, r p) / rmax) * A_arb := by
          congr 2
          refine Finset.sum_congr rfl (fun p _ => ?_)
          have hp := congr_fun hrep p
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp

/-- Exact iterated `sym27` 4th-order axis Symanzik recurrence (`Patch D13-2`: `g₀ = -1/12`,
    `g_{j+1} = g_j / 4 + 1/8`). -/
def sym27AxisG : ℕ → ℝ
  | 0 => -(1 / 12 : ℝ)
  | j + 1 => sym27AxisG j / 4 + 1 / 8

/-- **Theorem 18 (`Core D13-5`, Route D Wave 13 Theorem W13-2B + MANDATORY `Patch D13-2`):**
    1. Exact rational Lüscher–Weisz `sym27` Symanzik identities (`c₁ = -3/16`, `c₂ + c₃ = -1/8`,
       `g_{4,ax} = 5/48`, `g_{4,in} = 7/12`, `g_{4,out} = 11/24`, zero-free-parameter match!).
    2. **MANDATORY `Patch D13-2`:** Exact closed form `g_j = 1/6 - (1/4)^(j+1)` for ALL `j : ℕ`,
       exact values `g₁ = 5/48, g₂ = 29/192, g₃ = 125/768`, geometric contraction `|g_j - 1/6| = 4^{-(j+1)}`,
       `Tendsto sym27AxisG atTop (nhds (1/6))`, and strict comparison `5/36 < 1/6`! -/
theorem routeD_coreD13_5_sym27_symanzik_and_fixed_point_one_sixth :
    let c1 : ℝ := -(3 / 16 : ℝ)
    let c23 : ℝ := -(1 / 8 : ℝ)
    (-(1 / 12 : ℝ) - c1 = 5 / 48) ∧
    (-(1 / 6 : ℝ) - 4 * c1 = 7 / 12) ∧
    (-(1 / 6 : ℝ) - 2 * c1 - 2 * c23 = 11 / 24) ∧
    (∀ j : ℕ, sym27AxisG j = 1 / 6 - (1 / 4 : ℝ) ^ (j + 1)) ∧
    (sym27AxisG 1 = 5 / 48 ∧ sym27AxisG 2 = 29 / 192 ∧ sym27AxisG 3 = 125 / 768) ∧
    (∀ j : ℕ, |sym27AxisG j - 1 / 6| = (1 / 4 : ℝ) ^ (j + 1)) ∧
    (∀ j : ℕ, 1 ≤ j → 0 < sym27AxisG j) ∧
    Filter.Tendsto sym27AxisG Filter.atTop (nhds (1 / 6 : ℝ)) ∧
    ((5 / 36 : ℝ) < 1 / 6) := by
  intro c1 c23
  have hclosed : ∀ j : ℕ, sym27AxisG j = 1 / 6 - (1 / 4 : ℝ) ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp [sym27AxisG]; norm_num
    | succ k ih =>
      simp only [sym27AxisG, ih, pow_succ]
      ring
  have habs : ∀ j : ℕ, |sym27AxisG j - 1 / 6| = (1 / 4 : ℝ) ^ (j + 1) := by
    intro j
    rw [hclosed j]
    have hsub : (1 / 6 : ℝ) - (1 / 4 : ℝ) ^ (j + 1) - 1 / 6 = -((1 / 4 : ℝ) ^ (j + 1)) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  have hpos : ∀ j : ℕ, 1 ≤ j → 0 < sym27AxisG j := by
    intro j hj
    rw [hclosed j]
    have hle : (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 4 : ℝ) ^ 2 := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  have htend : Filter.Tendsto sym27AxisG Filter.atTop (nhds (1 / 6 : ℝ)) := by
    have hpow : Filter.Tendsto (fun j : ℕ => (1 / 4 : ℝ) ^ (j + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hlim : Filter.Tendsto (fun j : ℕ => (1 / 6 : ℝ) - (1 / 4 : ℝ) ^ (j + 1))
        Filter.atTop (nhds ((1 / 6 : ℝ) - 0)) := tendsto_const_nhds.sub hpow
    rw [sub_zero] at hlim
    exact hlim.congr (fun j => (hclosed j).symm)
  refine ⟨by norm_num [c1], by norm_num [c1], by norm_num [c1, c23], hclosed, ?_, habs, hpos, htend, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [sym27AxisG] <;> norm_num

end

end SwarmWave13

/-! ============================================================================
    COMPLETE AXIOM AUDIT (ALL 18 WAVE 13 THEOREMS)
    ============================================================================ -/
#print axioms SwarmWave13.routeA_p0_one_minus_p0_le_half_delta
#print axioms SwarmWave13.routeA_lambda_pow_one_minus_sq_max
#print axioms SwarmWave13.routeA_delta_min_monotone_floor
#print axioms SwarmWave13.routeA_l4_clip_covariance_stability
#print axioms SwarmWave13.routeA_l6_clip_kappa3_stability
#print axioms SwarmWave13.routeB_barta_sn_l1_identity
#print axioms SwarmWave13.routeB_barta_sn_l0_susy_identity
#print axioms SwarmWave13.routeB_bessel_series_f1_f2_f3_identity
#print axioms SwarmWave13.routeB_L8_pinv_exact_rational
#print axioms SwarmWave13.routeB_k2222_rho_A7_exact
#print axioms SwarmWave13.routeB_commutator_quadratic_closure
#print axioms SwarmWave13.routeB_w_cancel_rayleigh_sqrt3_and_sqrt6
#print axioms SwarmWave13.routeB_axial_gauge_gap_two_sevenths
#print axioms SwarmWave13.routeD_coreD13_1_parallelogram_and_secular_root
#print axioms SwarmWave13.routeD_coreD13_2_k4_clique_and_lorenz_threshold
#print axioms SwarmWave13.routeD_coreD13_3_nonneg_majorization_and_symmetrization
#print axioms SwarmWave13.routeD_coreD13_4_layer_cake_holder_convexity
#print axioms SwarmWave13.routeD_coreD13_5_sym27_symanzik_and_fixed_point_one_sixth

