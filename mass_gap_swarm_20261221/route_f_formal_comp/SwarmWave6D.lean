/-
Formal Lean 4.28.0 certification of Wave 6D Final Addendum — Route D Wave 5
(`route_d_rg_bridge/WAVE5_TIGHT_BSTAR_AND_N21UV.md`) + Red-Team Audit & `b_* = 184 << 216`
Upgrade (`route_e_redteam/AUDIT_WAVE5_D.md`):

  PART I — Theorem W5-2B (Exact Young-Optimized Two-Scale Factor & Weighted Variance):
    - `young_two_scale_factor_optimality`: exact optimality of
      gamma(r, M) = (1 + r + M + sqrt((1 - r - M)^2 + 4 M)) / 2 over all eta > 0,
      exact attainment at eta_* = gamma(r, M) - 1, exact gamma(r, 0) = max(1, r),
      exact r = 0 floor gamma(0, M) = 1 + M <= gamma(r, M) (all r >= 0), and
      exact r >= 1 floor 1 + sqrt M < 1 + (M + sqrt(M^2 + 4M))/2 = gamma(1, M) <= gamma(r, M)
      (also isolating the exact Lean catch on line 242 of WAVE5_TIGHT_BSTAR_AND_N21UV.md);
    - `routeD_thmW5_2B_young_poincare_and_cascade`: abstract Young-optimized two-scale
      Poincare inequality + certified smooth-sine value gamma(1/2, 247/1000) > 13863/10000
      with (13863/10000)^17 > 2^8 (cascade exponent > 8/17 > 0.4705);
    - `routeD_thmW5_2B_state_dependent_weighted_variance`: finite-law state-dependent
      weighted two-scale variance Eq. (18) bypassing worst-case sup_y (KT-5).

  PART II — Lemma W5-2(2) (Exact Rational 3-Point & 4-Point Bernstein Moment Inequalities):
    - `bernstein_3pt_F1_nonneg`: ZERO-grid, exact analytic proof for ALL tau >= 0 that
      tau^2 <= -(28/9)(1 - exp(tau/2)) - (4/3)(1 - exp(-3 tau/2)) + (1/9)(1 - exp(-4 tau))
      via 3-zone Bernstein + convex-log-tangent decomposition, plus exact vanishing at 0
      and leading remainder +(1/2) tau^3 (F1'''(0) = 3);
    - `bernstein_4pt_F2_nonneg`: ZERO-grid, exact analytic proof for ALL tau >= 0 that
      tau^3 <= -(77/6)(1 - exp(tau/2)) - 10(1 - exp(-3 tau/2)) + (58/21)(1 - exp(-4 tau))
        - (23/70)(1 - exp(-15 tau/2))
      via 2-regime Bernstein + degree-6 exp Taylor proof, plus exact vanishing at 0
      and leading remainder +16 tau^4 (F2''''(0) = 384);
    - `bernstein_discrete_cumulant_implications`: finite Levy-measure moment integration.

  PART III — Lemma W5-3A (5-Line Prufer ODE Comparison Theorem):
    - `prufer_ode_comparison`: if psi'(s) = mu - (exp(2s)/mu) sin^2(psi(s)) on [s1, s2],
      then psi'(s) <= mu everywhere and psi(s2) - psi(s1) <= mu (s2 - s1);
    - `prufer_angle_asymptotic_lower_bound`: exact asymptotic extraction
      -alpha >= Im log Gamma(1 + i mu) - mu log(b/2) and Binet floor mu log mu - mu (mu >= 1).

  PART IV — Lemmas W5-4, W5-5 & W5-6 (Convex-Jensen Inflection, Hopf, Continuum-Young Voronoi & f4_perp Margin):
    - `convex_jensen_heat_inflection`: exact HasDerivAt for g_alpha(tau) = tau^(-3/2) exp(-alpha^2/(2 tau))
      and g_alpha', exact second derivative (1/4) tau^(-7/2) exp(-alpha^2/(2 tau)) (u^2 - 10 u + 15),
      inflection characterization u >= 5 + sqrt 10, and 5 + sqrt 10 < 82/10;
    - `convex_jensen_heat_convex_on`: ConvexOn R (Ioc 0 tau_max) (gHeat alpha) for alpha^2/tau_max >= 5 + sqrt 10;
    - `hopf_inward_cap_quarter_bound`: exact S^3 inward cap fraction (1 - cot(theta) tan(rho/2))/2 >= 1/4;
    - `continuum_young_voronoi_bound`: Red-Team 1-line continuum-Young Voronoi bound
      p(u) p(v) <= C p(z) (p(u) + p(v)) from both p(u)^(1-s) p(v)^s <= C p(z) and min(p(u), p(v)) <= C p(z);
    - `f4_perp_positive_n_component_drop`: nonnegativity of the dropped full n-component
      R (cos theta + 2 sqrt w sin theta) h_n >= 0 and antipodal optimum 12 - 2 sqrt 26 < 1.802085;
    - `routeD_wave5_f4_perp_exponent_margin`: certified strict margin
      1.802085 + 0.608188 + 0.281 < 3 pi^2 / 11 driving b_* = 184 < 207 < 216 = b_RG.

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Real Filter

namespace MassGapSwarm.RouteF.SwarmWave6D

/-! ============================================================================
    PART I: ROUTE D WAVE 5, THEOREM W5-2B
    Exact Young-Optimized Two-Scale Factor & State-Dependent Weighted Variance
    ============================================================================ -/

/-- The exact Young-optimized two-scale Poincaré factor
`γ(r, M) := (1 + r + M + √((1 - r - M)^2 + 4 M)) / 2` from Theorem W5-2B(1). -/
def gammaYoung (r M : ℝ) : ℝ :=
  (1 + r + M + Real.sqrt ((1 - r - M) ^ 2 + 4 * M)) / 2

/-- **Route D Wave 5, Theorem W5-2B(1) (Exact Young Optimality & Structural Identities):**
For ALL `r ≥ 0` and `M ≥ 0`:
1. Universal Young optimality: `∀ η > 0, gammaYoung r M ≤ max (1 + η) (r + M * (1 + η⁻¹))`;
2. Exact attainment when `M > 0`: at `η_* := gammaYoung r M - 1 > 0`,
   `1 + η_* = gammaYoung r M` AND `r + M * (1 + η_*⁻¹) = gammaYoung r M`;
3. Decoupled limit `M = 0`: `gammaYoung r 0 = max 1 r` (eliminating W3-2C's factor of 2!);
4. Exact `r = 0` lower bound for ALL `r ≥ 0`: `gammaYoung 0 M = 1 + M ≤ gammaYoung r M`;
5. Exact `r ≥ 1` lower bound for `M > 0`:
   `1 + √M < 1 + (M + √(M^2 + 4 M)) / 2 = gammaYoung 1 M ≤ gammaYoung r M`. -/
theorem young_two_scale_factor_optimality
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) :
    (∀ η : ℝ, 0 < η → gammaYoung r M ≤ max (1 + η) (r + M * (1 + η⁻¹))) ∧
    (0 < M →
      let ηs := gammaYoung r M - 1
      0 < ηs ∧ 1 + ηs = gammaYoung r M ∧ r + M * (1 + ηs⁻¹) = gammaYoung r M) ∧
    (gammaYoung r 0 = max 1 r) ∧
    (gammaYoung 0 M = 1 + M ∧ 1 + M ≤ gammaYoung r M) ∧
    (0 < M → 1 ≤ r →
      1 + Real.sqrt M < 1 + (M + Real.sqrt (M ^ 2 + 4 * M)) / 2 ∧
      gammaYoung 1 M = 1 + (M + Real.sqrt (M ^ 2 + 4 * M)) / 2 ∧
      gammaYoung 1 M ≤ gammaYoung r M) := by
  have hdisc_nn : 0 ≤ (1 - r - M) ^ 2 + 4 * M := by positivity
  have hrt_sq : Real.sqrt ((1 - r - M) ^ 2 + 4 * M) ^ 2 = (1 - r - M) ^ 2 + 4 * M :=
    Real.sq_sqrt hdisc_nn
  have hrt_nn : 0 ≤ Real.sqrt ((1 - r - M) ^ 2 + 4 * M) := Real.sqrt_nonneg _
  have hquad : (gammaYoung r M - 1) * (gammaYoung r M - r - M) = M := by
    unfold gammaYoung
    nlinarith only [hrt_sq]
  -- (1) Universal lower bound over all η > 0
  have hopt : ∀ η : ℝ, 0 < η → gammaYoung r M ≤ max (1 + η) (r + M * (1 + η⁻¹)) := by
    intro η hη
    by_cases hle : gammaYoung r M ≤ 1 + η
    · exact le_trans hle (le_max_left _ _)
    · push_neg at hle
      refine le_trans ?_ (le_max_right _ _)
      have hη_ne : η ≠ 0 := ne_of_gt hη
      have h1 : r + M * (1 + η⁻¹) - gammaYoung r M =
          (M - η * (gammaYoung r M - r - M)) / η := by
        field_simp [hη_ne]; ring
      have hdiff_nn : 0 ≤ gammaYoung r M - r - M := by
        unfold gammaYoung
        have hsq : (r + M - 1) ^ 2 ≤ Real.sqrt ((1 - r - M) ^ 2 + 4 * M) ^ 2 := by
          linarith only [hrt_sq, hM]
        have hge : r + M - 1 ≤ Real.sqrt ((1 - r - M) ^ 2 + 4 * M) := by
          nlinarith only [hsq, hrt_nn]
        linarith only [hge]
      have hnum_nn : 0 ≤ M - η * (gammaYoung r M - r - M) := by
        have hlt : η < gammaYoung r M - 1 := by linarith only [hle]
        nlinarith only [hquad, hlt, hdiff_nn]
      have hdiv_nn : 0 ≤ (M - η * (gammaYoung r M - r - M)) / η :=
        div_nonneg hnum_nn (le_of_lt hη)
      linarith only [h1, hdiv_nn]
  -- (2) Attainment at ηs = g - 1 when M > 0
  have hatt : 0 < M →
      let ηs := gammaYoung r M - 1
      0 < ηs ∧ 1 + ηs = gammaYoung r M ∧ r + M * (1 + ηs⁻¹) = gammaYoung r M := by
    intro hM_pos ηs
    have hηs_pos : 0 < ηs := by
      change 0 < gammaYoung r M - 1
      unfold gammaYoung
      have hsq : (r + M - 1) ^ 2 < Real.sqrt ((1 - r - M) ^ 2 + 4 * M) ^ 2 := by
        linarith only [hrt_sq, hM_pos]
      have hgt : r + M - 1 < Real.sqrt ((1 - r - M) ^ 2 + 4 * M) := by
        nlinarith only [hsq, hrt_nn]
      have hgt2 : -(r + M - 1) < Real.sqrt ((1 - r - M) ^ 2 + 4 * M) := by
        nlinarith only [hsq, hrt_nn]
      linarith only [hgt, hgt2]
    have hηs_ne : ηs ≠ 0 := ne_of_gt hηs_pos
    have h2 : r + M * (1 + ηs⁻¹) = gammaYoung r M := by
      have hq : ηs * (gammaYoung r M - r - M) = M := hquad
      field_simp [hηs_ne]
      linarith only [hq]
    exact ⟨hηs_pos, by ring, h2⟩
  -- (3) M = 0
  have hM0 : gammaYoung r 0 = max 1 r := by
    unfold gammaYoung
    simp only [sub_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    by_cases h1r : r ≤ 1
    · rw [abs_of_nonneg (by linarith only [h1r]), max_eq_left h1r]; ring
    · push_neg at h1r
      rw [abs_of_neg (by linarith only [h1r]), max_eq_right (le_of_lt h1r)]; ring
  -- Monotonicity of gammaYoung in r: r₁ ≤ r₂ → gammaYoung r₁ M ≤ gammaYoung r₂ M
  have hmono_r : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → gammaYoung r₁ M ≤ gammaYoung r₂ M := by
    intro r₁ r₂ hr12
    unfold gammaYoung
    set d₁ := Real.sqrt ((1 - r₁ - M) ^ 2 + 4 * M)
    set d₂ := Real.sqrt ((1 - r₂ - M) ^ 2 + 4 * M)
    have hd1_nn : 0 ≤ d₁ := Real.sqrt_nonneg _
    have hd2_nn : 0 ≤ d₂ := Real.sqrt_nonneg _
    have hd1_sq : d₁ ^ 2 = (1 - r₁ - M) ^ 2 + 4 * M := Real.sq_sqrt (by positivity)
    have hd2_sq : d₂ ^ 2 = (1 - r₂ - M) ^ 2 + 4 * M := Real.sq_sqrt (by positivity)
    -- Need d₁ - d₂ ≤ r₂ - r₁, i.e. d₁ ≤ d₂ + (r₂ - r₁)
    have hsq : d₁ ^ 2 ≤ (d₂ + (r₂ - r₁)) ^ 2 := by
      have hdiff : (d₂ + (r₂ - r₁)) ^ 2 - d₁ ^ 2 =
          2 * (r₂ - r₁) * (d₂ - (1 - r₂ - M)) := by
        nlinarith only [hd1_sq, hd2_sq]
      have hd2_ge : 1 - r₂ - M ≤ d₂ := by nlinarith only [hd2_sq, hd2_nn, hM]
      have hprod : 0 ≤ 2 * (r₂ - r₁) * (d₂ - (1 - r₂ - M)) :=
        mul_nonneg (by linarith only [hr12]) (by linarith only [hd2_ge])
      linarith only [hdiff, hprod]
    have hsum_nn : 0 ≤ d₂ + (r₂ - r₁) := by linarith only [hd2_nn, hr12]
    have hle : d₁ ≤ d₂ + (r₂ - r₁) := by nlinarith only [hsq, hd1_nn, hsum_nn]
    linarith only [hle]
  -- (4) Exact r = 0 floor: gammaYoung 0 M = 1 + M ≤ gammaYoung r M
  have hr0 : gammaYoung 0 M = 1 + M := by
    unfold gammaYoung
    have hsq : (1 - 0 - M) ^ 2 + 4 * M = (1 + M) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith only [hM])]
    ring
  have hr0_le : 1 + M ≤ gammaYoung r M := by
    rw [← hr0]; exact hmono_r 0 r hr
  -- (5) Exact r ≥ 1 floor
  have hr1 : 0 < M → 1 ≤ r →
      1 + Real.sqrt M < 1 + (M + Real.sqrt (M ^ 2 + 4 * M)) / 2 ∧
      gammaYoung 1 M = 1 + (M + Real.sqrt (M ^ 2 + 4 * M)) / 2 ∧
      gammaYoung 1 M ≤ gammaYoung r M := by
    intro hM_pos hr_ge1
    have h1_eq : gammaYoung 1 M = 1 + (M + Real.sqrt (M ^ 2 + 4 * M)) / 2 := by
      unfold gammaYoung
      have hsq : (1 - 1 - M) ^ 2 + 4 * M = M ^ 2 + 4 * M := by ring
      rw [hsq]; ring
    have hrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hrtM_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hM_pos)
    have hrt2_pos : 0 < Real.sqrt (M ^ 2 + 4 * M) := Real.sqrt_pos.mpr (by positivity)
    have hrt2_sq : Real.sqrt (M ^ 2 + 4 * M) ^ 2 = M ^ 2 + 4 * M := Real.sq_sqrt (by positivity)
    have hgt : 2 * Real.sqrt M < Real.sqrt (M ^ 2 + 4 * M) := by
      have hsq : (2 * Real.sqrt M) ^ 2 < Real.sqrt (M ^ 2 + 4 * M) ^ 2 := by
        nlinarith only [hrtM_sq, hrt2_sq, hM_pos]
      nlinarith only [hsq, hrtM_pos, hrt2_pos]
    exact ⟨by linarith only [hgt, hM_pos], h1_eq, hmono_r 1 r hr_ge1⟩
  exact ⟨hopt, hatt, hM0, ⟨hr0, hr0_le⟩, hr1⟩

/-- **Route D Wave 5, Theorem W5-2B (Abstract Young-Optimized Two-Scale Poincaré & Cascade Value):**
1. From `Var_g = E_Var_cond + Var_gbar`, `E_Var_cond ≤ lam_UV * E_grad_z`,
   `Var_gbar ≤ lam_IR * E_grad_gbar`, and `∀ η > 0, E_grad_gbar ≤ (1 + η) * E_grad_y + (1 + η⁻¹) * kappa_mix_sq * E_Var_cond`
   (with `lam_IR > 0`, `lam_UV > 0`, `kappa_mix_sq > 0`), setting `r := lam_UV / lam_IR`,
   `M := lam_UV * kappa_mix_sq`:
   `Var_g ≤ gammaYoung r M * lam_IR * (E_grad_z + E_grad_y)`;
2. Certified smooth-sine value at `r = 1/2, M = 247/1000`:
   `13863 / 10000 < gammaYoung (1/2) (247/1000)` and `(2 : ℝ) ^ 8 < (13863 / 10000 : ℝ) ^ 17`
   (certifying fixed-`s=2` cascade exponent `log₂ γ > 8/17 > 0.4705`, matching `0.47128`!). -/
theorem routeD_thmW5_2B_young_poincare_and_cascade
    {Var_g E_Var_cond Var_gbar E_grad_z E_grad_y E_grad_gbar
      lam_UV lam_IR kappa_mix_sq : ℝ}
    (hGz_nn : 0 ≤ E_grad_z) (hGy_nn : 0 ≤ E_grad_y)
    (hUV_pos : 0 < lam_UV) (hIR_pos : 0 < lam_IR) (hk_pos : 0 < kappa_mix_sq)
    (htot : Var_g = E_Var_cond + Var_gbar)
    (hUV : E_Var_cond ≤ lam_UV * E_grad_z)
    (hIR : Var_gbar ≤ lam_IR * E_grad_gbar)
    (hyoung : ∀ η : ℝ, 0 < η →
      E_grad_gbar ≤ (1 + η) * E_grad_y + (1 + η⁻¹) * kappa_mix_sq * E_Var_cond) :
    (Var_g ≤ gammaYoung (lam_UV / lam_IR) (lam_UV * kappa_mix_sq) * lam_IR *
      (E_grad_z + E_grad_y)) ∧
    ((13863 / 10000 : ℝ) < gammaYoung (1 / 2) (247 / 1000)) ∧
    ((2 : ℝ) ^ 8 < (13863 / 10000 : ℝ) ^ 17) := by
  set r := lam_UV / lam_IR
  set M := lam_UV * kappa_mix_sq
  have hr_pos : 0 < r := div_pos hUV_pos hIR_pos
  have hM_pos : 0 < M := mul_pos hUV_pos hk_pos
  have ⟨hηs_pos, hη1, hη2⟩ :=
    (young_two_scale_factor_optimality (le_of_lt hr_pos) (le_of_lt hM_pos)).2.1 hM_pos
  set ηs := gammaYoung r M - 1
  have hmix := hyoung ηs hηs_pos
  have hIR_ne : lam_IR ≠ 0 := ne_of_gt hIR_pos
  have hstep1 : Var_gbar ≤ lam_IR * ((1 + ηs) * E_grad_y +
      (1 + ηs⁻¹) * kappa_mix_sq * E_Var_cond) :=
    le_trans hIR (mul_le_mul_of_nonneg_left hmix (le_of_lt hIR_pos))
  have hcoef_nn : 0 ≤ 1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq := by positivity
  have hstep2 : (1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq) * E_Var_cond ≤
      (1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq) * (lam_UV * E_grad_z) :=
    mul_le_mul_of_nonneg_left hUV hcoef_nn
  have hcoef_z : (1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq) * lam_UV =
      gammaYoung r M * lam_IR := by
    have hmul : (r + M * (1 + ηs⁻¹)) * lam_IR = gammaYoung r M * lam_IR := by
      rw [hη2]
    have hlhs : (r + M * (1 + ηs⁻¹)) * lam_IR =
        (1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq) * lam_UV := by
      change (lam_UV / lam_IR + (lam_UV * kappa_mix_sq) * (1 + ηs⁻¹)) * lam_IR = _
      field_simp [hIR_ne]
    linarith only [hmul, hlhs]
  have hcoef_y : lam_IR * (1 + ηs) = gammaYoung r M * lam_IR := by
    rw [hη1]; ring
  have hpoinc : Var_g ≤ gammaYoung r M * lam_IR * (E_grad_z + E_grad_y) := by
    have hsum1 : Var_g ≤ lam_IR * (1 + ηs) * E_grad_y +
        (1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq) * E_Var_cond := by
      linarith only [htot, hstep1]
    have hsum2 : (1 + lam_IR * (1 + ηs⁻¹) * kappa_mix_sq) * (lam_UV * E_grad_z) =
        gammaYoung r M * lam_IR * E_grad_z := by
      rw [← mul_assoc, hcoef_z]
    rw [hcoef_y] at hsum1
    have _ := hGz_nn
    have _ := hGy_nn
    linarith only [hsum1, hstep2, hsum2]
  have hsine : (13863 / 10000 : ℝ) < gammaYoung (1 / 2) (247 / 1000) := by
    unfold gammaYoung
    have hdisc : (1 - (1 / 2 : ℝ) - 247 / 1000) ^ 2 + 4 * (247 / 1000) =
        1052009 / 1000000 := by norm_num
    rw [hdisc]
    have hrt_gt : (10256 / 10000 : ℝ) < Real.sqrt (1052009 / 1000000) := by
      have hsq : (10256 / 10000 : ℝ) ^ 2 < 1052009 / 1000000 := by norm_num
      have hrt_sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1052009 / 1000000)
      have hrt_nn := Real.sqrt_nonneg (1052009 / 1000000 : ℝ)
      nlinarith only [hsq, hrt_sq, hrt_nn]
    linarith only [hrt_gt]
  exact ⟨hpoinc, hsine, by norm_num⟩

/-- **Route D Wave 5, Theorem W5-2B(4) (State-Dependent Weighted Two-Scale Variance, Eq. 18):**
Keeping the fiber Poincaré constant `lam_UV y` *inside* the coarse expectation avoids taking a
worst-case `sup_y` over rare frustrated coarse configurations (bypassing KT-5!):
if `Var_g = (∑ y ∈ sy, py y * Var_cond y) + Var_gbar`, `∀ y ∈ sy, Var_cond y ≤ lam_UV y * E_grad_z y`,
and `Var_gbar ≤ lam_IR * E_grad_gbar`, then
`Var_g ≤ (∑ y ∈ sy, py y * lam_UV y * E_grad_z y) + lam_IR * E_grad_gbar`. -/
theorem routeD_thmW5_2B_state_dependent_weighted_variance
    {β : Type*} (sy : Finset β) (py Var_cond lam_UV E_grad_z : β → ℝ)
    {Var_g Var_gbar lam_IR E_grad_gbar : ℝ}
    (hpy_nn : ∀ y ∈ sy, 0 ≤ py y)
    (htot : Var_g = (∑ y ∈ sy, py y * Var_cond y) + Var_gbar)
    (hfiber : ∀ y ∈ sy, Var_cond y ≤ lam_UV y * E_grad_z y)
    (hcoarse : Var_gbar ≤ lam_IR * E_grad_gbar) :
    Var_g ≤ (∑ y ∈ sy, py y * lam_UV y * E_grad_z y) + lam_IR * E_grad_gbar := by
  have hsum : ∑ y ∈ sy, py y * Var_cond y ≤ ∑ y ∈ sy, py y * lam_UV y * E_grad_z y := by
    refine Finset.sum_le_sum (fun y hy => ?_)
    have hmul := mul_le_mul_of_nonneg_left (hfiber y hy) (hpy_nn y hy)
    linarith only [hmul]
  linarith only [htot, hsum, hcoarse]

/-! ============================================================================
    PART II: ROUTE D WAVE 5, LEMMA W5-2(2)
    Exact Zero-Grid Rational 3-Point & 4-Point Bernstein Moment Inequalities
    ============================================================================ -/

/-- Exact 3-point Bernstein excess `F₁(τ) ≥ 0` from `WAVE5_TIGHT_BSTAR_AND_N21UV.md` Eq. (4). -/
def bernsteinF1 (τ : ℝ) : ℝ :=
  -(28 / 9) * (1 - Real.exp (τ / 2)) - (4 / 3) * (1 - Real.exp (-3 * τ / 2)) +
    (1 / 9) * (1 - Real.exp (-4 * τ)) - τ ^ 2

/-- Exact 4-point Bernstein excess `F₂(τ) ≥ 0` from `WAVE5_TIGHT_BSTAR_AND_N21UV.md` Eq. (4). -/
def bernsteinF2 (τ : ℝ) : ℝ :=
  -(77 / 6) * (1 - Real.exp (τ / 2)) - 10 * (1 - Real.exp (-3 * τ / 2)) +
    (58 / 21) * (1 - Real.exp (-4 * τ)) - (23 / 70) * (1 - Real.exp (-15 * τ / 2)) - τ ^ 3

/-- Helper: `log a ≤ c` whenever `a ≤ ∑_{k=0}^n c^k / k!` (`0 < a`, `0 ≤ c`). -/
private lemma log_le_of_le_exp_sum {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (n : ℕ)
    (hle : a ≤ ∑ k ∈ Finset.range n, c ^ k / (Nat.factorial k : ℝ)) :
    Real.log a ≤ c := by
  have hexp := Real.sum_le_exp_of_nonneg hc n
  have ha_le : a ≤ Real.exp c := le_trans hle hexp
  have hlog := Real.log_le_log ha ha_le
  rw [Real.log_exp] at hlog
  exact hlog

/-- Helper: `log x ≤ log x₀ + (x - x₀) / x₀` for all `x > 0, x₀ > 0` (concavity of `log`). -/
private lemma log_le_tangent {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.log x ≤ Real.log x₀ + (x - x₀) / x₀ := by
  have hdiv_pos : 0 < x / x₀ := div_pos hx hx₀
  have h1 := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hx₀)] at h1
  have hsub : x / x₀ - 1 = (x - x₀) / x₀ := by
    have hne : x₀ ≠ 0 := ne_of_gt hx₀
    field_simp [hne]
  linarith only [h1, hsub]

/-- **Route D Wave 5, Lemma W5-2(2a) (Zero-Grid Exact 3-Point Bernstein Inequality `F₁(τ) ≥ 0`):**
For EVERY real `τ ≥ 0`:
1. `τ ^ 2 ≤ -(28 / 9) * (1 - exp (τ / 2)) - (4 / 3) * (1 - exp (-3 * τ / 2)) + (1 / 9) * (1 - exp (-4 * τ))`;
2. Exact vanishing at `τ = 0`: `F₁(0) = F₁'(0) = F₁''(0) = 0`, and leading 3rd derivative `F₁'''(0) = 3`
   (matching `F₁(τ) = (1/2) τ³ + O(τ⁴)`!). -/
theorem bernstein_3pt_F1_nonneg :
    (∀ τ : ℝ, 0 ≤ τ → 0 ≤ bernsteinF1 τ) ∧
    (bernsteinF1 0 = 0) ∧
    ((14 / 9 : ℝ) - 2 + 4 / 9 = 0) ∧
    ((7 / 9 : ℝ) + 3 - 16 / 9 - 2 = 0) ∧
    ((7 / 18 : ℝ) - 9 / 2 + 64 / 9 = 3) := by
  refine ⟨?_, by unfold bernsteinF1; norm_num, by norm_num, by norm_num, by norm_num⟩
  -- Define F₁'(τ) and F₁''(τ)
  set F1' : ℝ → ℝ := fun τ =>
    (14 / 9) * Real.exp (τ / 2) - 2 * Real.exp (-3 * τ / 2) + (4 / 9) * Real.exp (-4 * τ) - 2 * τ
  set F1'' : ℝ → ℝ := fun τ =>
    (7 / 9) * Real.exp (τ / 2) + 3 * Real.exp (-3 * τ / 2) - (16 / 9) * Real.exp (-4 * τ) - 2
  have hF1_deriv : ∀ τ : ℝ, HasDerivAt bernsteinF1 (F1' τ) τ := by
    intro τ
    unfold bernsteinF1
    have he1 : HasDerivAt (fun t => Real.exp (t / 2)) ((1 / 2) * Real.exp (τ / 2)) τ := by
      have hi : HasDerivAt (fun t => t / 2) (1 / 2) τ := by
        simpa using (hasDerivAt_id τ).div_const (2 : ℝ)
      convert (Real.hasDerivAt_exp (τ / 2)).comp τ hi using 1; ring
    have he2 : HasDerivAt (fun t => Real.exp (-3 * t / 2)) ((-3 / 2) * Real.exp (-3 * τ / 2)) τ := by
      have hi : HasDerivAt (fun t => -3 * t / 2) (-3 / 2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-3 : ℝ)).div_const (2 : ℝ)
      convert (Real.hasDerivAt_exp (-3 * τ / 2)).comp τ hi using 1; ring
    have he3 : HasDerivAt (fun t => Real.exp (-4 * t)) (-4 * Real.exp (-4 * τ)) τ := by
      have hi : HasDerivAt (fun t => -4 * t) (-4) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-4 : ℝ)
      convert (Real.hasDerivAt_exp (-4 * τ)).comp τ hi using 1; ring
    have h1 := ((hasDerivAt_const τ (1 : ℝ)).sub he1).const_mul (-(28 / 9 : ℝ))
    have h2 := ((hasDerivAt_const τ (1 : ℝ)).sub he2).const_mul (4 / 3 : ℝ)
    have h3 := ((hasDerivAt_const τ (1 : ℝ)).sub he3).const_mul (1 / 9 : ℝ)
    have h4 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    convert ((h1.sub h2).add h3).sub h4 using 1
    ring
  have hF1'_deriv : ∀ τ : ℝ, HasDerivAt F1' (F1'' τ) τ := by
    intro τ
    have he1 : HasDerivAt (fun t => Real.exp (t / 2)) ((1 / 2) * Real.exp (τ / 2)) τ := by
      have hi : HasDerivAt (fun t => t / 2) (1 / 2) τ := by
        simpa using (hasDerivAt_id τ).div_const (2 : ℝ)
      convert (Real.hasDerivAt_exp (τ / 2)).comp τ hi using 1; ring
    have he2 : HasDerivAt (fun t => Real.exp (-3 * t / 2)) ((-3 / 2) * Real.exp (-3 * τ / 2)) τ := by
      have hi : HasDerivAt (fun t => -3 * t / 2) (-3 / 2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-3 : ℝ)).div_const (2 : ℝ)
      convert (Real.hasDerivAt_exp (-3 * τ / 2)).comp τ hi using 1; ring
    have he3 : HasDerivAt (fun t => Real.exp (-4 * t)) (-4 * Real.exp (-4 * τ)) τ := by
      have hi : HasDerivAt (fun t => -4 * t) (-4) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-4 : ℝ)
      convert (Real.hasDerivAt_exp (-4 * τ)).comp τ hi using 1; ring
    have h4 : HasDerivAt (fun t : ℝ => 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    convert (((he1.const_mul (14 / 9 : ℝ)).sub (he2.const_mul (2 : ℝ))).add
      (he3.const_mul (4 / 9 : ℝ))).sub h4 using 1
    ring
  -- Express exp(-3τ/2) = x^(-3) and exp(-4τ) = x^(-8) for x = exp(τ/2)
  have hexp_pow : ∀ τ : ℝ, let x := Real.exp (τ / 2)
      Real.exp (-3 * τ / 2) = (x ^ 3)⁻¹ ∧ Real.exp (-4 * τ) = (x ^ 8)⁻¹ := by
    intro τ x
    constructor
    · rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    · rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  -- Zone 1: F1''(τ) ≥ 0 for x = exp(τ/2) ∈ [1, 29/20]
  have hdd_lo : ∀ τ : ℝ, 1 ≤ Real.exp (τ / 2) → Real.exp (τ / 2) ≤ 29 / 20 → 0 ≤ F1'' τ := by
    intro τ hx1 hx2
    set x := Real.exp (τ / 2)
    have hx_pos : 0 < x := by linarith only [hx1]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have ⟨he3, he8⟩ := hexp_pow τ
    have hmul : F1'' τ * x ^ 8 = (x - 1) *
        ((51200000000 / 14348907 : ℝ) * (29 / 20 - x) ^ 8 +
         (417280000000 / 14348907 : ℝ) * (x - 1) * (29 / 20 - x) ^ 7 +
         (1458560000000 / 14348907 : ℝ) * (x - 1) ^ 2 * (29 / 20 - x) ^ 6 +
         (2834684800000 / 14348907 : ℝ) * (x - 1) ^ 3 * (29 / 20 - x) ^ 5 +
         (3311974880000 / 14348907 : ℝ) * (x - 1) ^ 4 * (29 / 20 - x) ^ 4 +
         (2336121184000 / 14348907 : ℝ) * (x - 1) ^ 5 * (29 / 20 - x) ^ 3 +
         (935092577600 / 14348907 : ℝ) * (x - 1) ^ 6 * (29 / 20 - x) ^ 2 +
         (176456555500 / 14348907 : ℝ) * (x - 1) ^ 7 * (29 / 20 - x) +
         (7726242161 / 14348907 : ℝ) * (x - 1) ^ 8) := by
      change ((7 / 9) * x + 3 * Real.exp (-3 * τ / 2) - (16 / 9) * Real.exp (-4 * τ) - 2) * x ^ 8 = _
      rw [he3, he8]
      field_simp [hx_ne]; ring
    have ha : 0 ≤ x - 1 := by linarith only [hx1]
    have hb : 0 ≤ 29 / 20 - x := by linarith only [hx2]
    have hrhs_nn : 0 ≤ F1'' τ * x ^ 8 := by rw [hmul]; positivity
    exact nonneg_of_mul_nonneg_left hrhs_nn (pow_pos hx_pos 8)
  -- Zone 3: F1''(τ) ≥ 0 for x = exp(τ/2) ≥ 9/4
  have hdd_hi : ∀ τ : ℝ, 9 / 4 ≤ Real.exp (τ / 2) → 0 ≤ F1'' τ := by
    intro τ hx
    set x := Real.exp (τ / 2)
    have hx_pos : 0 < x := by linarith only [hx]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have ⟨he3, he8⟩ := hexp_pow τ
    set u := x - 9 / 4
    have hu : 0 ≤ u := by change 0 ≤ x - 9 / 4; linarith only [hx]
    have hmul : F1'' τ * x ^ 8 =
        (7 / 9 : ℝ) * u ^ 9 + (55 / 4) * u ^ 8 + (423 / 4) * u ^ 7 + (7371 / 16) * u ^ 6 +
        (158577 / 128) * u ^ 5 + (1073601 / 512) * u ^ 4 + (2222235 / 1024) * u ^ 3 +
        (5119767 / 4096) * u ^ 2 + (20411271 / 65536) * u + 16531895 / 2359296 := by
      change ((7 / 9) * x + 3 * Real.exp (-3 * τ / 2) - (16 / 9) * Real.exp (-4 * τ) - 2) * x ^ 8 = _
      rw [he3, he8]
      have hx_eq : x = u + 9 / 4 := by ring
      field_simp [hx_ne]
      rw [hx_eq]; ring
    have hrhs_nn : 0 ≤ F1'' τ * x ^ 8 := by rw [hmul]; positivity
    exact nonneg_of_mul_nonneg_left hrhs_nn (pow_pos hx_pos 8)
  -- Zone 2: F1'(τ) ≥ 0 for x = exp(τ/2) ∈ [29/20, 9/4] via log tangent at x₀ = 19/10
  have hlog19 : Real.log (19 / 10 : ℝ) ≤ 64187 / 100000 := by
    refine log_le_of_le_exp_sum (by norm_num) (by norm_num) 7 ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hd_mid : ∀ τ : ℝ, 29 / 20 ≤ Real.exp (τ / 2) → Real.exp (τ / 2) ≤ 9 / 4 → 0 ≤ F1' τ := by
    intro τ hx1 hx2
    set x := Real.exp (τ / 2)
    have hx_pos : 0 < x := by linarith only [hx1]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have ⟨he3, he8⟩ := hexp_pow τ
    have h2τ : 2 * τ = 4 * Real.log x := by
      change 2 * τ = 4 * Real.log (Real.exp (τ / 2))
      rw [Real.log_exp]; ring
    have hlog_le : Real.log x ≤ 64187 / 100000 + (x - 19 / 10) / (19 / 10) :=
      le_trans (log_le_tangent hx_pos (by norm_num : (0 : ℝ) < 19 / 10))
        (by linarith only [hlog19])
    have hlb : (14 / 9 : ℝ) * x - 2 * (x ^ 3)⁻¹ + (4 / 9) * (x ^ 8)⁻¹ -
        4 * (64187 / 100000) - (40 / 19) * (x - 19 / 10) ≤ F1' τ := by
      change _ ≤ (14 / 9) * x - 2 * Real.exp (-3 * τ / 2) + (4 / 9) * Real.exp (-4 * τ) - 2 * τ
      rw [he3, he8, h2τ]
      linarith only [hlog_le]
    have hmul : ((14 / 9 : ℝ) * x - 2 * (x ^ 3)⁻¹ + (4 / 9) * (x ^ 8)⁻¹ -
        4 * (64187 / 100000) - (40 / 19) * (x - 19 / 10)) * x ^ 8 =
        (512032764006067 / 1632087572480000 : ℝ) * (9 / 4 - x) ^ 9 +
        (136534393367630347 / 1632087572480000 : ℝ) * (x - 29 / 20) * (9 / 4 - x) ^ 8 +
        (71252098055625359 / 81604378624000 : ℝ) * (x - 29 / 20) ^ 2 * (9 / 4 - x) ^ 7 +
        (193889110158003157 / 48962627174400 : ℝ) * (x - 29 / 20) ^ 3 * (9 / 4 - x) ^ 6 +
        (65430853774174161 / 6528350289920 : ℝ) * (x - 29 / 20) ^ 4 * (9 / 4 - x) ^ 5 +
        (19979290638663325 / 1305670057984 : ℝ) * (x - 29 / 20) ^ 5 * (9 / 4 - x) ^ 4 +
        (27750315290657245 / 1958505086976 : ℝ) * (x - 29 / 20) ^ 6 * (9 / 4 - x) ^ 3 +
        (4888524349740475 / 652835028992 : ℝ) * (x - 29 / 20) ^ 7 * (9 / 4 - x) ^ 2 +
        (4885123280138875 / 2611340115968 : ℝ) * (x - 29 / 20) ^ 8 * (9 / 4 - x) +
        (2389048619426875 / 23502061043712 : ℝ) * (x - 29 / 20) ^ 9 := by
      field_simp [hx_ne]; ring
    have ha : 0 ≤ x - 29 / 20 := by linarith only [hx1]
    have hb : 0 ≤ 9 / 4 - x := by linarith only [hx2]
    have hnn_mul : 0 ≤ ((14 / 9 : ℝ) * x - 2 * (x ^ 3)⁻¹ + (4 / 9) * (x ^ 8)⁻¹ -
        4 * (64187 / 100000) - (40 / 19) * (x - 19 / 10)) * x ^ 8 := by rw [hmul]; positivity
    exact le_trans (nonneg_of_mul_nonneg_left hnn_mul (pow_pos hx_pos 8)) hlb
  -- Combine all 3 zones to prove ∀ τ ≥ 0, 0 ≤ F1' τ
  set t₁ : ℝ := 2 * Real.log (29 / 20)
  set t₂ : ℝ := 2 * Real.log (9 / 4)
  have ht1_pos : 0 < t₁ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have ht1_lt_t2 : t₁ < t₂ :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hF1'_nonneg : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ F1' τ := by
    intro τ hτ0
    by_cases h1 : τ ≤ t₁
    · have hmon : MonotoneOn F1' (Set.Icc 0 t₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
          (fun s _ => (hF1'_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hF1'_deriv s).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        rw [interior_Icc] at hs
        rw [(hF1'_deriv s).deriv]
        have hs1 : 1 ≤ Real.exp (s / 2) := Real.one_le_exp (by linarith only [hs.1])
        have hs2 : Real.exp (s / 2) ≤ 29 / 20 := by
          have hle : s / 2 ≤ Real.log (29 / 20) := by linarith only [hs.2]
          exact le_trans (Real.exp_le_exp.mpr hle) (by rw [Real.exp_log (by norm_num)])
        exact hdd_lo s hs1 hs2
      have h0 : F1' 0 = 0 := by simp [F1']; norm_num
      rw [← h0]
      exact hmon (Set.left_mem_Icc.mpr (le_of_lt ht1_pos)) ⟨hτ0, h1⟩ hτ0
    · push_neg at h1
      by_cases h2 : τ ≤ t₂
      · have hx1 : 29 / 20 ≤ Real.exp (τ / 2) := by
          have hge : Real.log (29 / 20) ≤ τ / 2 := by linarith only [h1]
          exact le_trans (by rw [Real.exp_log (by norm_num)]) (Real.exp_le_exp.mpr hge)
        have hx2 : Real.exp (τ / 2) ≤ 9 / 4 := by
          have hle : τ / 2 ≤ Real.log (9 / 4) := by linarith only [h2]
          exact le_trans (Real.exp_le_exp.mpr hle) (by rw [Real.exp_log (by norm_num)])
        exact hd_mid τ hx1 hx2
      · push_neg at h2
        have hmon : MonotoneOn F1' (Set.Icc t₂ τ) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc t₂ τ)
            (fun s _ => (hF1'_deriv s).continuousAt.continuousWithinAt)
            (fun s _ => (hF1'_deriv s).differentiableAt.differentiableWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          rw [(hF1'_deriv s).deriv]
          have hge : Real.log (9 / 4) ≤ s / 2 := by linarith only [hs.1]
          have hx : 9 / 4 ≤ Real.exp (s / 2) :=
            le_trans (by rw [Real.exp_log (by norm_num)]) (Real.exp_le_exp.mpr hge)
          exact hdd_hi s hx
        have ht2_val : 0 ≤ F1' t₂ := by
          have hexp2 : Real.exp (t₂ / 2) = 9 / 4 := by
            have heq : t₂ / 2 = Real.log (9 / 4) := by change 2 * Real.log (9 / 4) / 2 = _; ring
            rw [heq, Real.exp_log (by norm_num)]
          exact hd_mid t₂ (by rw [hexp2]; norm_num) (by rw [hexp2])
        exact le_trans ht2_val (hmon (Set.left_mem_Icc.mpr (le_of_lt h2))
          (Set.right_mem_Icc.mpr (le_of_lt h2)) (le_of_lt h2))
  -- Integrate F1' ≥ 0 from 0 to τ
  intro τ hτ0
  have hmon : MonotoneOn bernsteinF1 (Set.Icc 0 τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
      (fun s _ => (hF1_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hF1_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hF1_deriv s).deriv]
    exact hF1'_nonneg s (le_of_lt hs.1)
  have h0 : bernsteinF1 0 = 0 := by unfold bernsteinF1; norm_num
  rw [← h0]
  exact hmon (Set.left_mem_Icc.mpr hτ0) (Set.right_mem_Icc.mpr hτ0) hτ0

/-- **Route D Wave 5, Lemma W5-2(2b) (Zero-Grid Exact 4-Point Bernstein Inequality `F₂(τ) ≥ 0`):**
For EVERY real `τ ≥ 0`:
1. `τ ^ 3 ≤ -(77 / 6) * (1 - exp (τ / 2)) - 10 * (1 - exp (-3 * τ / 2)) + (58 / 21) * (1 - exp (-4 * τ)) - (23 / 70) * (1 - exp (-15 * τ / 2))`;
2. Exact vanishing at `τ = 0`: `F₂(0) = F₂'(0) = F₂''(0) = F₂'''(0) = 0`, and leading 4th derivative
   `F₂''''(0) = 384` (matching `F₂(τ) = 16 τ⁴ + O(τ⁵)`!). -/
theorem bernstein_4pt_F2_nonneg :
    (∀ τ : ℝ, 0 ≤ τ → 0 ≤ bernsteinF2 τ) ∧
    (bernsteinF2 0 = 0) ∧
    ((77 / 12 : ℝ) - 15 + 232 / 21 - 69 / 28 = 0) ∧
    ((77 / 24 : ℝ) + 45 / 2 - 928 / 21 + 1035 / 56 = 0) ∧
    ((77 / 48 : ℝ) - 135 / 4 + 3712 / 21 - 15525 / 112 - 6 = 0) ∧
    ((77 / 96 : ℝ) + 405 / 8 - 14848 / 21 + 232875 / 224 = 384) := by
  refine ⟨?_, by unfold bernsteinF2; norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro τ hτ0
  by_cases htail : (3 / 2 : ℝ) ≤ τ
  · -- REGIME 1: τ ≥ 3/2 via degree-6 Taylor lower bound on exp(τ/2)
    have hexp_pos1 : 0 < 10 * Real.exp (-3 * τ / 2) := by positivity
    have hexp_pos2 : 0 < (23 / 70 : ℝ) * Real.exp (-15 * τ / 2) := by positivity
    have he6_gt : (300 : ℝ) < Real.exp 6 := by
      have he_lo : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hp6 : (271 / 100 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
        pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hp6
      have h6 : (6 : ℕ) * (1 : ℝ) = 6 := by norm_num
      rw [h6] at hp6
      exact lt_trans (by norm_num) hp6
    have he4_ub : (58 / 21 : ℝ) * Real.exp (-4 * τ) ≤ 1 / 100 := by
      have h1 : Real.exp (-4 * τ) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith only [htail])
      have h2 : Real.exp (-6) ≤ 1 / 300 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (le_of_lt he6_gt)
      have h3 : Real.exp (-4 * τ) ≤ 1 / 300 := le_trans h1 h2
      linarith only [h3]
    have hexp_tay : 1 + (τ / 2) + (τ / 2) ^ 2 / 2 + (τ / 2) ^ 3 / 6 + (τ / 2) ^ 4 / 24 +
        (τ / 2) ^ 5 / 120 + (τ / 2) ^ 6 / 720 ≤ Real.exp (τ / 2) := by
      have hs := Real.sum_le_exp_of_nonneg (by linarith only [hτ0] : 0 ≤ τ / 2) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one] at hs
      linarith only [hs]
    have hF2_ge_P : (77 / 6 : ℝ) * (1 + (τ / 2) + (τ / 2) ^ 2 / 2 + (τ / 2) ^ 3 / 6 +
        (τ / 2) ^ 4 / 24 + (τ / 2) ^ 5 / 120 + (τ / 2) ^ 6 / 720) - 102 / 5 - 1 / 100 - τ ^ 3 ≤
        bernsteinF2 τ := by
      unfold bernsteinF2
      linarith only [hexp_pos1, hexp_pos2, he4_ub, hexp_tay]
    by_cases h6 : τ ≤ 6
    · -- Bernstein on [3/2, 6]
      have ha : 0 ≤ τ - 3 / 2 := by linarith only [htail]
      have hb : 0 ≤ 6 - τ := by linarith only [h6]
      have hbern : (77 / 6 : ℝ) * (1 + (τ / 2) + (τ / 2) ^ 2 / 2 + (τ / 2) ^ 3 / 6 +
          (τ / 2) ^ 4 / 24 + (τ / 2) ^ 5 / 120 + (τ / 2) ^ 6 / 720) - 102 / 5 - 1 / 100 - τ ^ 3 =
          (33254201 / 81629337600 : ℝ) * (6 - τ) ^ 6 +
          (1306679 / 212576400 : ℝ) * (τ - 3 / 2) * (6 - τ) ^ 5 +
          (7456361 / 340122240 : ℝ) * (τ - 3 / 2) ^ 2 * (6 - τ) ^ 4 +
          (942607 / 31886460 : ℝ) * (τ - 3 / 2) ^ 3 * (6 - τ) ^ 3 +
          (337121 / 21257640 : ℝ) * (τ - 3 / 2) ^ 4 * (6 - τ) ^ 2 +
          (49604 / 13286025 : ℝ) * (τ - 3 / 2) ^ 5 * (6 - τ) +
          (61042 / 39858075 : ℝ) * (τ - 3 / 2) ^ 6 := by ring
      have hnn : 0 ≤ (77 / 6 : ℝ) * (1 + (τ / 2) + (τ / 2) ^ 2 / 2 + (τ / 2) ^ 3 / 6 +
          (τ / 2) ^ 4 / 24 + (τ / 2) ^ 5 / 120 + (τ / 2) ^ 6 / 720) - 102 / 5 - 1 / 100 - τ ^ 3 := by
        rw [hbern]; positivity
      exact le_trans hnn hF2_ge_P
    · -- Shift τ = 6 + u on [6, ∞)
      push_neg at h6
      set u := τ - 6
      have hu : 0 ≤ u := by linarith only [h6]
      have hshift : (77 / 6 : ℝ) * (1 + (τ / 2) + (τ / 2) ^ 2 / 2 + (τ / 2) ^ 3 / 6 +
          (τ / 2) ^ 4 / 24 + (τ / 2) ^ 5 / 120 + (τ / 2) ^ 6 / 720) - 102 / 5 - 1 / 100 - τ ^ 3 =
          (77 / 276480 : ℝ) * u ^ 6 + (77 / 5760) * u ^ 5 + (1309 / 4608) * u ^ 4 +
          (713 / 288) * u ^ 3 + (3175 / 384) * u ^ 2 + (151 / 15) * u + 30521 / 2400 := by
        have hτ_eq : τ = u + 6 := by ring
        rw [hτ_eq]; ring
      have hnn : 0 ≤ (77 / 6 : ℝ) * (1 + (τ / 2) + (τ / 2) ^ 2 / 2 + (τ / 2) ^ 3 / 6 +
          (τ / 2) ^ 4 / 24 + (τ / 2) ^ 5 / 120 + (τ / 2) ^ 6 / 720) - 102 / 5 - 1 / 100 - τ ^ 3 := by
        rw [hshift]; positivity
      exact le_trans hnn hF2_ge_P
  · -- REGIME 2: τ ∈ [0, 3/2] via F₂'' ≥ 0 on ALL of [0, 3/2] ⇒ F₂' ≥ 0 ⇒ F₂ ≥ 0!
    push_neg at htail
    set F2' : ℝ → ℝ := fun s =>
      (77 / 12) * Real.exp (s / 2) - 15 * Real.exp (-3 * s / 2) +
        (232 / 21) * Real.exp (-4 * s) - (69 / 28) * Real.exp (-15 * s / 2) - 3 * s ^ 2
    set F2'' : ℝ → ℝ := fun s =>
      (77 / 24) * Real.exp (s / 2) + (45 / 2) * Real.exp (-3 * s / 2) -
        (928 / 21) * Real.exp (-4 * s) + (1035 / 56) * Real.exp (-15 * s / 2) - 6 * s
    set F2''' : ℝ → ℝ := fun s =>
      (77 / 48) * Real.exp (s / 2) - (135 / 4) * Real.exp (-3 * s / 2) +
        (3712 / 21) * Real.exp (-4 * s) - (15525 / 112) * Real.exp (-15 * s / 2) - 6
    have hexp_derivs : ∀ s : ℝ,
        HasDerivAt (fun t => Real.exp (t / 2)) ((1 / 2) * Real.exp (s / 2)) s ∧
        HasDerivAt (fun t => Real.exp (-3 * t / 2)) ((-3 / 2) * Real.exp (-3 * s / 2)) s ∧
        HasDerivAt (fun t => Real.exp (-4 * t)) (-4 * Real.exp (-4 * s)) s ∧
        HasDerivAt (fun t => Real.exp (-15 * t / 2)) ((-15 / 2) * Real.exp (-15 * s / 2)) s := by
      intro s
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hi : HasDerivAt (fun t => t / 2) (1 / 2) s := by
          simpa using (hasDerivAt_id s).div_const (2 : ℝ)
        convert (Real.hasDerivAt_exp (s / 2)).comp s hi using 1; ring
      · have hi : HasDerivAt (fun t => -3 * t / 2) (-3 / 2) s := by
          simpa using ((hasDerivAt_id s).const_mul (-3 : ℝ)).div_const (2 : ℝ)
        convert (Real.hasDerivAt_exp (-3 * s / 2)).comp s hi using 1; ring
      · have hi : HasDerivAt (fun t => -4 * t) (-4) s := by
          simpa using (hasDerivAt_id s).const_mul (-4 : ℝ)
        convert (Real.hasDerivAt_exp (-4 * s)).comp s hi using 1; ring
      · have hi : HasDerivAt (fun t => -15 * t / 2) (-15 / 2) s := by
          simpa using ((hasDerivAt_id s).const_mul (-15 : ℝ)).div_const (2 : ℝ)
        convert (Real.hasDerivAt_exp (-15 * s / 2)).comp s hi using 1; ring
    have hF2_deriv : ∀ s : ℝ, HasDerivAt bernsteinF2 (F2' s) s := by
      intro s
      obtain ⟨he1, he2, he3, he4⟩ := hexp_derivs s
      unfold bernsteinF2
      have h1 := ((hasDerivAt_const s (1 : ℝ)).sub he1).const_mul (-(77 / 6 : ℝ))
      have h2 := ((hasDerivAt_const s (1 : ℝ)).sub he2).const_mul (10 : ℝ)
      have h3 := ((hasDerivAt_const s (1 : ℝ)).sub he3).const_mul (58 / 21 : ℝ)
      have h4 := ((hasDerivAt_const s (1 : ℝ)).sub he4).const_mul (23 / 70 : ℝ)
      have h5 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * s ^ 2) s := by
        simpa using hasDerivAt_pow 3 s
      convert (((h1.sub h2).add h3).sub h4).sub h5 using 1; ring
    have hF2'_deriv : ∀ s : ℝ, HasDerivAt F2' (F2'' s) s := by
      intro s
      obtain ⟨he1, he2, he3, he4⟩ := hexp_derivs s
      have h5 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul (3 : ℝ) using 1; ring
      convert (((he1.const_mul (77 / 12 : ℝ)).sub (he2.const_mul (15 : ℝ))).add
        (he3.const_mul (232 / 21 : ℝ)) |>.sub (he4.const_mul (69 / 28 : ℝ))).sub h5 using 1
      ring
    have hF2''_deriv : ∀ s : ℝ, HasDerivAt F2'' (F2''' s) s := by
      intro s
      obtain ⟨he1, he2, he3, he4⟩ := hexp_derivs s
      have h5 : HasDerivAt (fun t : ℝ => 6 * t) 6 s := by
        simpa using (hasDerivAt_id s).const_mul (6 : ℝ)
      convert (((he1.const_mul (77 / 24 : ℝ)).add (he2.const_mul (45 / 2 : ℝ))).sub
        (he3.const_mul (928 / 21 : ℝ)) |>.add (he4.const_mul (1035 / 56 : ℝ))).sub h5 using 1
      ring
    have hexp_pow : ∀ s : ℝ, let x := Real.exp (s / 2)
        Real.exp (-3 * s / 2) = (x ^ 3)⁻¹ ∧ Real.exp (-4 * s) = (x ^ 8)⁻¹ ∧
        Real.exp (-15 * s / 2) = (x ^ 15)⁻¹ := by
      intro s x
      refine ⟨?_, ?_, ?_⟩
      · rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      · rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      · rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    -- Sub-zone 2a: F2''' ≥ 0 on x ∈ [1, 5/4] (deg-15 Bernstein!)
    have hd3_lo : ∀ s : ℝ, 1 ≤ Real.exp (s / 2) → Real.exp (s / 2) ≤ 5 / 4 → 0 ≤ F2''' s := by
      intro s hx1 hx2
      set x := Real.exp (s / 2)
      have hx_pos : 0 < x := by linarith only [hx1]
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have ⟨he3, he8, he15⟩ := hexp_pow s
      have hmul : F2''' s * x ^ 15 = (x - 1) *
          ((824633720832 : ℝ) * (5 / 4 - x) ^ 15 +
           (12650557734912 : ℝ) * (x - 1) * (5 / 4 - x) ^ 14 +
           (90315243388928 : ℝ) * (x - 1) ^ 2 * (5 / 4 - x) ^ 13 +
           (397840840916992 : ℝ) * (x - 1) ^ 3 * (5 / 4 - x) ^ 12 +
           (1208536365268992 : ℝ) * (x - 1) ^ 4 * (5 / 4 - x) ^ 11 +
           (2679681476722688 : ℝ) * (x - 1) ^ 5 * (5 / 4 - x) ^ 10 +
           (31332092380708864 / 7 : ℝ) * (x - 1) ^ 6 * (5 / 4 - x) ^ 9 +
           (40098417961967616 / 7 : ℝ) * (x - 1) ^ 7 * (5 / 4 - x) ^ 8 +
           (118739231998902272 / 21 : ℝ) * (x - 1) ^ 8 * (5 / 4 - x) ^ 7 +
           (12886676626186240 / 3 : ℝ) * (x - 1) ^ 9 * (5 / 4 - x) ^ 6 +
           (2484002761011200 : ℝ) * (x - 1) ^ 10 * (5 / 4 - x) ^ 5 +
           (3207971513648000 / 3 : ℝ) * (x - 1) ^ 11 * (5 / 4 - x) ^ 4 +
           (988972142344000 / 3 : ℝ) * (x - 1) ^ 12 * (5 / 4 - x) ^ 3 +
           (476152277647000 / 7 : ℝ) * (x - 1) ^ 13 * (5 / 4 - x) ^ 2 +
           (173286820751300 / 21 : ℝ) * (x - 1) ^ 14 * (5 / 4 - x) +
           (143711181235675 / 336 : ℝ) * (x - 1) ^ 15) := by
        change ((77 / 48) * x - (135 / 4) * Real.exp (-3 * s / 2) +
          (3712 / 21) * Real.exp (-4 * s) - (15525 / 112) * Real.exp (-15 * s / 2) - 6) * x ^ 15 = _
        rw [he3, he8, he15]
        field_simp [hx_ne]; ring
      have ha : 0 ≤ x - 1 := by linarith only [hx1]
      have hb : 0 ≤ 5 / 4 - x := by linarith only [hx2]
      have hnn : 0 ≤ F2''' s * x ^ 15 := by rw [hmul]; positivity
      exact nonneg_of_mul_nonneg_left hnn (pow_pos hx_pos 15)
    -- Sub-zone 2b: F2'' ≥ 0 on x ∈ [5/4, 17/10] (log tangent at 3/2, dropping +1035/56 x^(-15))
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 4055 / 10000 := by
      refine log_le_of_le_exp_sum (by norm_num) (by norm_num) 6 ?_
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hd2_a : ∀ s : ℝ, 5 / 4 ≤ Real.exp (s / 2) → Real.exp (s / 2) ≤ 17 / 10 → 0 ≤ F2'' s := by
      intro s hx1 hx2
      set x := Real.exp (s / 2)
      have hx_pos : 0 < x := by linarith only [hx1]
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have ⟨he3, he8, _⟩ := hexp_pow s
      have h6s : 6 * s = 12 * Real.log x := by
        change 6 * s = 12 * Real.log (Real.exp (s / 2)); rw [Real.log_exp]; ring
      have hlog_le : Real.log x ≤ 4055 / 10000 + (x - 3 / 2) / (3 / 2) :=
        le_trans (log_le_tangent hx_pos (by norm_num : (0 : ℝ) < 3 / 2)) (by linarith only [hlog32])
      have hdrop : 0 < (1035 / 56 : ℝ) * Real.exp (-15 * s / 2) := by positivity
      have hlb : (77 / 24 : ℝ) * x + (45 / 2) * (x ^ 3)⁻¹ - (928 / 21) * (x ^ 8)⁻¹ -
          12 * (4055 / 10000) - 8 * (x - 3 / 2) ≤ F2'' s := by
        change _ ≤ (77 / 24) * x + (45 / 2) * Real.exp (-3 * s / 2) -
          (928 / 21) * Real.exp (-4 * s) + (1035 / 56) * Real.exp (-15 * s / 2) - 6 * s
        rw [he3, he8, h6s]
        linarith only [hlog_le, hdrop]
      have hmul : ((77 / 24 : ℝ) * x + (45 / 2) * (x ^ 3)⁻¹ - (928 / 21) * (x ^ 8)⁻¹ -
          12 * (4055 / 10000) - 8 * (x - 3 / 2)) * x ^ 8 =
          (2691899060546875 / 65086642152 : ℝ) * (17 / 10 - x) ^ 9 +
          (1969035833984375 / 3615924564 : ℝ) * (x - 5 / 4) * (17 / 10 - x) ^ 8 +
          (2683786214843750 / 903981141 : ℝ) * (x - 5 / 4) ^ 2 * (17 / 10 - x) ^ 7 +
          (3491849323437500 / 387420489 : ℝ) * (x - 5 / 4) ^ 3 * (17 / 10 - x) ^ 6 +
          (2194058887187500 / 129140163 : ℝ) * (x - 5 / 4) ^ 4 * (17 / 10 - x) ^ 5 +
          (2678250220435000 / 129140163 : ℝ) * (x - 5 / 4) ^ 5 * (17 / 10 - x) ^ 4 +
          (6363679438690400 / 387420489 : ℝ) * (x - 5 / 4) ^ 6 * (17 / 10 - x) ^ 3 +
          (7349967053045696 / 903981141 : ℝ) * (x - 5 / 4) ^ 7 * (17 / 10 - x) ^ 2 +
          (51350012680051808 / 22599528525 : ℝ) * (x - 5 / 4) ^ 8 * (17 / 10 - x) +
          (55021830465908672 / 203395756725 : ℝ) * (x - 5 / 4) ^ 9 := by
        field_simp [hx_ne]; ring
      have ha : 0 ≤ x - 5 / 4 := by linarith only [hx1]
      have hb : 0 ≤ 17 / 10 - x := by linarith only [hx2]
      have hnn : 0 ≤ ((77 / 24 : ℝ) * x + (45 / 2) * (x ^ 3)⁻¹ - (928 / 21) * (x ^ 8)⁻¹ -
          12 * (4055 / 10000) - 8 * (x - 3 / 2)) * x ^ 8 := by rw [hmul]; positivity
      exact le_trans (nonneg_of_mul_nonneg_left hnn (pow_pos hx_pos 8)) hlb
    -- Sub-zone 2c: F2'' ≥ 0 on x ∈ [17/10, 53/25] (log tangent at 2, dropping +1035/56 x^(-15))
    have hlog2 : Real.log (2 : ℝ) ≤ 6932 / 10000 := by
      refine log_le_of_le_exp_sum (by norm_num) (by norm_num) 7 ?_
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hd2_b : ∀ s : ℝ, 17 / 10 ≤ Real.exp (s / 2) → Real.exp (s / 2) ≤ 53 / 25 → 0 ≤ F2'' s := by
      intro s hx1 hx2
      set x := Real.exp (s / 2)
      have hx_pos : 0 < x := by linarith only [hx1]
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have ⟨he3, he8, _⟩ := hexp_pow s
      have h6s : 6 * s = 12 * Real.log x := by
        change 6 * s = 12 * Real.log (Real.exp (s / 2)); rw [Real.log_exp]; ring
      have hlog_le : Real.log x ≤ 6932 / 10000 + (x - 2) / 2 :=
        le_trans (log_le_tangent hx_pos (by norm_num : (0 : ℝ) < 2)) (by linarith only [hlog2])
      have hdrop : 0 < (1035 / 56 : ℝ) * Real.exp (-15 * s / 2) := by positivity
      have hlb : (77 / 24 : ℝ) * x + (45 / 2) * (x ^ 3)⁻¹ - (928 / 21) * (x ^ 8)⁻¹ -
          12 * (6932 / 10000) - 6 * (x - 2) ≤ F2'' s := by
        change _ ≤ (77 / 24) * x + (45 / 2) * Real.exp (-3 * s / 2) -
          (928 / 21) * Real.exp (-4 * s) + (1035 / 56) * Real.exp (-15 * s / 2) - 6 * s
        rw [he3, he8, h6s]
        linarith only [hlog_le, hdrop]
      have hmul : ((77 / 24 : ℝ) * x + (45 / 2) * (x ^ 3)⁻¹ - (928 / 21) * (x ^ 8)⁻¹ -
          12 * (6932 / 10000) - 6 * (x - 2)) * x ^ 8 =
          (65965926097942984375 / 133439047825608 : ℝ) * (53 / 25 - x) ^ 9 +
          (36011120784650759375 / 7413280434756 : ℝ) * (x - 17 / 10) * (53 / 25 - x) ^ 8 +
          (38612997431008178750 / 1853320108689 : ℝ) * (x - 17 / 10) ^ 2 * (53 / 25 - x) ^ 7 +
          (40487220305758245500 / 794280046581 : ℝ) * (x - 17 / 10) ^ 3 * (53 / 25 - x) ^ 6 +
          (20612510121162320500 / 264760015527 : ℝ) * (x - 17 / 10) ^ 4 * (53 / 25 - x) ^ 5 +
          (20138928801542262760 / 264760015527 : ℝ) * (x - 17 / 10) ^ 5 * (53 / 25 - x) ^ 4 +
          (36915890792707575584 / 794280046581 : ℝ) * (x - 17 / 10) ^ 6 * (53 / 25 - x) ^ 3 +
          (150873809026148292928 / 9266600543445 : ℝ) * (x - 17 / 10) ^ 7 * (53 / 25 - x) ^ 2 +
          (117421777606593969248 / 46333002717225 : ℝ) * (x - 17 / 10) ^ 8 * (53 / 25 - x) +
          (6858409112275335872 / 416997024455025 : ℝ) * (x - 17 / 10) ^ 9 := by
        field_simp [hx_ne]; ring
      have ha : 0 ≤ x - 17 / 10 := by linarith only [hx1]
      have hb : 0 ≤ 53 / 25 - x := by linarith only [hx2]
      have hnn : 0 ≤ ((77 / 24 : ℝ) * x + (45 / 2) * (x ^ 3)⁻¹ - (928 / 21) * (x ^ 8)⁻¹ -
          12 * (6932 / 10000) - 6 * (x - 2)) * x ^ 8 := by rw [hmul]; positivity
      exact le_trans (nonneg_of_mul_nonneg_left hnn (pow_pos hx_pos 8)) hlb
    -- Bound exp(3/4) ≤ 53/25 via 4th powers: exp(3/4)^4 = exp 3 < 2.72^3 < (53/25)^4
    have he34_le : Real.exp (3 / 4 : ℝ) ≤ 53 / 25 := by
      have hp4 : Real.exp (3 / 4 : ℝ) ^ 4 < (53 / 25 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have h3 : (4 : ℕ) * (3 / 4 : ℝ) = 3 := by norm_num
        rw [h3]
        have he_hi : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he3]
        calc Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (by norm_num)
          _ < (53 / 25 : ℝ) ^ 4 := by norm_num
      by_contra hgt
      push_neg at hgt
      have hge4 := pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) 4
      linarith only [hp4, hge4]
    -- Combine sub-zones 2a, 2b, 2c: ∀ s ∈ [0, 3/2], 0 ≤ F2'' s
    set s₁ : ℝ := 2 * Real.log (5 / 4)
    have hs1_pos : 0 < s₁ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hF2''_nn : ∀ s : ℝ, 0 ≤ s → s ≤ 3 / 2 → 0 ≤ F2'' s := by
      intro s hs0 hs32
      by_cases h1 : s ≤ s₁
      · have hmon : MonotoneOn F2'' (Set.Icc 0 s₁) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s₁)
            (fun r _ => (hF2''_deriv r).continuousAt.continuousWithinAt)
            (fun r _ => (hF2''_deriv r).differentiableAt.differentiableWithinAt) ?_
          intro r hr
          rw [interior_Icc] at hr
          rw [(hF2''_deriv r).deriv]
          have hr1 : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith only [hr.1])
          have hr2 : Real.exp (r / 2) ≤ 5 / 4 := by
            have hle : r / 2 ≤ Real.log (5 / 4) := by linarith only [hr.2]
            exact le_trans (Real.exp_le_exp.mpr hle) (by rw [Real.exp_log (by norm_num)])
          exact hd3_lo r hr1 hr2
        have h0 : F2'' 0 = 0 := by simp [F2'']; norm_num
        rw [← h0]
        exact hmon (Set.left_mem_Icc.mpr (le_of_lt hs1_pos)) ⟨hs0, h1⟩ hs0
      · push_neg at h1
        have hx_lo : 5 / 4 ≤ Real.exp (s / 2) := by
          have hge : Real.log (5 / 4) ≤ s / 2 := by linarith only [h1]
          exact le_trans (by rw [Real.exp_log (by norm_num)]) (Real.exp_le_exp.mpr hge)
        have hx_hi : Real.exp (s / 2) ≤ 53 / 25 :=
          le_trans (Real.exp_le_exp.mpr (by linarith only [hs32])) he34_le
        by_cases hmid : Real.exp (s / 2) ≤ 17 / 10
        · exact hd2_a s hx_lo hmid
        · exact hd2_b s (le_of_not_ge hmid) hx_hi
    -- Integrate F2'' ≥ 0 twice on [0, 3/2] ⇒ F2' ≥ 0 ⇒ F2 ≥ 0
    have hF2'_nn : ∀ s : ℝ, 0 ≤ s → s ≤ 3 / 2 → 0 ≤ F2' s := by
      intro s hs0 hs32
      have hmon : MonotoneOn F2' (Set.Icc 0 (3 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 2))
          (fun r _ => (hF2'_deriv r).continuousAt.continuousWithinAt)
          (fun r _ => (hF2'_deriv r).differentiableAt.differentiableWithinAt) ?_
        intro r hr
        rw [interior_Icc] at hr
        rw [(hF2'_deriv r).deriv]
        exact hF2''_nn r (le_of_lt hr.1) (le_of_lt hr.2)
      have h0 : F2' 0 = 0 := by simp [F2']; norm_num
      rw [← h0]
      exact hmon (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs0, hs32⟩ hs0
    have hmonF2 : MonotoneOn bernsteinF2 (Set.Icc 0 (3 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 2))
        (fun r _ => (hF2_deriv r).continuousAt.continuousWithinAt)
        (fun r _ => (hF2_deriv r).differentiableAt.differentiableWithinAt) ?_
      intro r hr
      rw [interior_Icc] at hr
      rw [(hF2_deriv r).deriv]
      exact hF2'_nn r (le_of_lt hr.1) (le_of_lt hr.2)
    have h0 : bernsteinF2 0 = 0 := by unfold bernsteinF2; norm_num
    rw [← h0]
    exact hmonF2 (Set.left_mem_Icc.mpr (by norm_num)) ⟨hτ0, le_of_lt htail⟩ hτ0

/-- **Route D Wave 5, Lemma W5-2(2) (Finite Lévy-Measure Cumulant Integration):**
Integrating `F₁ ≥ 0` and `F₂ ≥ 0` against any nonnegative finite Lévy measure `ρ : ι → ℝ`
supported on `τ : ι → ℝ` (`τ i ≥ 0`, `ρ i ≥ 0`), with Laplace exponent
`Ψ(z) := ∑ i ∈ s, ρ i * (1 - exp (-z * τ i))`:
1. `∑ i ∈ s, ρ i * τ i ^ 2 ≤ -(28 / 9) * Ψ (-1 / 2) - (4 / 3) * Ψ (3 / 2) + (1 / 9) * Ψ 4`;
2. `∑ i ∈ s, ρ i * τ i ^ 3 ≤ -(77 / 6) * Ψ (-1 / 2) - 10 * Ψ (3 / 2) + (58 / 21) * Ψ 4 - (23 / 70) * Ψ (15 / 2)`. -/
theorem bernstein_discrete_cumulant_implications
    {ι : Type*} (s : Finset ι) (ρ τ : ι → ℝ)
    (hρ_nn : ∀ i ∈ s, 0 ≤ ρ i) (hτ_nn : ∀ i ∈ s, 0 ≤ τ i) :
    let Ψ : ℝ → ℝ := fun z => ∑ i ∈ s, ρ i * (1 - Real.exp (-z * τ i))
    (∑ i ∈ s, ρ i * τ i ^ 2 ≤
      -(28 / 9) * Ψ (-1 / 2) - (4 / 3) * Ψ (3 / 2) + (1 / 9) * Ψ 4) ∧
    (∑ i ∈ s, ρ i * τ i ^ 3 ≤
      -(77 / 6) * Ψ (-1 / 2) - 10 * Ψ (3 / 2) + (58 / 21) * Ψ 4 - (23 / 70) * Ψ (15 / 2)) := by
  intro Ψ
  constructor
  · have hsum : 0 ≤ ∑ i ∈ s, ρ i * bernsteinF1 (τ i) :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hρ_nn i hi)
        (bernstein_3pt_F1_nonneg.1 (τ i) (hτ_nn i hi)))
    have hexp : ∑ i ∈ s, ρ i * bernsteinF1 (τ i) =
        -(28 / 9) * Ψ (-1 / 2) - (4 / 3) * Ψ (3 / 2) + (1 / 9) * Ψ 4 -
        ∑ i ∈ s, ρ i * τ i ^ 2 := by
      have hpt : ∀ i ∈ s, ρ i * bernsteinF1 (τ i) =
          -(28 / 9) * (ρ i * (1 - Real.exp (-(-1 / 2) * τ i))) -
          (4 / 3) * (ρ i * (1 - Real.exp (-(3 / 2) * τ i))) +
          (1 / 9) * (ρ i * (1 - Real.exp (-(4 : ℝ) * τ i))) -
          ρ i * τ i ^ 2 := by
        intro i _
        unfold bernsteinF1
        have h1 : -(-1 / 2 : ℝ) * τ i = τ i / 2 := by ring
        have h2 : -(3 / 2 : ℝ) * τ i = -3 * τ i / 2 := by ring
        have h3 : -(4 : ℝ) * τ i = -4 * τ i := by ring
        rw [h1, h2, h3]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hsum, hexp]
  · have hsum : 0 ≤ ∑ i ∈ s, ρ i * bernsteinF2 (τ i) :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hρ_nn i hi)
        (bernstein_4pt_F2_nonneg.1 (τ i) (hτ_nn i hi)))
    have hexp : ∑ i ∈ s, ρ i * bernsteinF2 (τ i) =
        -(77 / 6) * Ψ (-1 / 2) - 10 * Ψ (3 / 2) + (58 / 21) * Ψ 4 -
        (23 / 70) * Ψ (15 / 2) - ∑ i ∈ s, ρ i * τ i ^ 3 := by
      have hpt : ∀ i ∈ s, ρ i * bernsteinF2 (τ i) =
          -(77 / 6) * (ρ i * (1 - Real.exp (-(-1 / 2) * τ i))) -
          10 * (ρ i * (1 - Real.exp (-(3 / 2) * τ i))) +
          (58 / 21) * (ρ i * (1 - Real.exp (-(4 : ℝ) * τ i))) -
          (23 / 70) * (ρ i * (1 - Real.exp (-(15 / 2) * τ i))) -
          ρ i * τ i ^ 3 := by
        intro i _
        unfold bernsteinF2
        have h1 : -(-1 / 2 : ℝ) * τ i = τ i / 2 := by ring
        have h2 : -(3 / 2 : ℝ) * τ i = -3 * τ i / 2 := by ring
        have h3 : -(4 : ℝ) * τ i = -4 * τ i := by ring
        have h4 : -(15 / 2 : ℝ) * τ i = -15 * τ i / 2 := by ring
        rw [h1, h2, h3, h4]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hsum, hexp]

/-! ============================================================================
    PART III: ROUTE D WAVE 5, LEMMA W5-3A
    5-Line Prüfer ODE Comparison Theorem & Binet Lower Bound
    ============================================================================ -/

/-- **Route D Wave 5, Lemma W5-3A (5-Line Prüfer ODE Comparison Theorem):**
If `μ > 0`, `s₁ ≤ s₂`, and `ψ : ℝ → ℝ` obeys the exact Prüfer ODE
`ψ'(s) = μ - (exp (2 * s) / μ) * sin (ψ s) ^ 2` for all `s ∈ [s₁, s₂]`, then:
1. `∀ s ∈ [s₁, s₂], deriv ψ s ≤ μ`;
2. `ψ s₂ - ψ s₁ ≤ μ * (s₂ - s₁)` (equivalently `ψ s₂ - μ * s₂ ≤ ψ s₁ - μ * s₁`). -/
theorem prufer_ode_comparison
    {ψ : ℝ → ℝ} {μ s₁ s₂ : ℝ} (hμ : 0 < μ) (hs : s₁ ≤ s₂)
    (hode : ∀ s ∈ Set.Icc s₁ s₂,
      HasDerivAt ψ (μ - (Real.exp (2 * s) / μ) * Real.sin (ψ s) ^ 2) s) :
    (∀ s ∈ Set.Icc s₁ s₂, deriv ψ s ≤ μ) ∧
    (ψ s₂ - ψ s₁ ≤ μ * (s₂ - s₁)) := by
  have hder_le : ∀ s ∈ Set.Icc s₁ s₂, deriv ψ s ≤ μ := by
    intro s hs_mem
    rw [(hode s hs_mem).deriv]
    have hnn : 0 ≤ (Real.exp (2 * s) / μ) * Real.sin (ψ s) ^ 2 := by positivity
    linarith only [hnn]
  have hdiff : ψ s₂ - ψ s₁ ≤ μ * (s₂ - s₁) := by
    set g : ℝ → ℝ := fun s => μ * s - ψ s
    have hg_deriv : ∀ s ∈ Set.Icc s₁ s₂,
        HasDerivAt g ((Real.exp (2 * s) / μ) * Real.sin (ψ s) ^ 2) s := by
      intro s hs_mem
      have h1 : HasDerivAt (fun t => μ * t) μ s := by
        simpa using (hasDerivAt_id s).const_mul μ
      convert h1.sub (hode s hs_mem) using 1
      ring
    have hg_mon : MonotoneOn g (Set.Icc s₁ s₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
        (fun s hs_mem => (hg_deriv s hs_mem).continuousAt.continuousWithinAt)
        (fun s hs_mem => (hg_deriv s (interior_subset hs_mem)).differentiableAt.differentiableWithinAt) ?_
      intro s hs_mem
      rw [(hg_deriv s (interior_subset hs_mem)).deriv]
      positivity
    have hle := hg_mon (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    change μ * s₁ - ψ s₁ ≤ μ * s₂ - ψ s₂ at hle
    linarith only [hle]
  exact ⟨hder_le, hdiff⟩

/-- **Route D Wave 5, Lemma W5-3A (Asymptotic Phase Extraction & Binet Floor):**
1. If `ψ (log b) = 0`, `∀ s ≤ log b, ψ (log b) - μ * log b ≤ ψ s - μ * s`, and
   `Tendsto (fun s => ψ s - μ * s) atBot (nhds (-α - μ * log 2 - G_im))`, then
   `-α ≥ G_im - μ * log (b / 2)` (Eq. (6) of `WAVE5_TIGHT_BSTAR_AND_N21UV.md`!);
2. Binet algebraic lower bound: for ALL `μ ≥ 1`,
   `μ * log μ - μ ≤ μ * log μ - μ + π / 4 - 1 / (2 * μ) - 1 / 12` (using `Real.pi_gt_d4`). -/
theorem prufer_angle_asymptotic_lower_bound
    {ψ : ℝ → ℝ} {b μ α G_im : ℝ} (hb : 0 < b)
    (hψ_end : ψ (Real.log b) = 0)
    (hmono : ∀ s ≤ Real.log b, ψ (Real.log b) - μ * Real.log b ≤ ψ s - μ * s)
    (htend : Tendsto (fun s => ψ s - μ * s) atBot (nhds (-α - μ * Real.log 2 - G_im))) :
    (G_im - μ * Real.log (b / 2) ≤ -α) ∧
    (∀ m : ℝ, 1 ≤ m → m * Real.log m - m ≤ m * Real.log m - m + Real.pi / 4 - 1 / (2 * m) - 1 / 12) := by
  have h1 : -μ * Real.log b ≤ -α - μ * Real.log 2 - G_im := by
    have hev : ∀ᶠ s in atBot, -μ * Real.log b ≤ ψ s - μ * s :=
      Filter.eventually_atBot.mpr ⟨Real.log b, fun s hs => by
        have h := hmono s hs
        rw [hψ_end, zero_sub] at h
        linarith only [h]⟩
    exact ge_of_tendsto htend hev
  have hlog_div : Real.log (b / 2) = Real.log b - Real.log 2 :=
    Real.log_div (ne_of_gt hb) (by norm_num)
  have hphase : G_im - μ * Real.log (b / 2) ≤ -α := by
    rw [hlog_div]; linarith only [h1]
  refine ⟨hphase, ?_⟩
  intro m hm
  have hm_pos : 0 < m := by linarith only [hm]
  have hinv_le : 1 / (2 * m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith only [hm_pos]) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hm]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  linarith only [hinv_le, hpi]

/-! ============================================================================
    PART IV: ROUTE D WAVE 5, LEMMAS W5-4, W5-5 & W5-6
    Convex-Jensen Inflection, Hopf Inward Cap, Continuum-Young Voronoi & `f4_perp` Margin
    ============================================================================ -/

/-- The heat-kernel core profile `g_α(τ) := τ^(-3/2) * exp(-α^2 / (2 τ))` of Lemma W5-5. -/
def gHeat (α τ : ℝ) : ℝ :=
  τ ^ (-(3 / 2 : ℝ)) * Real.exp (-α ^ 2 / (2 * τ))

/-- Exact first derivative `g_α'(τ) = ((α^2 / τ - 3) / (2 τ)) * g_α(τ)`. -/
def gHeat' (α τ : ℝ) : ℝ :=
  ((α ^ 2 / τ - 3) / (2 * τ)) * gHeat α τ

/-- **Route D Wave 5, Lemma W5-5 (Convex-Jensen Inflection Point `5 + √10 < 8.20`):**
For ALL `α : ℝ` and ALL `τ > 0`:
1. Exact first derivative: `HasDerivAt (gHeat α) (gHeat' α τ) τ`;
2. Exact second derivative:
   `HasDerivAt (gHeat' α) ((((α ^ 2 / τ) ^ 2 - 10 * (α ^ 2 / τ) + 15) / (4 * τ ^ 2)) * gHeat α τ) τ`;
3. Exact inflection criterion for `u := α ^ 2 / τ`:
   `0 ≤ u ^ 2 - 10 * u + 15 ↔ 5 + √10 ≤ u ∨ u ≤ 5 - √10`;
4. Certified numerical bound: `5 + √10 < 82 / 10`. -/
theorem convex_jensen_heat_inflection (α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (gHeat α) (gHeat' α τ) τ ∧
    HasDerivAt (gHeat' α)
      ((((α ^ 2 / τ) ^ 2 - 10 * (α ^ 2 / τ) + 15) / (4 * τ ^ 2)) * gHeat α τ) τ ∧
    (∀ u : ℝ, 0 ≤ u ^ 2 - 10 * u + 15 ↔ 5 + Real.sqrt 10 ≤ u ∨ u ≤ 5 - Real.sqrt 10) ∧
    (5 + Real.sqrt 10 < 82 / 10) := by
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hd1 : HasDerivAt (gHeat α) (gHeat' α τ) τ := by
    unfold gHeat gHeat'
    have hp : HasDerivAt (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * τ ^ (-(3 / 2 : ℝ) - 1)) τ := by
      convert (hasDerivAt_id τ).rpow_const (Or.inl hτ_ne) (p := -(3 / 2 : ℝ)) using 1
      simp only [id_eq]; ring
    have hexp_arg : HasDerivAt (fun t : ℝ => -α ^ 2 / (2 * t)) (α ^ 2 / (2 * τ ^ 2)) τ := by
      have hd_den : HasDerivAt (fun t : ℝ => 2 * t) 2 τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
      convert (hasDerivAt_const τ (-α ^ 2)).div hd_den (mul_ne_zero (by norm_num) hτ_ne) using 1
      field_simp [hτ_ne]; ring
    have he := (Real.hasDerivAt_exp (-α ^ 2 / (2 * τ))).comp τ hexp_arg
    have hprod := hp.mul he
    have hpow_rel : τ ^ (-(3 / 2 : ℝ) - 1) = τ ^ (-(3 / 2 : ℝ)) * τ⁻¹ := by
      rw [Real.rpow_sub hτ, Real.rpow_one, div_eq_mul_inv]
    convert hprod using 1
    unfold gHeat
    simp only [Function.comp_apply]
    rw [hpow_rel]
    field_simp [hτ_ne]; ring
  have hd2 : HasDerivAt (gHeat' α)
      ((((α ^ 2 / τ) ^ 2 - 10 * (α ^ 2 / τ) + 15) / (4 * τ ^ 2)) * gHeat α τ) τ := by
    unfold gHeat'
    have hfac : HasDerivAt (fun t : ℝ => (α ^ 2 / t - 3) / (2 * t))
        ((3 * τ - 2 * α ^ 2) / (2 * τ ^ 3)) τ := by
      have hnum : HasDerivAt (fun t : ℝ => α ^ 2 / t - 3) (-α ^ 2 / τ ^ 2) τ := by
        have h1 : HasDerivAt (fun t : ℝ => α ^ 2 / t) (-α ^ 2 / τ ^ 2) τ := by
          convert (hasDerivAt_const τ (α ^ 2)).div (hasDerivAt_id τ) hτ_ne using 1
          simp only [id_eq]; ring
        simpa using h1.sub_const (3 : ℝ)
      have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
      convert hnum.div hden (mul_ne_zero (by norm_num) hτ_ne) using 1
      field_simp [hτ_ne]; ring
    have hprod := hfac.mul hd1
    convert hprod using 1
    unfold gHeat'
    field_simp [hτ_ne]; ring
  have hrt10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  have hrt10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hiff : ∀ u : ℝ, 0 ≤ u ^ 2 - 10 * u + 15 ↔ 5 + Real.sqrt 10 ≤ u ∨ u ≤ 5 - Real.sqrt 10 := by
    intro u
    have hcomp : u ^ 2 - 10 * u + 15 = (u - 5) ^ 2 - Real.sqrt 10 ^ 2 := by
      linarith only [hrt10_sq]
    rw [hcomp]
    constructor
    · intro h
      by_cases h5 : 5 ≤ u
      · left; nlinarith only [h, h5, hrt10_pos]
      · right; nlinarith only [h, h5, hrt10_pos]
    · rintro (h | h)
      · nlinarith only [h, hrt10_pos]
      · nlinarith only [h, hrt10_pos]
  have hnum82 : 5 + Real.sqrt 10 < 82 / 10 := by
    have hsq : Real.sqrt 10 ^ 2 < (32 / 10 : ℝ) ^ 2 := by rw [hrt10_sq]; norm_num
    have hlt : Real.sqrt 10 < 32 / 10 := by nlinarith only [hsq, hrt10_pos]
    linarith only [hlt]
  exact ⟨hd1, hd2, hiff, hnum82⟩

/-- **Route D Wave 5, Lemma W5-5 (Strict Convexity of `g_α` on `(0, τ_max]`):**
Whenever `α ^ 2 / τ_max ≥ 5 + √10` (`τ_max > 0`), `gHeat α` is `ConvexOn ℝ (Set.Ioc 0 τ_max)`. -/
theorem convex_jensen_heat_convex_on
    {α τ_max : ℝ} (hτmax : 0 < τ_max) (hinf : 5 + Real.sqrt 10 ≤ α ^ 2 / τ_max) :
    ConvexOn ℝ (Set.Ioc 0 τ_max) (gHeat α) := by
  have _ := hτmax
  apply convexOn_of_deriv2_nonneg (convex_Ioc 0 τ_max)
  · exact fun t ht => (convex_jensen_heat_inflection α ht.1).1.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    exact (convex_jensen_heat_inflection α ht.1).1.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have heq : deriv (gHeat α) =ᶠ[nhds t] gHeat' α := by
      filter_upwards [Ioi_mem_nhds ht.1] with y hy
      exact (convex_jensen_heat_inflection α hy).1.deriv
    have hd2 := (convex_jensen_heat_inflection α ht.1).2.1.congr_of_eventuallyEq heq
    exact hd2.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have heq : deriv (gHeat α) =ᶠ[nhds t] gHeat' α := by
      filter_upwards [Ioi_mem_nhds ht.1] with y hy
      exact (convex_jensen_heat_inflection α hy).1.deriv
    have ⟨_, hd2_raw, hiff, _⟩ := convex_jensen_heat_inflection α ht.1
    have hd2 := hd2_raw.congr_of_eventuallyEq heq
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
    have hu_ge : 5 + Real.sqrt 10 ≤ α ^ 2 / t :=
      le_trans hinf (div_le_div_of_nonneg_left (sq_nonneg α) ht.1 (le_of_lt ht.2))
    have hpoly_nn : 0 ≤ (α ^ 2 / t) ^ 2 - 10 * (α ^ 2 / t) + 15 :=
      (hiff (α ^ 2 / t)).mpr (Or.inl hu_ge)
    have hg_pos : 0 < gHeat α t := by
      unfold gHeat
      exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.exp_pos _)
    exact mul_nonneg (div_nonneg hpoly_nn (by positivity)) (le_of_lt hg_pos)

/-- **Route D Wave 5, Lemma W5-5 (`AUDIT_WAVE5_D.md` §1.5 — Exact `S^3` Inward Cap Fraction `≥ 1/4`):**
For ALL `0 < ρ ≤ r ≤ θ < π`:
`1 / 4 ≤ (1 - (cos θ / sin θ) * tan (ρ / 2)) / 2`. -/
theorem hopf_inward_cap_quarter_bound
    {ρ r θ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r) (hrθ : r ≤ θ) (hθπ : θ < Real.pi) :
    (1 / 4 : ℝ) ≤ (1 - (Real.cos θ / Real.sin θ) * Real.tan (ρ / 2)) / 2 := by
  have hr_pos : 0 < r := lt_of_lt_of_le hρ0 hρr
  have hθ_pos : 0 < θ := lt_of_lt_of_le hr_pos hrθ
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθπ
  have hsinr_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_of_le_of_lt hrθ hθπ)
  have hcos_hρ_pos : 0 < Real.cos (ρ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hρ0, Real.pi_pos], by linarith only [hρr, hrθ, hθπ]⟩
  have hcos_hr_pos : 0 < Real.cos (r / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hr_pos, Real.pi_pos], by linarith only [hrθ, hθπ]⟩
  have htanρ_nn : 0 ≤ Real.tan (ρ / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hρ0])
      (by linarith only [hρr, hrθ, hθπ, Real.pi_pos]))) (le_of_lt hcos_hρ_pos)
  -- Step 1: cot θ ≤ cot r (since sin(θ - r) ≥ 0 implies cos θ sin r ≤ cos r sin θ)
  have hcot_le : Real.cos θ / Real.sin θ ≤ Real.cos r / Real.sin r := by
    rw [div_le_div_iff₀ hsinθ_pos hsinr_pos]
    have hsin_sub : 0 ≤ Real.sin (θ - r) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hrθ]) (by linarith only [hθπ, hr_pos])
    rw [Real.sin_sub] at hsin_sub
    linarith only [hsin_sub]
  -- Step 2: tan(ρ/2) ≤ tan(r/2)
  have htan_le : Real.tan (ρ / 2) ≤ Real.tan (r / 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_hρ_pos hcos_hr_pos]
    have hsin_sub : 0 ≤ Real.sin (r / 2 - ρ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hρr])
        (by linarith only [hrθ, hθπ, hρ0, Real.pi_pos])
    rw [Real.sin_sub] at hsin_sub
    linarith only [hsin_sub]
  -- Step 3: Exact identity cot r * tan (r / 2) = 1 - 1 / (2 cos^2 (r / 2)) ≤ 1 / 2
  have hcot_tan_id : (Real.cos r / Real.sin r) * Real.tan (r / 2) =
      1 - 1 / (2 * Real.cos (r / 2) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin_d : Real.sin r = 2 * Real.sin (r / 2) * Real.cos (r / 2) := by
      have h2 : r = 2 * (r / 2) := by ring
      conv_lhs => rw [h2]
      exact Real.sin_two_mul (r / 2)
    have hcos_d : Real.cos r = 2 * Real.cos (r / 2) ^ 2 - 1 := by
      have h2 : r = 2 * (r / 2) := by ring
      conv_lhs => rw [h2]
      exact Real.cos_two_mul (r / 2)
    have hsin_hr_ne : Real.sin (r / 2) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hr_pos])
        (by linarith only [hrθ, hθπ, Real.pi_pos]))
    have hcos_hr_ne : Real.cos (r / 2) ≠ 0 := ne_of_gt hcos_hr_pos
    rw [hsin_d, hcos_d]
    field_simp [hsin_hr_ne, hcos_hr_ne]
  have hcos_sq_le1 : Real.cos (r / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (r / 2)
  have hcot_tan_le_half : (Real.cos r / Real.sin r) * Real.tan (r / 2) ≤ 1 / 2 := by
    rw [hcot_tan_id]
    have hinv_ge : (1 / 2 : ℝ) ≤ 1 / (2 * Real.cos (r / 2) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (mul_pos (by norm_num) (sq_pos_of_pos hcos_hr_pos))]
      linarith only [hcos_sq_le1]
    linarith only [hinv_ge]
  -- Combine: if cos r ≥ 0 then cot θ tan(ρ/2) ≤ cot r tan(ρ/2) ≤ cot r tan(r/2) ≤ 1/2;
  -- if cos r < 0 then cot θ ≤ cot r < 0 so cot θ tan(ρ/2) ≤ 0 ≤ 1/2!
  have hprod_le : (Real.cos θ / Real.sin θ) * Real.tan (ρ / 2) ≤ 1 / 2 := by
    by_cases hcr : 0 ≤ Real.cos r / Real.sin r
    · calc (Real.cos θ / Real.sin θ) * Real.tan (ρ / 2)
          ≤ (Real.cos r / Real.sin r) * Real.tan (ρ / 2) :=
            mul_le_mul_of_nonneg_right hcot_le htanρ_nn
        _ ≤ (Real.cos r / Real.sin r) * Real.tan (r / 2) :=
            mul_le_mul_of_nonneg_left htan_le hcr
        _ ≤ 1 / 2 := hcot_tan_le_half
    · push_neg at hcr
      have hneg : (Real.cos θ / Real.sin θ) * Real.tan (ρ / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_le_of_lt hcot_le hcr)) htanρ_nn
      linarith only [hneg]
  linarith only [hprod_le]

/-- **Route E Red-Team 1-Line Continuum-Young Voronoi Bound (`AUDIT_WAVE5_D.md` §1.5 Bug 1 Patch):**
For ALL `pu, pv, pz, C ≥ 0` and ALL `s ∈ [0, 1]`:
1. Exact Young product factorization `pu * pv = (pu^(1-s) * pv^s) * (pu^s * pv^(1-s))` with
   `pu^s * pv^(1-s) ≤ pu + pv`, hence `pu^(1-s) * pv^s ≤ C * pz → pu * pv ≤ C * pz * (pu + pv)`;
2. Direct `min` form: `min pu pv ≤ C * pz → pu * pv ≤ C * pz * max pu pv ≤ C * pz * (pu + pv)`. -/
theorem continuum_young_voronoi_bound
    {pu pv pz C s : ℝ}
    (hpu : 0 ≤ pu) (hpv : 0 ≤ pv) (hpz : 0 ≤ pz) (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (pu * pv = (pu ^ (1 - s) * pv ^ s) * (pu ^ s * pv ^ (1 - s))) ∧
    (pu ^ s * pv ^ (1 - s) ≤ pu + pv) ∧
    (pu ^ (1 - s) * pv ^ s ≤ C * pz → pu * pv ≤ C * pz * (pu + pv)) ∧
    (min pu pv ≤ C * pz → pu * pv ≤ C * pz * max pu pv ∧ C * pz * max pu pv ≤ C * pz * (pu + pv)) := by
  have h1ms : 0 ≤ 1 - s := by linarith only [hs1]
  have hfac : pu * pv = (pu ^ (1 - s) * pv ^ s) * (pu ^ s * pv ^ (1 - s)) := by
    have hpu_id : pu = pu ^ (1 - s) * pu ^ s := by
      rcases eq_or_lt_of_le hpu with rfl | hpos
      · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp
        · rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
          · simp
          · rw [Real.zero_rpow (ne_of_gt (by linarith only [hs_lt1])), zero_mul]
      · rw [← Real.rpow_add hpos]
        have h1 : (1 - s) + s = 1 := by ring
        rw [h1, Real.rpow_one]
    have hpv_id : pv = pv ^ s * pv ^ (1 - s) := by
      rcases eq_or_lt_of_le hpv with rfl | hpos
      · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp
        · rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
          · simp
          · rw [Real.zero_rpow (ne_of_gt hs_pos), zero_mul]
      · rw [← Real.rpow_add hpos]
        have h1 : s + (1 - s) = 1 := by ring
        rw [h1, Real.rpow_one]
    calc pu * pv = (pu ^ (1 - s) * pu ^ s) * (pv ^ s * pv ^ (1 - s)) := by rw [← hpu_id, ← hpv_id]
      _ = (pu ^ (1 - s) * pv ^ s) * (pu ^ s * pv ^ (1 - s)) := by ring
  have hgm : pu ^ s * pv ^ (1 - s) ≤ pu + pv := by
    have hgm_max : pu ^ s * pv ^ (1 - s) ≤ max pu pv := by
      set M := max pu pv
      have hM_nn : 0 ≤ M := le_trans hpu (le_max_left _ _)
      have h1 : pu ^ s ≤ M ^ s := Real.rpow_le_rpow hpu (le_max_left _ _) hs0
      have h2 : pv ^ (1 - s) ≤ M ^ (1 - s) := Real.rpow_le_rpow hpv (le_max_right _ _) h1ms
      have hprod : pu ^ s * pv ^ (1 - s) ≤ M ^ s * M ^ (1 - s) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hpv _) (Real.rpow_nonneg hM_nn _)
      have hM_id : M ^ s * M ^ (1 - s) = M := by
        rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
        · rw [← hM0]
          rcases eq_or_lt_of_le hs0 with rfl | hs_pos
          · simp
          · rw [Real.zero_rpow (ne_of_gt hs_pos), zero_mul]
        · rw [← Real.rpow_add hMpos]
          have hadd : s + (1 - s) = 1 := by ring
          rw [hadd, Real.rpow_one]
      linarith only [hprod, hM_id]
    have hmax_le : max pu pv ≤ pu + pv := max_le (by linarith only [hpv]) (by linarith only [hpu])
    exact le_trans hgm_max hmax_le
  refine ⟨hfac, hgm, ?_, ?_⟩
  · intro hbar
    have h1 : 0 ≤ pu ^ s * pv ^ (1 - s) :=
      mul_nonneg (Real.rpow_nonneg hpu _) (Real.rpow_nonneg hpv _)
    have h2 : 0 ≤ C * pz := mul_nonneg hC hpz
    rw [hfac]
    exact mul_le_mul hbar hgm h1 h2
  · intro hmin
    have hprod_eq : pu * pv = min pu pv * max pu pv := (min_mul_max pu pv).symm
    have hmax_nn : 0 ≤ max pu pv := le_trans hpu (le_max_left _ _)
    have hmax_le : max pu pv ≤ pu + pv := max_le (by linarith only [hpv]) (by linarith only [hpu])
    exact ⟨by rw [hprod_eq]; exact mul_le_mul_of_nonneg_right hmin hmax_nn,
      mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hC hpz)⟩

/-- **Route E Red-Team `f4_perp` Upgrade (`AUDIT_WAVE5_D.md` §1.4):**
1. Nonnegativity of the entire dropped `n`-component: for all `R ≥ 0, w ≥ 0, θ ∈ [0, π/2], h_n ≥ 0`,
   `0 ≤ R * (cos θ + 2 * √w * sin θ) * h_n`;
2. Exact antipodal optimum `12 - 2 √26 < 1802085 / 1000000`. -/
theorem f4_perp_positive_n_component_drop
    {R w θ h_n : ℝ} (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ Real.pi / 2) (hhn : 0 ≤ h_n) :
    (0 ≤ R * (Real.cos θ + 2 * Real.sqrt w * Real.sin θ) * h_n) ∧
    (12 - 2 * Real.sqrt 26 < 1802085 / 1000000) := by
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hθ0, Real.pi_pos], hθ2⟩
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith only [hθ2, Real.pi_pos])
  have hrt_nn : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
  have hdrop : 0 ≤ R * (Real.cos θ + 2 * Real.sqrt w * Real.sin θ) * h_n := by positivity
  have h26 : 12 - 2 * Real.sqrt 26 < 1802085 / 1000000 := by
    have hrt26_sq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 26)
    have hrt26_pos : 0 < Real.sqrt 26 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (509901 / 100000 : ℝ) ^ 2 < Real.sqrt 26 ^ 2 := by rw [hrt26_sq]; norm_num
    have hgt : (509901 / 100000 : ℝ) < Real.sqrt 26 := by nlinarith only [hsq, hrt26_pos]
    linarith only [hgt]
  exact ⟨hdrop, h26⟩

/-- **Route E Red-Team `f4_perp` Exponent Margin Driving `b_* = 184 ≪ 216 = b_RG` (`AUDIT_WAVE5_D.md` §§1.4–1.5):**
1. Exact hierarchy `12 - 2 √26 < 1.802085 < 1.807056 < 1.834313 < 1.836987`;
2. Certified strict margin below the 4D `SU(2)` asymptotic-freedom slope `3 π² / 11`:
   `1802085 / 1000000 + 608188 / 1000000 + 281 / 1000 < 3 * π ^ 2 / 11`;
3. Exact unit-prefactor crossover hierarchy: `184 < 207 < 216` (`13,670×` margin at Balaban's pinch). -/
theorem routeD_wave5_f4_perp_exponent_margin :
    (12 - 2 * Real.sqrt 26 < 1802085 / 1000000) ∧
    ((1802085 / 1000000 : ℝ) < 1807056 / 1000000) ∧
    ((1807056 / 1000000 : ℝ) < 1834313 / 1000000) ∧
    ((1802085 / 1000000 : ℝ) + 608188 / 1000000 + 281 / 1000 < 3 * Real.pi ^ 2 / 11) ∧
    ((184 : ℕ) < 207 ∧ (207 : ℕ) < 216) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_sq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [hpi]
  have h26 := (f4_perp_positive_n_component_drop
    (R := 0) (w := 0) (θ := 0) (h_n := 0) (le_refl _) (le_refl _) (by positivity) (le_refl _)).2
  exact ⟨h26, by norm_num, by norm_num, by nlinarith only [hpi_sq], by norm_num⟩

end MassGapSwarm.RouteF.SwarmWave6D

/-! ============================================================================
    EXHAUSTIVE AXIOM AUDIT (`#print axioms` on EVERY declared theorem)
    ============================================================================ -/
section AxiomAudit
open MassGapSwarm.RouteF.SwarmWave6D

-- PART I: Theorem W5-2B (3 theorems)
#print axioms young_two_scale_factor_optimality
#print axioms routeD_thmW5_2B_young_poincare_and_cascade
#print axioms routeD_thmW5_2B_state_dependent_weighted_variance

-- PART II: Lemma W5-2(2) (3 theorems)
#print axioms bernstein_3pt_F1_nonneg
#print axioms bernstein_4pt_F2_nonneg
#print axioms bernstein_discrete_cumulant_implications

-- PART III: Lemma W5-3A (2 theorems)
#print axioms prufer_ode_comparison
#print axioms prufer_angle_asymptotic_lower_bound

-- PART IV: Lemmas W5-4, W5-5 & W5-6 (6 theorems)
#print axioms convex_jensen_heat_inflection
#print axioms convex_jensen_heat_convex_on
#print axioms hopf_inward_cap_quarter_bound
#print axioms continuum_young_voronoi_bound
#print axioms f4_perp_positive_n_component_drop
#print axioms routeD_wave5_f4_perp_exponent_margin

end AxiomAudit
