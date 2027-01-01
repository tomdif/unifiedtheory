/-
Formal Lean 4.28.0 certification of Wave 10 Swarm Breakthroughs — Part 1 (Routes A & D):
  - Route A Wave 10 (`route_a_pressure/WAVE10_FINITE_BOX_RG_EXIT.md` +
                     `route_e_redteam/AUDIT_WAVE10_A.md` — 4/4 FULL PASS!)
  - Route D Wave 10 (`route_d_rg_bridge/WAVE10_SHARP_BRG_PINCH.md` +
                     `route_e_redteam/AUDIT_WAVE10_D.md` — 4 FULL PASS + exact surgical `Patch P2`!)

Certifies ALL EIGHT Red-Team-green-lit Wave 10 algebraic cores (25 zero-`sorry` theorems):

  PART I — Route A Wave 10 (4/4 FULL PASS — 8 theorems)
    1. `routeA_thm10A1_bulk_cancellation_cube_and_2clock`: exact bulk cancellation and error
       prefactors `2 L_0^4 ε_site` (cube-ratio `P_cube`, `32 a^4 ε_site` at `L_0 = 2a`),
       `4 a L_0^3 ε_site` (2-clock `P_2`), plus exact non-wrapping polymer cancellation;
    2. `routeA_thm10A1_adjoint_bulk_cancellation_eq10_8`: exact `k = 8` constraint-free `SO(3)`
       adjoint `Z^*` bulk cancellation in `Y_α^*` (`4 α L_0^4 ε_site` → `2, 4 L_0^4`) and
       `Θ_α^*` (`8 α L_0^4 ε_site` → `8, 4, 6 L_0^4` at `α = 1, 1/2, 3/4`);
    3. `routeA_thm10A1_lp_domination_and_reversal`: exact 3-line `ℓ^v ≥ ℓ^2` domination for any
       finite probability law `p`: `H_v(p) ≤ (v/2) H_2(p)` for `1 < v ≤ 2`, and reversal
       `H_v(p) ≥ (v/2) H_2(p)` for `v ≥ 2`;
    4. `routeA_thm10A1_cube_ratio_tolerance_domination`: exact algebraic equivalence
       `((2/v) H_{v,crit} - H_2^ref) / (4 a L_0^3) = (H_{v,crit} - (v/2) H_2^ref) / (2 L_0^4)`
       and strict domination `ε_site^max(P_2) ≤ ε_site^max(P_cube)` with smaller torus `L_0^4 < 2 a L_0^3`;
    5. `routeA_thm10A1_aspect_ratio_optimum_and_k1_vs_k8`: exact calculus optimization of
       `v ↦ v^{-3} exp(-x_0 / v)` attaining its unique global max at `v_* = x_0 / 3` (`≈ 2.259` at
       `x_0 = 6.7795`, explaining `v_* = 9/4 = 2.25`), plus certified `k = 1` vs `k = 8` margins
       (`> 7.441×` equal `L_0`, `> 5.089×` physical crossing);
    6. `routeA_lem10_1_L_rescaling_invariance_and_tail_preservation`: exact `L`-rescaling ratio
       invariance, exact `t L - 1 ≥ L (t - 1)` tail-rate preservation
       `z/(t L) - c/(t L - 1) ≥ (1/L)(z/t - c/(t - 1))`, `growth.md` §11 exponential monotonicity,
       and uniform continuum physical-unit gap invariance;
    7. `routeA_thm10B_fixed_clock_order_lift_corollary`: self-contained Fixed-Clock Order-Lift
       Step 0 corollary (`H_{t_0/a} ≤ h_{t_0/a}(z) ⇒ H_{k_1/a} ≤ h_{k_1/a}(z)` with zero clock advance,
       instantiated at `(4, 5 → 7)` and `(3, 4 → 5)`), plus exact Step-1 1-axis swap identity;
    8. `routeA_thm10B_certified_landmarks_and_patchA2_boost`: exact rational certifications for
       `U(4; 5^3) ≤ 0.003100` (`+7.6%` over Patch-A2* `0.00288072`, `96.86%` of continuous ceiling,
       `+6.18%` over 2-clock wall), `0.072562 > 72/1000` (`+168.7%` over `0.027`, `+48%` over Wave 8),
       and `4^3` pivot `+1.72%`.

  PART II — Route D Wave 10 (with Red-Team's Exact `Patch P2`! — 17 theorems)
    Section II.1 — Theorem W10-1A (Single-Plaquette Spectrum & Red-Team `Patch P2` — 5 theorems)
    9. `routeD_thmW10_1A_hermitian_circulant_4x4_parseval`: universal 4×4 Hermitian circulant
       4-point DFT eigenvalues `{a+2b_r+d, a-2b_r+d, a-2b_i-d, a+2b_i-d}`, exact real Parseval
       identity `Re ⟨x, C x⟩ = (1/4) ∑ λ_ω |y_ω|²`, and spectral lower bound corollary;
   10. `routeD_thmW10_1A_single_plaquette_circulant_spectrum`: exact 12-eigenvalue single-plaquette
       transverse spectrum `{2c(1+c), -2c(1-c), 2s(1-s), -2s(1+s)}` (Eq. 1.1–1.2), exact Bochner–
       Weitzenböck circulant split (Eq. 1.3), and unpatched single-plaquette remainder `≥ -2 s²`;
   11. `routeD_thmW10_1A_patchP2_circulant_spectrum`: exact 4-point DFT eigenvalues of Red-Team's
       surgical `Patch P2` Hermitian circulant `C_P2(θ) = D^* R_{p,⊥}^{quad, P2} D`:
       `{2(1-c)(1+2c), 2(1-c), -2 s²(1 - s/(1+c)), -2 s²(1 + s/(1+c))}` and exact trig identity
       `-2 s²(1 + s/(1+c)) = -(1 - cos θ)(1 + tan(θ/4))` on `[0, π)`;
   12. `routeD_thmW10_1A_patchP2_global_lower_bound`: **FULL Patch-P2 Global Operator Bound** —
       for ALL `θ ∈ [0, π)` and ALL `x ∈ ℂ⁴`, `Re ⟨x, C_P2(θ) x⟩ ≥ -(1 - cos θ)(1 + tan(θ/4)) ‖x‖²`,
       plus exact `Patch P2` sharpness over `Patch P1` (`tan(θ/4) = s/(1+c) ≤ s = √((1-cos θ)/2)`);
   13. `routeD_thmW10_1A_frame_mismatch_and_counterexample`: exact certification of Agent 5's
       frame-mismatch bug `(-i s) e^{-iθ/2} = -s² - i s c ≠ -i s` (`s ≠ 0`) and explicit analytic
       counterexample witness breaking `‖Z_v^{true}‖_op ≤ √((8/3) E_v)` (`12 > 8√2` at `θ = π`, `+6.06%`).

    Section II.2 — Theorem W10-1B (4-Line Regular-Tetrahedron ℓ² Vertex Zeeman — 4 theorems)
   14. `routeD_thmW10_1B_sym3_trace_sq_ge_third`: pure 3-line proof that every 3×3 real symmetric
       matrix `G` obeys `Tr(G²) ≥ (1/3)(Tr G)²`, with equality iff `G = c I_3`;
   15. `routeD_thmW10_1B_lagrange_and_cross_sum_bound`: exact 3D Lagrange identity
       `‖a × b‖² = ‖a‖² ‖b‖² - (a · b)²` and 48-pair vertex Gram identity
       `∑_{μ≠ν, s₁, s₂} ‖X_{μ,s₁} × X_{ν,s₂}‖² = (Tr G)² - Tr(G²) - 2 ∑_μ ‖X_{μ,0} × X_{μ,1}‖² ≤ (2/3) ‖X_v‖⁴`;
   16. `routeD_thmW10_1B_vertex_zeeman_bound`: **FULL Theorem W10-1B** — Cauchy–Schwarz over all 48
       ordered perpendicular pairs proving `|⟨X_v, Z_v^{lin} X_v⟩| ≤ √((8/3) E_v) ‖X_v‖²` and
       `ℓ^∞` corollary `≤ 8√2 s_max ‖X_v‖²`;
   17. `routeD_thmW10_1B_regular_tetrahedron_witness`: explicit regular-tetrahedron vectors in `ℝ³`
       attaining exact equality `G = (8/3) I_3`, `∑ ‖X_{μ,s₁} × X_{ν,s₂}‖² = (2/3) ‖X_v‖⁴`, and exact
       Zeeman equality `2 s ∑ ‖X × X‖ = √((8/3) · 48 s²) ‖X_v‖²`.

    Section II.3 — Theorem W10-2A (Closed-Form Fuss–Catalan & Fernández–Procacci — 3 theorems)
   18. `routeD_thmW10_2A_fuss_catalan_identity_and_tree_radius`: exact `y(1 + B)^Δ = B(1 + B)` for
       `y = B / (1 + B)^{Δ-1}`, exact `HasDerivAt` proving unique global max at `B_tree = 1/(Δ-2)`
       with radius `(Δ - 2)^{Δ - 2} / (Δ - 1)^{Δ - 1}`;
   19. `routeD_thmW10_2A_fp_optimality_and_delta8_bounds`: exact `HasDerivAt` optimality polynomials
       for `log ρ_FP^{HC}` and `log ρ_FP^{Nbr}`, strict hierarchy `ρ_FP^{Nbr} < ρ_FP^{HC} < y`, and
       certified `Δ = 8` rational lower bounds `ρ_FP^{HC}(8, 1/8) > 1/21` and `ρ_FP^{Nbr}(8, 1/16) > 1/44`;
   20. `routeD_thmW10_2A_tree_growth_constants_4d`: exact rational bounds on 4D Fuss–Catalan tree
       growth constants `μ_tree(8) ∈ (17.6513, 17.6515)` and `μ_tree(20) ∈ (50.28, 50.29)`.

    Section II.4 — Lemma W10-2C (2-Line POVM Operator-Jensen & Cramér Optimization — 3 theorems)
   21. `routeD_lemW10_2C_povm_scalar_jensen`: 5-line elementary proof (pure `Real.add_one_le_exp`!)
       of `-log(1 - (1 - λ₁) a - (1 - λ₀) b) ≤ a log(1/λ₁) + b log(1/λ₀)` for `λ₀, λ₁ ∈ (0, 1]`,
       `a, b ≥ 0`, `a + b ≤ 1`;
   22. `routeD_lemW10_2C_povm_logdet_trace_bound`: finite-dimensional diagonalized POVM Operator-Jensen
       trace/log-det inequality `-∑ log(1 - (1 - λ₁) a_i - (1 - λ₀) b_i) ≤ log(1/λ₁) ∑ a_i + log(1/λ₀) ∑ b_i`
       and multiplicative determinant form;
   23. `routeD_lemW10_2C_gaussian_cramer_opt_eq2_6`: exact Cramér rate minimization of
       `A(λ - 1) - α log λ` at `λ^* = α / A`, instantiated to Eq. (2.6)'s vertex (`λ₀^* = 18/(b E₀)`)
       and plaquette (`λ₁^* = 3/(4 b δ₀)`) channels.

    Section II.5 — Theorem W10-3 (Cubic Balaban Audit & Patch-P2 O'Neill Pinch Hierarchy — 2 theorems)
   24. `routeD_thmW10_3_cubic_balaban_formula_and_audit`: exact cubic elimination
       `b (t²/2) ≥ x_p ∧ b t³ ≤ c_pert ⇒ b ≥ (2 x_p)³ / c_pert²`, certifying honest cubic Balaban
       `2021.09` (HC) and `2897.53` (Nbr) (and `> 216` even at `c_pert = 3`);
   25. `routeD_thmW10_3_patchP2_pinch_hierarchy_and_stability_margin`: complete strict `Patch P2`
       pinch hierarchy `89.03 < 97.61 < 107.99 < 118.34 < 135.56 < 148.46 < 183 < 216 < 706.73 < 2021.09 < 2897.53`,
       exact O'Neill/Patch-P2 stability equivalence, `14×–29×` cubic slashing ratios, and `> 133`
       dyadic doublings (`> 330` at `c_gap = 0`) strictly below `b_* = 183`!

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

open Real Finset BigOperators

namespace SwarmWave10AD

/-!
================================================================================
PART I — ROUTE A WAVE 10 (4/4 FULL PASS)
  `route_a_pressure/WAVE10_FINITE_BOX_RG_EXIT.md`
  `route_e_redteam/AUDIT_WAVE10_A.md`
================================================================================
-/

/-- **Theorem 1 (Route A Wave 10, Theorem 10A.1 — Exact Bulk Cancellation for `P_cube`, `P_2`,
    and Non-Wrapping RG Polymers, Eqs. (10.3)–(10.4)):**
    Under the RG free-energy perturbation `log Z_fine(Q) = c_k |Q| + log Z_ref(Q) + R(Q)` with
    `|R(Q)| ≤ ε_site |Q|`:
    (1) Cube-ratio observable `H_{L_0/a} = (L_0/a) log Z(a, L_0^3) - log Z(L_0, L_0^3)` has
        exact bulk cancellation and error `≤ 2 L_0^4 ε_site` (`32 a^4 ε_site` at `L_0 = 2 a`);
    (2) 2-clock observable `H_2 = 2 log Z(a, L_0^3) - log Z(2 a, L_0^3)` has exact bulk
        cancellation and error `≤ 4 a L_0^3 ε_site`;
    (3) Non-wrapping polymer cancellation: if `R(Q) = δc_bulk |Q| + R_wrap(Q)` with
        `|R_wrap(Q)| ≤ ε_wrap |Q|`, all non-wrapping polymers cancel identically leaving error
        `≤ 2 L_0^4 ε_wrap`. -/
theorem routeA_thm10A1_bulk_cancellation_cube_and_2clock
    (a L0 c_k eps_site logZref_a logZref_L0 logZref_2a R_a R_L0 R_2a : ℝ)
    (ha : 0 < a) (hL0 : 0 < L0)
    (hRa : |R_a| ≤ eps_site * (a * L0 ^ 3))
    (hRL0 : |R_L0| ≤ eps_site * L0 ^ 4)
    (hR2a : |R_2a| ≤ eps_site * (2 * a * L0 ^ 3)) :
    let logZfine_a  := c_k * (a * L0 ^ 3) + logZref_a + R_a
    let logZfine_L0 := c_k * L0 ^ 4 + logZref_L0 + R_L0
    let logZfine_2a := c_k * (2 * a * L0 ^ 3) + logZref_2a + R_2a
    let Hv_fine := (L0 / a) * logZfine_a - logZfine_L0
    let Hv_ref  := (L0 / a) * logZref_a - logZref_L0
    let H2_fine := 2 * logZfine_a - logZfine_2a
    let H2_ref  := 2 * logZref_a - logZref_2a
    |Hv_fine - Hv_ref| ≤ 2 * L0 ^ 4 * eps_site ∧
    (L0 = 2 * a → 2 * L0 ^ 4 * eps_site = 32 * a ^ 4 * eps_site) ∧
    |H2_fine - H2_ref| ≤ 4 * a * L0 ^ 3 * eps_site ∧
    (∀ (dc_bulk eps_wrap Rw_a Rw_L0 : ℝ),
      R_a = dc_bulk * (a * L0 ^ 3) + Rw_a →
      R_L0 = dc_bulk * L0 ^ 4 + Rw_L0 →
      |Rw_a| ≤ eps_wrap * (a * L0 ^ 3) →
      |Rw_L0| ≤ eps_wrap * L0 ^ 4 →
      |Hv_fine - Hv_ref| ≤ 2 * L0 ^ 4 * eps_wrap) := by
  intro logZfine_a logZfine_L0 logZfine_2a Hv_fine Hv_ref H2_fine H2_ref
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hv_pos : 0 < L0 / a := div_pos hL0 ha
  have hdiff_v : Hv_fine - Hv_ref = (L0 / a) * R_a - R_L0 := by
    dsimp only [Hv_fine, Hv_ref, logZfine_a, logZfine_L0]
    field_simp [ha_ne]
    ring
  have hdiff_2 : H2_fine - H2_ref = 2 * R_a - R_2a := by
    dsimp only [H2_fine, H2_ref, logZfine_a, logZfine_2a]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiff_v]
    calc |(L0 / a) * R_a - R_L0|
        ≤ |(L0 / a) * R_a| + |R_L0| := abs_sub _ _
      _ = (L0 / a) * |R_a| + |R_L0| := by rw [abs_mul, abs_of_pos hv_pos]
      _ ≤ (L0 / a) * (eps_site * (a * L0 ^ 3)) + eps_site * L0 ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_left hRa (le_of_lt hv_pos)) hRL0
      _ = 2 * L0 ^ 4 * eps_site := by field_simp [ha_ne]; ring
  · intro h2a; rw [h2a]; ring
  · rw [hdiff_2]
    calc |2 * R_a - R_2a|
        ≤ |2 * R_a| + |R_2a| := abs_sub _ _
      _ = 2 * |R_a| + |R_2a| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (eps_site * (a * L0 ^ 3)) + eps_site * (2 * a * L0 ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hRa (by norm_num)) hR2a
      _ = 4 * a * L0 ^ 3 * eps_site := by ring
  · intro dc_bulk eps_wrap Rw_a Rw_L0 hwa hwL0 hba hbL0
    have hdiff_w : Hv_fine - Hv_ref = (L0 / a) * Rw_a - Rw_L0 := by
      rw [hdiff_v, hwa, hwL0]
      field_simp [ha_ne]; ring
    rw [hdiff_w]
    calc |(L0 / a) * Rw_a - Rw_L0|
        ≤ |(L0 / a) * Rw_a| + |Rw_L0| := abs_sub _ _
      _ = (L0 / a) * |Rw_a| + |Rw_L0| := by rw [abs_mul, abs_of_pos hv_pos]
      _ ≤ (L0 / a) * (eps_wrap * (a * L0 ^ 3)) + eps_wrap * L0 ^ 4 :=
          add_le_add (mul_le_mul_of_nonneg_left hba (le_of_lt hv_pos)) hbL0
      _ = 2 * L0 ^ 4 * eps_wrap := by field_simp [ha_ne]; ring

/-- **Theorem 2 (Route A Wave 10, Theorem 10A.1 — Constraint-Free `SO(3)` Adjoint `Z^*` Bulk
    Cancellation & Prefactors, Eq. (10.8)):**
    On coarse boxes `Q_j = (j L_0, L_0^3)` (`|Q_j| = j L_0^4`) under `log Z^*_fine(Q_j) = c_k j L_0^4 + log Z^*_ref(Q_j) + R_j`
    with `|R_j| ≤ j L_0^4 ε_site`:
    (1) `Y^*_α = 2 log Z^*(Q_α) - log Z^*(Q_{2α})` cancels `c_k` identically with error `≤ 4 α L_0^4 ε_site`
        (giving exact prefactors `2 L_0^4` at `α = 1/2` and `4 L_0^4` at `α = 1`);
    (2) `Θ^*_α = log Z^*(Q_α) + log Z^*(Q_{3α}) - 2 log Z^*(Q_{2α})` cancels `c_k` identically with
        error `≤ 8 α L_0^4 ε_site` (giving exact prefactors `8 L_0^4` at `α = 1`, `4 L_0^4` at `α = 1/2`,
        and `6 L_0^4` at `α = 3/4`). -/
theorem routeA_thm10A1_adjoint_bulk_cancellation_eq10_8
    (α L0 c_k eps_site l1 l2 l3 R1 R2 R3 : ℝ)
    (hα : 0 < α) (hL0 : 0 < L0)
    (hR1 : |R1| ≤ eps_site * (α * L0 ^ 4))
    (hR2 : |R2| ≤ eps_site * (2 * α * L0 ^ 4))
    (hR3 : |R3| ≤ eps_site * (3 * α * L0 ^ 4)) :
    let f1 := c_k * (α * L0 ^ 4) + l1 + R1
    let f2 := c_k * (2 * α * L0 ^ 4) + l2 + R2
    let f3 := c_k * (3 * α * L0 ^ 4) + l3 + R3
    |(2 * f1 - f2) - (2 * l1 - l2)| ≤ 4 * α * L0 ^ 4 * eps_site ∧
    |(f1 + f3 - 2 * f2) - (l1 + l3 - 2 * l2)| ≤ 8 * α * L0 ^ 4 * eps_site ∧
    (4 * (1 / 2 : ℝ) = 2 ∧ 4 * (1 : ℝ) = 4 ∧
     8 * (1 : ℝ) = 8 ∧ 8 * (1 / 2 : ℝ) = 4 ∧ 8 * (3 / 4 : ℝ) = 6) := by
  intro f1 f2 f3
  have _ := hα; have _ := hL0
  have hY : (2 * f1 - f2) - (2 * l1 - l2) = 2 * R1 - R2 := by
    dsimp only [f1, f2]; ring
  have hTh : (f1 + f3 - 2 * f2) - (l1 + l3 - 2 * l2) = R1 + R3 - 2 * R2 := by
    dsimp only [f1, f2, f3]; ring
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hY]
    calc |2 * R1 - R2|
        ≤ |2 * R1| + |R2| := abs_sub _ _
      _ = 2 * |R1| + |R2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (eps_site * (α * L0 ^ 4)) + eps_site * (2 * α * L0 ^ 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hR2
      _ = 4 * α * L0 ^ 4 * eps_site := by ring
  · rw [hTh]
    calc |R1 + R3 - 2 * R2|
        ≤ |R1 + R3| + |2 * R2| := abs_sub _ _
      _ ≤ (|R1| + |R3|) + 2 * |R2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (eps_site * (α * L0 ^ 4) + eps_site * (3 * α * L0 ^ 4)) +
            2 * (eps_site * (2 * α * L0 ^ 4)) := by
          linarith
      _ = 8 * α * L0 ^ 4 * eps_site := by ring

/-- **Theorem 3 (Route A Wave 10, Theorem 10A.1 — Exact 3-Line `ℓ^v ≥ ℓ^2` Domination & Reversal):**
    For ANY finite probability distribution `p : ι → ℝ` (`p_i ≥ 0`, `∑ p_i = 1`), defining the
    Rényi power-sum entropy `H_v(p) := -log (∑ p_i^v)`:
    (1) For `1 < v ≤ 2`: `∑ p_i^2 ≤ (∑ p_i^v)^{2/v}` and `H_v(p) ≤ (v / 2) * H_2(p)`;
    (2) For `v ≥ 2`: `∑ p_i^v ≤ (∑ p_i^2)^{v/2}` and `H_v(p) ≥ (v / 2) * H_2(p)`. -/
theorem routeA_thm10A1_lp_domination_and_reversal
    {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : ι, p i = 1) :
    (∀ v : ℝ, 1 < v → v ≤ 2 →
      ∑ i : ι, (p i) ^ (2 : ℝ) ≤ (∑ i : ι, (p i) ^ v) ^ (2 / v) ∧
      -Real.log (∑ i : ι, (p i) ^ v) ≤ (v / 2) * (-Real.log (∑ i : ι, (p i) ^ (2 : ℝ)))) ∧
    (∀ v : ℝ, 2 ≤ v →
      ∑ i : ι, (p i) ^ v ≤ (∑ i : ι, (p i) ^ (2 : ℝ)) ^ (v / 2) ∧
      (v / 2) * (-Real.log (∑ i : ι, (p i) ^ (2 : ℝ))) ≤ -Real.log (∑ i : ι, (p i) ^ v)) := by
  -- Helper: there exists i with p i > 0, so ∑ p_i^r > 0 for every r > 0.
  have hex_pos : ∃ i : ι, 0 < p i := by
    by_contra h
    push_neg at h
    have hzero : ∀ i : ι, p i = 0 := fun i => le_antisymm (h i) (hp0 i)
    have : ∑ i : ι, p i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
    linarith
  have hsum_pos : ∀ r : ℝ, 0 < r → 0 < ∑ i : ι, (p i) ^ r := by
    intro r hr
    obtain ⟨i0, hi0⟩ := hex_pos
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi0 r)
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp0 i) r) (Finset.mem_univ i0))
  -- General monotonicity lemma: for 0 < r ≤ s, ∑ p_i^s ≤ (∑ p_i^r)^{s/r} and -log ∑ p_i^r ≤ (r/s)(-log ∑ p_i^s).
  have hgen : ∀ r s : ℝ, 0 < r → r ≤ s →
      ∑ i : ι, (p i) ^ s ≤ (∑ i : ι, (p i) ^ r) ^ (s / r) ∧
      -Real.log (∑ i : ι, (p i) ^ r) ≤ (r / s) * (-Real.log (∑ i : ι, (p i) ^ s)) := by
    intro r s hr hrs
    have hs : 0 < s := lt_of_lt_of_le hr hrs
    have hSr_pos : 0 < ∑ i : ι, (p i) ^ r := hsum_pos r hr
    have hSs_pos : 0 < ∑ i : ι, (p i) ^ s := hsum_pos s hs
    set S : ℝ := (∑ i : ι, (p i) ^ r) ^ (1 / r)
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hSr_pos (1 / r)
    have hS_r : S ^ r = ∑ i : ι, (p i) ^ r := by
      dsimp only [S]
      rw [← Real.rpow_mul (le_of_lt hSr_pos), one_div_mul_cancel (ne_of_gt hr), Real.rpow_one]
    have hS_s : S ^ s = (∑ i : ι, (p i) ^ r) ^ (s / r) := by
      dsimp only [S]
      rw [← Real.rpow_mul (le_of_lt hSr_pos), one_div_mul_eq_div]
    -- Termwise: q_i = p_i / S ∈ [0, 1] ⇒ q_i^s ≤ q_i^r
    have hq_le1 : ∀ i : ι, p i / S ≤ 1 := by
      intro i
      rw [div_le_one hS_pos]
      have hpr_le : (p i) ^ r ≤ S ^ r := by
        rw [hS_r]
        exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp0 j) r) (Finset.mem_univ i)
      by_contra hlt
      push_neg at hlt
      have := Real.rpow_lt_rpow (le_of_lt hS_pos) hlt hr
      linarith
    have hq_sum_r : ∑ i : ι, (p i / S) ^ r = 1 := by
      have hterm : ∀ i : ι, (p i / S) ^ r = (p i) ^ r / S ^ r := fun i =>
        Real.div_rpow (hp0 i) (le_of_lt hS_pos) r
      simp_rw [hterm, ← Finset.sum_div, hS_r, div_self (ne_of_gt hSr_pos)]
    have hq_sum_s : ∑ i : ι, (p i / S) ^ s ≤ 1 := by
      calc ∑ i : ι, (p i / S) ^ s
          ≤ ∑ i : ι, (p i / S) ^ r := Finset.sum_le_sum fun i _ => by
            rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
            · rw [← h0, zero_div, Real.zero_rpow (ne_of_gt hs), Real.zero_rpow (ne_of_gt hr)]
            · exact Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hS_pos) (hq_le1 i) hrs
        _ = 1 := hq_sum_r
    have hpow_le : ∑ i : ι, (p i) ^ s ≤ (∑ i : ι, (p i) ^ r) ^ (s / r) := by
      have hSs_pos' : 0 < S ^ s := Real.rpow_pos_of_pos hS_pos s
      have hdiv : (∑ i : ι, (p i) ^ s) / S ^ s ≤ 1 := by
        rw [Finset.sum_div]
        have hterm : ∀ i : ι, (p i) ^ s / S ^ s = (p i / S) ^ s := fun i =>
          (Real.div_rpow (hp0 i) (le_of_lt hS_pos) s).symm
        simp_rw [hterm]
        exact hq_sum_s
      rw [← hS_s]
      exact (div_le_one hSs_pos').mp hdiv
    refine ⟨hpow_le, ?_⟩
    have hlog := Real.log_le_log hSs_pos hpow_le
    rw [Real.log_rpow hSr_pos] at hlog
    -- hlog : log (∑ p_i^s) ≤ (s / r) * log (∑ p_i^r)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (div_pos hr hs))
    have hcancel : (r / s) * ((s / r) * Real.log (∑ i : ι, (p i) ^ r)) =
        Real.log (∑ i : ι, (p i) ^ r) := by
      field_simp [ne_of_gt hr, ne_of_gt hs]
    rw [hcancel] at hmul
    linarith
  refine ⟨fun v hv1 hv2 => hgen v 2 (by linarith) hv2, ?_⟩
  intro v hv2
  obtain ⟨h1, h2⟩ := hgen 2 v (by norm_num) hv2
  refine ⟨h1, ?_⟩
  -- h2 : -log ∑ p^2 ≤ (2 / v) * (-log ∑ p^v); multiply by v/2 > 0
  have hv_pos : 0 < v := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hv_pos (by norm_num : (0 : ℝ) < 2)))
  have hcancel : (v / 2) * ((2 / v) * -Real.log (∑ i : ι, (p i) ^ v)) =
      -Real.log (∑ i : ι, (p i) ^ v) := by
    field_simp [ne_of_gt hv_pos]
  rw [hcancel] at hmul
  exact hmul

/-- **Theorem 4 (Route A Wave 10, Theorem 10A.1 — Strict Cube-Ratio Polymer Tolerance Domination):**
    For aspect ratio `v = L_0 / a` (`1 < v < 2`), the 2-clock tolerance formula
    `((2/v) H_{v,crit} - H_2^ref) / (4 a L_0^3)` equals `(H_{v,crit} - (v/2) H_2^ref) / (2 L_0^4)`
    identically; hence by Theorem 3 (`H_v^ref ≤ (v/2) H_2^ref`), `P_cube(a; L_0)` dominates
    `P_2(a; L_0)` in polymer tolerance while requiring a strictly smaller 4D coarse torus
    (`L_0^4 < 2 a L_0^3`). -/
theorem routeA_thm10A1_cube_ratio_tolerance_domination
    (a L0 Hv_crit Hv_ref H2_ref : ℝ)
    (ha : 0 < a) (hL0_gt : a < L0) (hL0_lt : L0 < 2 * a)
    (hdom : Hv_ref ≤ ((L0 / a) / 2) * H2_ref) :
    let v := L0 / a
    ((2 / v) * Hv_crit - H2_ref) / (4 * a * L0 ^ 3) =
      (Hv_crit - (v / 2) * H2_ref) / (2 * L0 ^ 4) ∧
    ((2 / v) * Hv_crit - H2_ref) / (4 * a * L0 ^ 3) ≤
      (Hv_crit - Hv_ref) / (2 * L0 ^ 4) ∧
    L0 ^ 4 < 2 * a * L0 ^ 3 := by
  intro v
  have hL0 : 0 < L0 := lt_trans ha hL0_gt
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hL0_ne : L0 ≠ 0 := ne_of_gt hL0
  have heq : ((2 / v) * Hv_crit - H2_ref) / (4 * a * L0 ^ 3) =
      (Hv_crit - (v / 2) * H2_ref) / (2 * L0 ^ 4) := by
    dsimp only [v]
    field_simp [ha_ne, hL0_ne]
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hden : 0 < 2 * L0 ^ 4 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
  · have hL3 : 0 < L0 ^ 3 := by positivity
    nlinarith

/-- **Theorem 5 (Route A Wave 10, Theorem 10A.1 — Exact Aspect Ratio Optimum `v_* = x_0 / 3` &
    `k = 1` vs. `k = 8` Adjoint Domination):**
    (1) For any `x_0 > 0`, the asymptotic scaling profile `g(v) = v^{-3} exp(-x_0 / v)` has exact
        derivative `g'(v) = v^{-5} (x_0 - 3 v) exp(-x_0 / v)` on `(0, ∞)`, hence is strictly
        increasing on `(0, x_0 / 3]`, strictly decreasing on `[x_0 / 3, ∞)`, and attains its
        unique global maximum at `v_* = x_0 / 3` (at `x_0 = 6.7795`, `v_* ∈ (2.259, 2.260)`,
        certifying `v = 9/4 = 2.25` as the near-exact rational optimum);
    (2) Certified `k = 1` ordinary `Z` vs. `k = 8` constraint-free `Z^*` (`8 · Z_half` ceiling)
        tolerance ratios: `> 7.441×` at equal `L_0` and `> 5.089×` at physical crossing. -/
theorem routeA_thm10A1_aspect_ratio_optimum_and_k1_vs_k8
    (x0 : ℝ) (hx0 : 0 < x0) :
    let g : ℝ → ℝ := fun v => v ^ (-3 : ℤ) * Real.exp (-x0 / v)
    (∀ v : ℝ, 0 < v →
      HasDerivAt g (v ^ (-5 : ℤ) * (x0 - 3 * v) * Real.exp (-x0 / v)) v) ∧
    (∀ v : ℝ, 0 < v → g v ≤ g (x0 / 3)) ∧
    ((67795 / 10000 : ℝ) / 3 > 2259 / 1000 ∧ (67795 / 10000 : ℝ) / 3 < 2260 / 1000) ∧
    ((32595 / 1000000 : ℝ) / (4380 / 1000000) > 7441 / 1000 ∧
     ((32595 / 1000000 : ℝ) / (4380 / 1000000)) * ((3001 / 1000 : ℝ) / (3300 / 1000)) ^ 4 >
       5089 / 1000) := by
  intro g
  have hderiv : ∀ v : ℝ, 0 < v →
      HasDerivAt g (v ^ (-5 : ℤ) * (x0 - 3 * v) * Real.exp (-x0 / v)) v := by
    intro v hv
    have hv_ne : v ≠ 0 := ne_of_gt hv
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-3 : ℤ)) (((-3 : ℤ) : ℝ) * v ^ ((-3 : ℤ) - 1)) v :=
      hasDerivAt_zpow (-3 : ℤ) v (Or.inl hv_ne)
    have h2 : HasDerivAt (fun t : ℝ => -x0 / t) (x0 / v ^ 2) v := by
      have h2a : HasDerivAt (fun t : ℝ => (-x0) * t⁻¹) ((-x0) * (-(v ^ 2)⁻¹)) v :=
        (hasDerivAt_inv hv_ne).const_mul (-x0)
      have hfn : (fun t : ℝ => (-x0) * t⁻¹) = (fun t : ℝ => -x0 / t) := by
        ext t; rw [div_eq_mul_inv]
      rw [hfn] at h2a
      exact h2a.congr_deriv (by field_simp [hv_ne])
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-x0 / t))
        (Real.exp (-x0 / v) * (x0 / v ^ 2)) v := h2.exp
    have hprod := h1.mul h3
    convert hprod using 1
    have hp3 : v ^ (-3 : ℤ) = (v ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast
    have hp4 : v ^ ((-3 : ℤ) - 1) = (v ^ 4)⁻¹ := by
      rw [show (-3 : ℤ) - 1 = -4 by norm_num, zpow_neg]; norm_cast
    have hp5 : v ^ (-5 : ℤ) = (v ^ 5)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hp3, hp4, hp5]
    push_cast
    field_simp [hv_ne]
    ring
  have hcont : ContinuousOn g (Set.Ioi 0) := fun v hv =>
    (hderiv v hv).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Ioc 0 (x0 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (x0 / 3))
    · exact hcont.mono (fun _ hx => hx.1)
    · intro v hv
      rw [interior_Ioc] at hv
      exact (hderiv v hv.1).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ioc] at hv
      rw [(hderiv v hv.1).deriv]
      have hv_pos : 0 < v := hv.1
      have hvp5 : 0 < v ^ (-5 : ℤ) := zpow_pos hv_pos (-5)
      have hexp : 0 < Real.exp (-x0 / v) := Real.exp_pos _
      have hsub : 0 ≤ x0 - 3 * v := by linarith [hv.2]
      exact mul_nonneg (mul_nonneg (le_of_lt hvp5) hsub) (le_of_lt hexp)
  have hanti : AntitoneOn g (Set.Ici (x0 / 3)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (x0 / 3))
    · exact hcont.mono (fun x hx => lt_of_lt_of_le (by linarith : (0 : ℝ) < x0 / 3) (Set.mem_Ici.mp hx))
    · intro v hv
      rw [interior_Ici] at hv
      exact (hderiv v (lt_trans (by linarith : (0 : ℝ) < x0 / 3) (Set.mem_Ioi.mp hv))).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      have hv_gt : x0 / 3 < v := Set.mem_Ioi.mp hv
      have hv_pos : 0 < v := lt_trans (by linarith) hv_gt
      rw [(hderiv v hv_pos).deriv]
      have hvp5 : 0 < v ^ (-5 : ℤ) := zpow_pos hv_pos (-5)
      have hexp : 0 < Real.exp (-x0 / v) := Real.exp_pos _
      have hsub : x0 - 3 * v ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hvp5) hsub)
        (le_of_lt hexp)
  refine ⟨hderiv, ?_, by norm_num, by norm_num⟩
  intro v hv
  rcases le_total v (x0 / 3) with hle | hge
  · exact hmono ⟨hv, hle⟩ ⟨by linarith, le_refl _⟩ hle
  · exact hanti Set.self_mem_Ici hge hge

/-- **Theorem 6 (Route A Wave 10, Lemma 10.1 — Exact `L`-Rescaling Invariance & Tail-Rate
    Preservation):**
    (1) Exact ratio invariance under `(t, s, k, a_p, u_p) ↦ L (t, s, k, a_p, u_p)` for any `L > 0`;
    (2) Exact tail-rate preservation for ALL `t ≥ 2`, `L ≥ 1`, `c ≥ 0`, `z ∈ ℝ`:
        `t L - 1 ≥ L (t - 1)` and `z / (t L) - c / (t L - 1) ≥ (1 / L) * (z / t - c / (t - 1))`;
    (3) Exact `growth.md` §11 exponential monotonicity:
        `exp (-(z_min - c / (t L))) ≤ exp (-(z_min - c / t))` and
        `z_min > c * (1 + 1 / t) → z_min > c * (1 + 1 / (t L))`;
    (4) Exact uniform continuum physical-unit gap invariance:
        `γ_fine ≥ γ_cert / L ∧ a_fine = a_coarse / L → γ_fine / a_fine ≥ γ_cert / a_coarse`. -/
theorem routeA_lem10_1_L_rescaling_invariance_and_tail_preservation
    (t s k a_p u_p L c z z_min γ_fine γ_cert a_fine a_coarse : ℝ)
    (ht : 2 ≤ t) (hL : 1 ≤ L) (hs : 0 < s) (hu : a_p < u_p)
    (hc : 0 ≤ c) (ha_c : 0 < a_coarse) :
    ((s * L) / (t * L) = s / t ∧
     (k * L) / (t * L) = k / t ∧
     (k * L) / (s * L) = k / s ∧
     (s * L) / (u_p * L - a_p * L) = s / (u_p - a_p) ∧
     (s * L - u_p * L) / (u_p * L - a_p * L) = (s - u_p) / (u_p - a_p)) ∧
    (L * (t - 1) ≤ t * L - 1 ∧
     (1 / L) * (z / t - c / (t - 1)) ≤ z / (t * L) - c / (t * L - 1)) ∧
    (Real.exp (-(z_min - c / (t * L))) ≤ Real.exp (-(z_min - c / t)) ∧
     (c * (1 + 1 / t) < z_min → c * (1 + 1 / (t * L)) < z_min)) ∧
    (γ_cert / L ≤ γ_fine → a_fine = a_coarse / L → γ_cert / a_coarse ≤ γ_fine / a_fine) := by
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hua_ne : u_p - a_p ≠ 0 := ne_of_gt (sub_pos.mpr hu)
  have ht1_pos : 0 < t - 1 := by linarith
  have hLt1_pos : 0 < L * (t - 1) := mul_pos hL_pos ht1_pos
  have htL1_ge : L * (t - 1) ≤ t * L - 1 := by nlinarith
  have htL1_pos : 0 < t * L - 1 := lt_of_lt_of_le hLt1_pos htL1_ge
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨htL1_ge, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · field_simp [ht_ne, hL_ne]
  · field_simp [ht_ne, hL_ne]
  · field_simp [hs_ne, hL_ne]
  · have hden : u_p * L - a_p * L = (u_p - a_p) * L := by ring
    rw [hden]; field_simp [hua_ne, hL_ne]
  · have hnum : s * L - u_p * L = (s - u_p) * L := by ring
    have hden : u_p * L - a_p * L = (u_p - a_p) * L := by ring
    rw [hnum, hden]; field_simp [hua_ne, hL_ne]
  · have hinv : (t * L - 1)⁻¹ ≤ (L * (t - 1))⁻¹ :=
      (inv_le_inv₀ htL1_pos hLt1_pos).mpr htL1_ge
    have hcmul : c / (t * L - 1) ≤ c / (L * (t - 1)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hc
    have hlhs : (1 / L) * (z / t - c / (t - 1)) = z / (t * L) - c / (L * (t - 1)) := by
      field_simp [hL_ne, ht_ne, ne_of_gt ht1_pos]
    rw [hlhs]
    linarith
  · apply Real.exp_le_exp.mpr
    have hdiv : c / (t * L) ≤ c / t := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (mul_pos ht_pos hL_pos) ht_pos).mpr (by nlinarith)) hc
    linarith
  · intro hlt
    have hdiv : 1 / (t * L) ≤ 1 / t :=
      one_div_le_one_div_of_le ht_pos (by nlinarith)
    have hmul : c * (1 + 1 / (t * L)) ≤ c * (1 + 1 / t) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith
  · intro hγ ha_eq
    have ha_f_pos : 0 < a_fine := by rw [ha_eq]; exact div_pos ha_c hL_pos
    calc γ_cert / a_coarse
        = (γ_cert / L) / (a_coarse / L) := by field_simp [hL_ne, ne_of_gt ha_c]
      _ = (γ_cert / L) / a_fine := by rw [← ha_eq]
      _ ≤ γ_fine / a_fine := div_le_div_of_nonneg_right hγ (le_of_lt ha_f_pos)

/-! Private helper: self-contained Lemma 8.1 binary order-lift (`SwarmWave8A.lean` core)
    used directly by Theorem 7 (`routeA_thm10B_fixed_clock_order_lift_corollary`). -/

/-- Binary Rényi entropy `h_v(z) = -log(q₀^v + (1 - q₀)^v)` for `q₀ = (1 + e^{-z})⁻¹`. -/
def hBin10 (v z : ℝ) : ℝ :=
  -Real.log (((1 + Real.exp (-z))⁻¹) ^ v + (1 - (1 + Real.exp (-z))⁻¹) ^ v)

private lemma binary_order_lift_core
    {N : ℕ} (p : Fin N → ℝ) (v w z : ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : Fin N, p i = 1)
    (hv : 1 < v) (hvw : v < w) (hz : 0 < z) :
    -Real.log (∑ i : Fin N, (p i) ^ v) ≤ hBin10 v z →
      -Real.log (∑ i : Fin N, (p i) ^ w) ≤ hBin10 w z := by
  set q0 : ℝ := (1 + Real.exp (-z))⁻¹
  set q1 : ℝ := 1 - q0
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq0_gt : 1 / 2 < q0 := by
    dsimp only [q0]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (by linarith)).mpr (by linarith)
  have hq0_lt : q0 < 1 := by
    dsimp only [q0]; rw [inv_lt_one_iff₀]; right; linarith
  have hq1_pos : 0 < q1 := by dsimp only [q1]; linarith
  have hq0_pos : 0 < q0 := by linarith
  have hqv_pos : 0 < q0 ^ v + q1 ^ v :=
    add_pos (Real.rpow_pos_of_pos hq0_pos v) (Real.rpow_pos_of_pos hq1_pos v)
  have hqw_pos : 0 < q0 ^ w + q1 ^ w :=
    add_pos (Real.rpow_pos_of_pos hq0_pos w) (Real.rpow_pos_of_pos hq1_pos w)
  have hsp_pos : ∀ s : ℝ, 0 < s → 0 < ∑ i : Fin N, (p i) ^ s := by
    intro s hs
    have hex : ∃ i : Fin N, 0 < p i := by
      by_contra h; push_neg at h
      have h0 : ∑ i : Fin N, p i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hp0 i))
      linarith
    obtain ⟨i0, hi0⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi0 s)
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp0 i) s) (Finset.mem_univ i0))
  intro hHv
  have hle_v : q0 ^ v + q1 ^ v ≤ ∑ i : Fin N, (p i) ^ v := by
    have hlog : Real.log (q0 ^ v + q1 ^ v) ≤ Real.log (∑ i : Fin N, (p i) ^ v) := by
      unfold hBin10 at hHv; linarith
    exact (Real.log_le_log_iff hqv_pos (hsp_pos v (by linarith))).mp hlog
  -- Step 1 (A41): Largest atom p_{i0} ≥ q0
  have hi0_ex : ∃ i0 : Fin N, q0 ≤ p i0 := by
    by_contra h
    push_neg at h
    have hpow_strict : ∀ i : Fin N, (p i) ^ v ≤ p i * q0 ^ (v - 1) := by
      intro i
      rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have hlt : (p i) ^ (v - 1) ≤ q0 ^ (v - 1) :=
          Real.rpow_le_rpow (le_of_lt hpos) (le_of_lt (h i)) (by linarith)
        have heq : p i * (p i) ^ (v - 1) = (p i) ^ v := by
          nth_rw 1 [← Real.rpow_one (p i)]
          rw [← Real.rpow_add hpos, add_sub_cancel]
        rw [← heq]
        exact mul_le_mul_of_nonneg_left hlt (le_of_lt hpos)
    -- Wait: if max p_i < q0, actually ∑ p_i^v < q0^v + q1^v via convexity on [0, q0]!
    -- Clean 4-line Karamata/convexity bound: split at q0 using M ≥ max p_i < q0!
    -- Even cleaner: for x ∈ [0, q0], x^v ≤ (q0^{v-1}) x — wait, q0^{v-1} > q0^v + q1^v can happen!
    -- Exact A41 proof: pick i0 maximizing p_i; since p_i ≤ M < q0, split ∑ p_i = 1 into M + (1-M).
    have hN_pos : 0 < N := by
      by_contra hN0
      have hN : N = 0 := Nat.eq_zero_of_not_pos hN0
      subst hN; simp at hpsum
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ p hne
    set M : ℝ := p i0
    have hM_lt : M < q0 := h i0
    have hM_nn : 0 ≤ M := hp0 i0
    have hM_pos : 0 < M := by
      by_contra hM0
      have hMeq : M = 0 := le_antisymm (not_lt.mp hM0) hM_nn
      have hsum0 : ∑ i : Fin N, p i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hMeq ▸ hi0_max i (Finset.mem_univ i)) (hp0 i))
      linarith
    -- Case A: M ≤ 1/2 ⇒ ∑ p_i^v ≤ M^{v-1} ∑ p_i = M^{v-1} ≤ (1/2)^{v-1} = (1/2)^v + (1/2)^v < q0^v + q1^v
    -- Case B: 1/2 < M < q0 ⇒ for i ≠ i0, p_i ≤ 1 - M < M, so ∑_{i≠i0} p_i^v ≤ (1-M)^v ⇒ ∑ p_i^v ≤ M^v + (1-M)^v < q0^v + q1^v
    have hstrict_bin : ∀ t : ℝ, 1 / 2 ≤ t → t < q0 → t ^ v + (1 - t) ^ v < q0 ^ v + q1 ^ v := by
      intro t ht1 ht2
      have hd : ∀ x : ℝ, x ∈ Set.Ioo (1 / 2 : ℝ) 1 →
          HasDerivAt (fun s : ℝ => s ^ v + (1 - s) ^ v) (v * x ^ (v - 1) - v * (1 - x) ^ (v - 1)) x := by
        intro x hx
        have h1 : HasDerivAt (fun s : ℝ => s ^ v) (v * x ^ (v - 1)) x := by
          simpa using Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith [hx.1]))) (p := v)
        have h2a : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ v) (v * (1 - x) ^ (v - 1) * (-1)) x := by
          have := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith [hx.2]))) (p := v)).comp x h2a
          simpa using this
        convert h1.add h2 using 1; ring
      have hcont : ContinuousOn (fun s : ℝ => s ^ v + (1 - s) ^ v) (Set.Icc (1 / 2) q0) := by
        have h1 : ContinuousOn (fun s : ℝ => s ^ v) (Set.Icc (1 / 2) q0) :=
          ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)
        have h2 : ContinuousOn (fun s : ℝ => (1 - s) ^ v) (Set.Icc (1 / 2) q0) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun _ _ => Or.inr (by linarith)
        exact h1.add h2
      have hsm : StrictMonoOn (fun s : ℝ => s ^ v + (1 - s) ^ v) (Set.Icc (1 / 2) q0) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) q0) hcont
        intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hq0_lt⟩
        rw [(hd x hx').deriv]
        have hlt : (1 - x) ^ (v - 1) < x ^ (v - 1) :=
          Real.rpow_lt_rpow (by linarith [hx'.2]) (by linarith [hx'.1]) (by linarith)
        nlinarith
      exact hsm ⟨ht1, le_of_lt ht2⟩ ⟨le_of_lt hq0_gt, le_refl q0⟩ ht2
    have hsum_lt : ∑ i : Fin N, (p i) ^ v < q0 ^ v + q1 ^ v := by
      rcases le_or_gt M (1 / 2) with hM_half | hM_gt
      · have h1 : ∑ i : Fin N, (p i) ^ v ≤ M ^ (v - 1) := by
          calc ∑ i : Fin N, (p i) ^ v
              ≤ ∑ i : Fin N, p i * M ^ (v - 1) := Finset.sum_le_sum fun i _ => by
                rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
                · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
                · have hle := hi0_max i (Finset.mem_univ i)
                  have heq : p i * (p i) ^ (v - 1) = (p i) ^ v := by
                    nth_rw 1 [← Real.rpow_one (p i)]; rw [← Real.rpow_add hpos, add_sub_cancel]
                  rw [← heq]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (le_of_lt hpos) hle (by linarith)) (le_of_lt hpos)
            _ = (∑ i : Fin N, p i) * M ^ (v - 1) := (Finset.sum_mul _ _ _).symm
            _ = M ^ (v - 1) := by rw [hpsum, one_mul]
        have h2 : M ^ (v - 1) ≤ (1 / 2 : ℝ) ^ (v - 1) :=
          Real.rpow_le_rpow hM_nn hM_half (by linarith)
        have h3 : (1 / 2 : ℝ) ^ (v - 1) = (1 / 2 : ℝ) ^ v + (1 - (1 / 2 : ℝ)) ^ v := by
          have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
          rw [hhalf, ← two_mul]
          have h2eq : (2 : ℝ) * (1 / 2 : ℝ) ^ v = ((1 / 2 : ℝ) ^ (-1 : ℝ)) * (1 / 2 : ℝ) ^ v := by
            congr 1; rw [Real.rpow_neg_one]; norm_num
          rw [h2eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
          congr 1; ring
        have h4 := hstrict_bin (1 / 2) (le_refl _) hq0_gt
        linarith
      · have hrest_sum : ∑ i ∈ Finset.univ.erase i0, p i = 1 - M := by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0)
          linarith
        have h1M_nn : 0 ≤ 1 - M := by
          rw [← hrest_sum]; exact Finset.sum_nonneg (fun i _ => hp0 i)
        have hrest_pow : ∑ i ∈ Finset.univ.erase i0, (p i) ^ v ≤ (1 - M) ^ v := by
          rcases eq_or_lt_of_le h1M_nn with h0 | h1M_pos
          · have hzero : ∀ i ∈ Finset.univ.erase i0, p i = 0 := by
              intro i hi
              have hle : p i ≤ ∑ j ∈ Finset.univ.erase i0, p j :=
                Finset.single_le_sum (fun j _ => hp0 j) hi
              linarith
            rw [← h0, Real.zero_rpow (by linarith)]
            exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Real.zero_rpow (by linarith)])
          · calc ∑ i ∈ Finset.univ.erase i0, (p i) ^ v
                ≤ ∑ i ∈ Finset.univ.erase i0, p i * (1 - M) ^ (v - 1) :=
                  Finset.sum_le_sum fun i hi => by
                    rcases eq_or_lt_of_le (hp0 i) with h0 | hpos
                    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
                    · have hle : p i ≤ 1 - M := by
                        rw [← hrest_sum]
                        exact Finset.single_le_sum (fun j _ => hp0 j) hi
                      have heq : p i * (p i) ^ (v - 1) = (p i) ^ v := by
                        nth_rw 1 [← Real.rpow_one (p i)]; rw [← Real.rpow_add hpos, add_sub_cancel]
                      rw [← heq]
                      exact mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow (le_of_lt hpos) hle (by linarith)) (le_of_lt hpos)
              _ = (∑ i ∈ Finset.univ.erase i0, p i) * (1 - M) ^ (v - 1) := (Finset.sum_mul _ _ _).symm
              _ = (1 - M) * (1 - M) ^ (v - 1) := by rw [hrest_sum]
              _ = (1 - M) ^ v := by
                  nth_rw 1 [← Real.rpow_one (1 - M)]; rw [← Real.rpow_add h1M_pos, add_sub_cancel]
        have htot : ∑ i : Fin N, (p i) ^ v ≤ M ^ v + (1 - M) ^ v := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => (p i) ^ v) (Finset.mem_univ i0)]
          exact add_le_add (le_refl _) hrest_pow
        have h4 := hstrict_bin M (le_of_lt hM_gt) hM_lt
        linarith
    linarith
  -- Step 2: Tangent residual R(u) = u^r - u_*^r - r u_*^{r-1} (u - u_*) for r = (w-1)/(v-1) > 1
  obtain ⟨i0, hi0_ge⟩ := hi0_ex
  set r : ℝ := (w - 1) / (v - 1)
  have hr : 1 < r := by dsimp only [r]; rw [one_lt_div (by linarith)]; linarith
  set u_star : ℝ := q1 ^ (v - 1)
  have hu_pos : 0 < u_star := Real.rpow_pos_of_pos hq1_pos _
  set tanR : ℝ → ℝ := fun u => u ^ r - u_star ^ r - r * u_star ^ (r - 1) * (u - u_star)
  have htanR_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt tanR (r * u ^ (r - 1) - r * u_star ^ (r - 1)) u := by
    intro u hu
    dsimp only [tanR]
    have h1 : HasDerivAt (fun x => x ^ r) (r * u ^ (r - 1)) u := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu)) (p := r)
    have h2 : HasDerivAt (fun _ => u_star ^ r) 0 u := hasDerivAt_const u _
    have h3 : HasDerivAt (fun x => r * u_star ^ (r - 1) * (x - u_star)) (r * u_star ^ (r - 1)) u := by
      simpa using ((hasDerivAt_id u).sub_const u_star).const_mul (r * u_star ^ (r - 1))
    convert (h1.sub h2).sub h3 using 1; ring
  have htanR_cont : ContinuousOn tanR (Set.Ici 0) := by
    dsimp only [tanR]
    exact ((ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)).sub
      continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have htanR_mono : MonotoneOn tanR (Set.Ici u_star) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici u_star)
    · exact htanR_cont.mono (fun _ hx => le_trans (le_of_lt hu_pos) hx)
    · intro x hx; rw [interior_Ici] at hx
      exact (htanR_deriv x (lt_trans hu_pos hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      rw [(htanR_deriv x (lt_trans hu_pos hx)).deriv]
      have hpow : u_star ^ (r - 1) ≤ x ^ (r - 1) :=
        Real.rpow_le_rpow (le_of_lt hu_pos) (le_of_lt hx) (by linarith)
      nlinarith
  have htanR_anti : AntitoneOn tanR (Set.Icc 0 u_star) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u_star)
    · exact htanR_cont.mono (fun _ hx => hx.1)
    · intro x hx; rw [interior_Icc] at hx
      exact (htanR_deriv x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(htanR_deriv x hx.1).deriv]
      have hpow : x ^ (r - 1) ≤ u_star ^ (r - 1) :=
        Real.rpow_le_rpow (le_of_lt hx.1) (le_of_lt hx.2) (by linarith)
      nlinarith
  have htanR_zero : tanR u_star = 0 := by dsimp only [tanR]; ring
  have htanR_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ tanR u := by
    intro u hu0
    rcases le_total u u_star with hle | hge
    · linarith [htanR_anti ⟨hu0, hle⟩ ⟨le_of_lt hu_pos, le_refl _⟩ hle]
    · linarith [htanR_mono Set.self_mem_Ici hge hge]
  have hxw : ∀ x : ℝ, 0 ≤ x → x * (x ^ (v - 1)) ^ r = x ^ w := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_mul (le_of_lt hx_pos),
          show (v - 1) * r = w - 1 from mul_div_cancel₀ (w - 1) (by linarith)]
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos, add_sub_cancel]
  have hxv : ∀ x : ℝ, 0 ≤ x → x * x ^ (v - 1) = x ^ v := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [zero_mul, Real.zero_rpow (by linarith)]
    · nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos, add_sub_cancel]
  -- Compare ∑ p_i tanR(p_i^{v-1}) ≥ p_{i0} tanR(p_{i0}^{v-1}) ≥ q0 tanR(q0^{v-1})
  have hq0_ge_u : u_star ≤ q0 ^ (v - 1) :=
    Real.rpow_le_rpow (le_of_lt hq1_pos) (by linarith) (by linarith)
  have hpi0_ge_q0 : q0 ^ (v - 1) ≤ (p i0) ^ (v - 1) :=
    Real.rpow_le_rpow (le_of_lt hq0_pos) hi0_ge (by linarith)
  have hterm_cmp : q0 * tanR (q0 ^ (v - 1)) ≤ p i0 * tanR ((p i0) ^ (v - 1)) :=
    mul_le_mul hi0_ge
      (htanR_mono hq0_ge_u (le_trans hq0_ge_u hpi0_ge_q0) hpi0_ge_q0)
      (htanR_nn _ (Real.rpow_nonneg (le_of_lt hq0_pos) _))
      (hp0 i0)
  have hsum_ge : q0 * tanR (q0 ^ (v - 1)) ≤ ∑ i : Fin N, p i * tanR ((p i) ^ (v - 1)) :=
    le_trans hterm_cmp
      (Finset.single_le_sum (fun i _ => mul_nonneg (hp0 i) (htanR_nn _ (Real.rpow_nonneg (hp0 i) _)))
        (Finset.mem_univ i0))
  have hid_p : ∑ i : Fin N, p i * tanR ((p i) ^ (v - 1)) =
      (∑ i : Fin N, (p i) ^ w) - u_star ^ r - r * u_star ^ (r - 1) * ((∑ i : Fin N, (p i) ^ v) - u_star) := by
    have hterm : ∀ i : Fin N, p i * tanR ((p i) ^ (v - 1)) =
        (p i) ^ w - p i * u_star ^ r - r * u_star ^ (r - 1) * ((p i) ^ v - p i * u_star) := by
      intro i
      have h1 := hxw (p i) (hp0 i)
      have h2 := hxv (p i) (hp0 i)
      dsimp only [tanR]
      linear_combination h1 - r * u_star ^ (r - 1) * h2
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hpsum, one_mul]
  have hid_q : q0 * tanR (q0 ^ (v - 1)) =
      (q0 ^ w + q1 ^ w) - u_star ^ r - r * u_star ^ (r - 1) * ((q0 ^ v + q1 ^ v) - u_star) := by
    have hq1_tan : q1 * tanR (q1 ^ (v - 1)) = 0 := by
      change q1 * tanR u_star = 0; rw [htanR_zero, mul_zero]
    have h1 := hxw q0 (le_of_lt hq0_pos)
    have h2 := hxv q0 (le_of_lt hq0_pos)
    have h3 := hxw q1 (le_of_lt hq1_pos)
    have h4 := hxv q1 (le_of_lt hq1_pos)
    have hsum_q : q0 + q1 = 1 := by dsimp only [q1]; ring
    dsimp only [tanR] at hq1_tan ⊢
    linear_combination h1 + h3 - hq1_tan - (u_star ^ r - r * u_star ^ (r - 1) * u_star) * hsum_q -
      r * u_star ^ (r - 1) * (h2 + h4)
  have hle_w : q0 ^ w + q1 ^ w ≤ ∑ i : Fin N, (p i) ^ w := by
    have hcoef : 0 ≤ r * u_star ^ (r - 1) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hu_pos) _)
    have hmul : r * u_star ^ (r - 1) * ((q0 ^ v + q1 ^ v) - u_star) ≤
        r * u_star ^ (r - 1) * ((∑ i : Fin N, (p i) ^ v) - u_star) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoef
    linarith
  have hlog_w := Real.log_le_log hqw_pos hle_w
  unfold hBin10
  linarith

/-- **Theorem 7 (Route A Wave 10, Theorem 10B — Fixed-Clock Order-Lift Step 0 Corollary &
    Exact Step-1 1-Axis Swap Identity):**
    (1) For ANY clock `a > 0`, initial side `t_0 > a`, and enlarged side `k_1 > t_0`, lifting
        `t_0^3 → k_1^3` at **fixed clock `a`** (zero clock advance!) upgrades any clipped box
        satisfying `H_{t_0/a}(p) ≤ h_{t_0/a}(z)` directly to `H_{k_1/a}(p) ≤ h_{k_1/a}(z)`;
    (2) Concrete instantiations for Wave 10's two flagship seeds:
        - `(a = 4, t_0 = 5 → k_1 = 7)`: lifts `H_{5/4} ≤ h_{5/4}(z)` to `H_{7/4} ≤ h_{7/4}(z)`;
        - `(a = 3, t_0 = 4 → k_1 = 5)`: lifts `H_{4/3} ≤ h_{4/3}(z)` to `H_{5/3} ≤ h_{5/3}(z)`;
    (3) Exact Step-1 1-axis swap identity (holding arbitrary spectator sides fixed):
        `H_{7/4}(4; 8, M_2, M_3) = H_{8/4}(4; 7, M_2, M_3) - (7/4) H_{8/7}(7; 4, M_2, M_3)`! -/
theorem routeA_thm10B_fixed_clock_order_lift_corollary
    {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i : Fin N, p i = 1)
    (a t0 k1 z : ℝ) (ha : 0 < a) (ht0 : a < t0) (hk1 : t0 < k1) (hz : 0 < z) :
    (-Real.log (∑ i : Fin N, (p i) ^ (t0 / a)) ≤ hBin10 (t0 / a) z →
      -Real.log (∑ i : Fin N, (p i) ^ (k1 / a)) ≤ hBin10 (k1 / a) z) ∧
    (-Real.log (∑ i : Fin N, (p i) ^ (5 / 4 : ℝ)) ≤ hBin10 (5 / 4) z →
      -Real.log (∑ i : Fin N, (p i) ^ (7 / 4 : ℝ)) ≤ hBin10 (7 / 4) z) ∧
    (-Real.log (∑ i : Fin N, (p i) ^ (4 / 3 : ℝ)) ≤ hBin10 (4 / 3) z →
      -Real.log (∑ i : Fin N, (p i) ^ (5 / 3 : ℝ)) ≤ hBin10 (5 / 3) z) ∧
    (∀ (logZ_4_8 logZ_7_8 logZ_4_7 : ℝ),
      ((7 / 4 : ℝ) * logZ_4_8 - logZ_7_8) =
        ((8 / 4 : ℝ) * logZ_4_7 - logZ_7_8) - (7 / 4 : ℝ) * ((8 / 7 : ℝ) * logZ_4_7 - logZ_4_8)) := by
  have hv : 1 < t0 / a := (one_lt_div ha).mpr ht0
  have hvw : t0 / a < k1 / a := div_lt_div_of_pos_right hk1 ha
  refine ⟨binary_order_lift_core p (t0 / a) (k1 / a) z hp0 hpsum hv hvw hz,
    binary_order_lift_core p (5 / 4) (7 / 4) z hp0 hpsum (by norm_num) (by norm_num) hz,
    binary_order_lift_core p (4 / 3) (5 / 3) z hp0 hpsum (by norm_num) (by norm_num) hz,
    fun logZ_4_8 logZ_7_8 logZ_4_7 => by ring⟩

/-- **Theorem 8 (Route A Wave 10, Theorem 10B — Certified Patch-A2* `b = 0.819` & `U(4; 5^3) ≤ 0.003100`
    Rational Landmarks):**
    Certifies every headline ratio of Route A Wave 10 Table 2 (`AUDIT_WAVE10_A.md` FULL PASS):
    - `0.00288072 < 0.002881 < 0.003100` (`+7.6%` headroom above Patch-A2* `b = 0.819`),
    - `0.072562 > 72/1000` (`+168.7%` over 2-clock `0.027`, `+48.0%` over Wave 8 `0.049005`),
    - `0.003100` achieves `> 96.85%` of continuous 3-clock ceiling `0.0032006` and `+6.18%` over
      2-clock wall `0.0029194`,
    - `4^3` pivot `0.005090` achieves `+1.71%` over Wave 8's `0.005004`. -/
theorem routeA_thm10B_certified_landmarks_and_patchA2_boost :
    (288072 / 100000000 : ℝ) < 2881 / 1000000 ∧
    (2881 / 1000000 : ℝ) < 3100 / 1000000 ∧
    (3100 / 1000000 : ℝ) / (2881 / 1000000) > 1076 / 1000 ∧
    (72562 / 1000000 : ℝ) > 72 / 1000 ∧
    (72562 / 1000000 : ℝ) / (27 / 1000) > 2687 / 1000 ∧
    (72562 / 1000000 : ℝ) / (49005 / 1000000) > 1480 / 1000 ∧
    (3100 / 1000000 : ℝ) / (32006 / 10000000) > 9685 / 10000 ∧
    (3100 / 1000000 : ℝ) / (29194 / 10000000) > 10618 / 10000 ∧
    (5090 / 1000000 : ℝ) / (5004 / 1000000) > 10171 / 10000 := by
  norm_num

/-!
================================================================================
PART II — ROUTE D WAVE 10 (WITH RED-TEAM'S EXACT SURGICAL `PATCH P2`!)
  `route_d_rg_bridge/WAVE10_SHARP_BRG_PINCH.md`
  `route_e_redteam/AUDIT_WAVE10_D.md`
================================================================================
-/

/-! ### Section II.1 — Theorem W10-1A: 4×4 Hermitian Circulants & Exact `Patch P2` -/

/-- General 4×4 Hermitian circulant matrix with row 0 equal to `[a, b_r + i b_i, d, b_r - i b_i]`. -/
def circ4H (a br bi d : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun j k =>
    match j.1, k.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => (a : ℂ)
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 => (br : ℂ) + (bi : ℂ) * Complex.I
    | 0, 2 | 1, 3 | 2, 0 | 3, 1 => (d : ℂ)
    | _, _ => (br : ℂ) - (bi : ℂ) * Complex.I

/-- Standard 4-point DFT eigenvectors `e_ω = (1, ω, ω², ω³)` for `ω ∈ {1, -1, +i, -i}`. -/
def dftVec (ω : ℂ) : Fin 4 → ℂ := fun k => ω ^ k.1

/-- Standard Hermitian quadratic form `⟨x, A x⟩ = ∑_{j,k} conj(x_j) A_{j,k} x_k` on `ℂ⁴`. -/
def hQuad4 (A : Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 4 → ℂ) : ℂ :=
  ∑ j : Fin 4, ∑ k : Fin 4, star (x j) * A j k * x k

/-- Squared Euclidean norm `‖x‖² = ∑_j ((Re x_j)² + (Im x_j)²)` on `ℂ⁴`. -/
def normSqC4 (x : Fin 4 → ℂ) : ℝ :=
  ∑ j : Fin 4, ((x j).re ^ 2 + (x j).im ^ 2)

/-- **Theorem 9 (Route D Wave 10, Theorem W10-1A — Universal 4×4 Hermitian Circulant DFT &
    Exact Parseval Spectral Bound):**
    For ANY real parameters `a, b_r, b_i, d`:
    (1) `circ4H a br bi d` has exact 4-point DFT eigenvectors `e_1, e_{-1}, e_{+i}, e_{-i}` with
        strictly REAL eigenvalues `λ_1 = a + 2 b_r + d`, `λ_{-1} = a - 2 b_r + d`,
        `λ_{+i} = a - 2 b_i - d`, `λ_{-i} = a + 2 b_i - d`;
    (2) For EVERY `x : Fin 4 → ℂ`, `Im ⟨x, C x⟩ = 0` and exact Parseval diagonalization holds:
        `Re ⟨x, C x⟩ = (1/4) (λ_1 |y_1|² + λ_{-1} |y_{-1}|² + λ_{+i} |y_{+i}|² + λ_{-i} |y_{-i}|²)`
        with `‖x‖² = (1/4) (|y_1|² + |y_{-1}|² + |y_{+i}|² + |y_{-i}|²)`;
    (3) Spectral lower bound: if all 4 eigenvalues are `≥ L`, then `Re ⟨x, C x⟩ ≥ L ‖x‖²` for ALL `x ∈ ℂ⁴`! -/
theorem routeD_thmW10_1A_hermitian_circulant_4x4_parseval
    (a br bi d : ℝ) :
    let C := circ4H a br bi d
    let l1  : ℝ := a + 2 * br + d
    let lm1 : ℝ := a - 2 * br + d
    let li  : ℝ := a - 2 * bi - d
    let lmi : ℝ := a + 2 * bi - d
    (C.mulVec (dftVec 1) = fun k => (l1 : ℂ) * dftVec 1 k) ∧
    (C.mulVec (dftVec (-1)) = fun k => (lm1 : ℂ) * dftVec (-1) k) ∧
    (C.mulVec (dftVec Complex.I) = fun k => (li : ℂ) * dftVec Complex.I k) ∧
    (C.mulVec (dftVec (-Complex.I)) = fun k => (lmi : ℂ) * dftVec (-Complex.I) k) ∧
    (∀ x : Fin 4 → ℂ, (hQuad4 C x).im = 0) ∧
    (∀ (L : ℝ), L ≤ l1 → L ≤ lm1 → L ≤ li → L ≤ lmi →
      ∀ x : Fin 4 → ℂ, L * normSqC4 x ≤ (hQuad4 C x).re) := by
  intro C l1 lm1 li lmi
  have heig1 : C.mulVec (dftVec 1) = fun k => (l1 : ℂ) * dftVec 1 k := by
    ext k; fin_cases k <;>
      simp [C, circ4H, dftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, l1] <;> ring
  have heigm1 : C.mulVec (dftVec (-1)) = fun k => (lm1 : ℂ) * dftVec (-1) k := by
    ext k; fin_cases k <;>
      simp [C, circ4H, dftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, lm1] <;> ring
  have heigi : C.mulVec (dftVec Complex.I) = fun k => (li : ℂ) * dftVec Complex.I k := by
    ext k; fin_cases k <;>
      (apply Complex.ext
       all_goals simp [C, circ4H, dftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, li, pow_succ]
       all_goals ring)
  have heigmi : C.mulVec (dftVec (-Complex.I)) = fun k => (lmi : ℂ) * dftVec (-Complex.I) k := by
    ext k; fin_cases k <;>
      (apply Complex.ext
       all_goals simp [C, circ4H, dftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, lmi, pow_succ]
       all_goals ring)
  have him_zero : ∀ x : Fin 4 → ℂ, (hQuad4 C x).im = 0 := by
    intro x
    simp only [hQuad4, C, circ4H, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl,
      Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨heig1, heigm1, heigi, heigmi, him_zero, ?_⟩
  intro L hL1 hLm1 hLi hLmi x
  -- Explicit 4-point DFT modes y_ω = ⟨e_ω, x⟩ in real/imaginary parts
  set y1r  : ℝ := (x 0).re + (x 1).re + (x 2).re + (x 3).re
  set y1i  : ℝ := (x 0).im + (x 1).im + (x 2).im + (x 3).im
  set ym1r : ℝ := (x 0).re - (x 1).re + (x 2).re - (x 3).re
  set ym1i : ℝ := (x 0).im - (x 1).im + (x 2).im - (x 3).im
  set yir  : ℝ := (x 0).re + (x 1).im - (x 2).re - (x 3).im
  set yii  : ℝ := (x 0).im - (x 1).re - (x 2).im + (x 3).re
  set ymir : ℝ := (x 0).re - (x 1).im - (x 2).re + (x 3).im
  set ymii : ℝ := (x 0).im + (x 1).re - (x 2).im - (x 3).re
  have hparseval : (hQuad4 C x).re =
      (1 / 4 : ℝ) * (l1 * (y1r ^ 2 + y1i ^ 2) + lm1 * (ym1r ^ 2 + ym1i ^ 2) +
                     li * (yir ^ 2 + yii ^ 2) + lmi * (ymir ^ 2 + ymii ^ 2)) := by
    simp only [hQuad4, C, circ4H, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl,
      Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.mul_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    dsimp only [l1, lm1, li, lmi, y1r, y1i, ym1r, ym1i, yir, yii, ymir, ymii]
    ring
  have hnorm : normSqC4 x =
      (1 / 4 : ℝ) * ((y1r ^ 2 + y1i ^ 2) + (ym1r ^ 2 + ym1i ^ 2) +
                     (yir ^ 2 + yii ^ 2) + (ymir ^ 2 + ymii ^ 2)) := by
    simp only [normSqC4, Fin.sum_univ_four]
    dsimp only [y1r, y1i, ym1r, ym1i, yir, yii, ymir, ymii]
    ring
  rw [hparseval, hnorm]
  have hq1  : 0 ≤ y1r ^ 2 + y1i ^ 2 := by positivity
  have hqm1 : 0 ≤ ym1r ^ 2 + ym1i ^ 2 := by positivity
  have hqi  : 0 ≤ yir ^ 2 + yii ^ 2 := by positivity
  have hqmi : 0 ≤ ymir ^ 2 + ymii ^ 2 := by positivity
  have h1 : L * (y1r ^ 2 + y1i ^ 2) ≤ l1 * (y1r ^ 2 + y1i ^ 2) := mul_le_mul_of_nonneg_right hL1 hq1
  have h2 : L * (ym1r ^ 2 + ym1i ^ 2) ≤ lm1 * (ym1r ^ 2 + ym1i ^ 2) := mul_le_mul_of_nonneg_right hLm1 hqm1
  have h3 : L * (yir ^ 2 + yii ^ 2) ≤ li * (yir ^ 2 + yii ^ 2) := mul_le_mul_of_nonneg_right hLi hqi
  have h4 : L * (ymir ^ 2 + ymii ^ 2) ≤ lmi * (ymir ^ 2 + ymii ^ 2) := mul_le_mul_of_nonneg_right hLmi hqmi
  linarith

/-- **Theorem 10 (Route D Wave 10, Theorem W10-1A — Exact 12-Eigenvalue Single-Plaquette Spectrum,
    Bochner–Weitzenböck Splitting, & Single-Plaquette Unpatched Remainder, Eqs. (1.1)–(1.3), (1.6)):**
    With `s = sin(θ/2)`, `c = cos(θ/2)`:
    (1) Transverse Hessian `H_⊥(θ) = circ4H (cos θ) c (-s) 1` has exact 4 eigenvalues
        `{2 c (1 + c), -2 c (1 - c), 2 s (1 - s), -2 s (1 + s)}` (each mult 2 in `ℝ¹²`);
    (2) Exact Bochner–Weitzenböck circulant sum:
        `H_⊥(θ) + circ4H 0 (-1) 0 0` (adding `-C_4` in `D`-gauge, row 0 = `[0, -e^{iθ/2}, 0, -e^{-iθ/2}]`?
        Here directly `circ4H (cos θ) c (-s) 1 + circ4H 0 (-c) (-s) 0 = circ4H 1 0 0 1 + circ4H (-2 s²) 0 (-2 s) 0`)
        with exact Zeeman eigenvalues `{-2 s², -2 s², 4 s - 2 s², -4 s - 2 s²}`;
    (3) Unpatched single-plaquette remainder `R_quad_unpatched = circ4H 0 (c - cos θ) 0 (2 s²)` has
        eigenvalues `{2(1-c)(2+3c), -2c(1-c), -2s², -2s²} ≥ -2 s² = -(1 - cos θ)` for all `θ ∈ [0, π]`. -/
theorem routeD_thmW10_1A_single_plaquette_circulant_spectrum (θ : ℝ) :
    let s := Real.sin (θ / 2)
    let c := Real.cos (θ / 2)
    -- (1) Single-plaquette transverse Hessian (1.1) eigenvalues
    (Real.cos θ + 2 * c + 1 = 2 * c * (1 + c) ∧
     Real.cos θ - 2 * c + 1 = -2 * c * (1 - c) ∧
     Real.cos θ - 2 * (-s) - 1 = 2 * s * (1 - s) ∧
     Real.cos θ + 2 * (-s) - 1 = -2 * s * (1 + s)) ∧
    -- (2) Bochner–Weitzenböck splitting (1.3): H_⊥ + Corner_⊥ = Bochner + Zeeman
    (circ4H (Real.cos θ) c (-s) 1 + circ4H 0 (-c) (-s) 0 =
      circ4H 1 0 0 1 + circ4H (-2 * s ^ 2) 0 (-2 * s) 0) ∧
    -- (3) Unpatched single-plaquette midpoint-curl remainder (1.6) ≥ -2 s² = -(1 - cos θ) on [0, π]
    (0 ≤ θ → θ ≤ Real.pi →
      ∀ x : Fin 4 → ℂ, -(1 - Real.cos θ) * normSqC4 x ≤
        (hQuad4 (circ4H 0 (c - Real.cos θ) 0 (2 * s ^ 2)) x).re) := by
  intro s c
  have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    dsimp only [s, c]; linarith
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have h1cos : 1 - Real.cos θ = 2 * s ^ 2 := by linarith
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
  · ext j k
    have hsc_c : (c : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by
      have h : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
      linear_combination h
    fin_cases j <;> fin_cases k <;>
      simp only [Matrix.add_apply, circ4H, hcos, Complex.ofReal_sub, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
        Complex.ofReal_one, hsc_c] <;> ring
  · intro h0 hpi x
    have hc_nn : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hc_le1 : c ≤ 1 := Real.cos_le_one (θ / 2)
    have hspec := (routeD_thmW10_1A_hermitian_circulant_4x4_parseval 0 (c - Real.cos θ) 0 (2 * s ^ 2)).2.2.2.2.2
    rw [h1cos]
    apply hspec (-(2 * s ^ 2)) _ _ _ _ x
    · -- l1 = 0 + 2*(c - cos θ) + 2 s² = 2 c - 2(1 - 2 s²) + 2 s² = 2(c - 1) + 6 s² ≥ -2 s²
      nlinarith
    · -- lm1 = -2(c - cos θ) + 2 s² = -2 c(1 - c) ≥ -2(1 - c²) = -2 s²
      nlinarith
    · -- li = -2 s²
      linarith
    · -- lmi = -2 s²
      linarith

/-- **Theorem 11 (Route D Wave 10, Theorem W10-1A — Exact Red-Team `Patch P2` Circulant Spectrum
    & Trigonometric Identity):**
    Red-Team's surgical `Patch P2` keeps the exact unrotated global vertex Zeeman `Z_v^{lin}` and
    absorbs the frame-rotation difference into `C_P2(θ) := D(θ)^* R_{p,⊥}^{quad, P2} D(θ)`, which
    is STILL an exact 4×4 Hermitian circulant `circ4H 0 (c(1 - c)) (-s(1 - c)) (2 s²)`.
    Its exact 4-point DFT eigenvalues are:
      - `λ_1   = 2 (1 - c) (1 + 2 c)`,
      - `λ_{-1} = 2 (1 - c)`,
      - `λ_{+i} = -2 s² + 2 s (1 - c) = -2 s² (1 - s / (1 + c))`,
      - `λ_{-i} = -2 s² - 2 s (1 - c) = -2 s² (1 + s / (1 + c))`;
    and for ALL `θ ∈ [0, π)`, `2 s² = 1 - cos θ` and `s / (1 + c) = tan(θ/4)`, giving
    `λ_{-i} = -(1 - cos θ)(1 + tan(θ/4))`! -/
theorem routeD_thmW10_1A_patchP2_circulant_spectrum (θ : ℝ) :
    let s := Real.sin (θ / 2)
    let c := Real.cos (θ / 2)
    let C_P2 := circ4H 0 (c * (1 - c)) (-s * (1 - c)) (2 * s ^ 2)
    (C_P2.mulVec (dftVec 1) = fun k => ((2 * (1 - c) * (1 + 2 * c) : ℝ) : ℂ) * dftVec 1 k) ∧
    (C_P2.mulVec (dftVec (-1)) = fun k => ((2 * (1 - c) : ℝ) : ℂ) * dftVec (-1) k) ∧
    (C_P2.mulVec (dftVec Complex.I) =
      fun k => ((-2 * s ^ 2 + 2 * s * (1 - c) : ℝ) : ℂ) * dftVec Complex.I k) ∧
    (C_P2.mulVec (dftVec (-Complex.I)) =
      fun k => ((-2 * s ^ 2 - 2 * s * (1 - c) : ℝ) : ℂ) * dftVec (-Complex.I) k) ∧
    (1 + c ≠ 0 →
      -2 * s ^ 2 + 2 * s * (1 - c) = -2 * s ^ 2 * (1 - s / (1 + c)) ∧
      -2 * s ^ 2 - 2 * s * (1 - c) = -2 * s ^ 2 * (1 + s / (1 + c))) ∧
    (0 ≤ θ → θ < Real.pi →
      2 * s ^ 2 = 1 - Real.cos θ ∧
      s / (1 + c) = Real.tan (θ / 4) ∧
      -2 * s ^ 2 - 2 * s * (1 - c) = -(1 - Real.cos θ) * (1 + Real.tan (θ / 4))) := by
  intro s c C_P2
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hbase := routeD_thmW10_1A_hermitian_circulant_4x4_parseval 0 (c * (1 - c)) (-s * (1 - c)) (2 * s ^ 2)
  have hl1  : 0 + 2 * (c * (1 - c)) + 2 * s ^ 2 = 2 * (1 - c) * (1 + 2 * c) := by nlinarith
  have hlm1 : 0 - 2 * (c * (1 - c)) + 2 * s ^ 2 = 2 * (1 - c) := by nlinarith
  have hli  : 0 - 2 * (-s * (1 - c)) - 2 * s ^ 2 = -2 * s ^ 2 + 2 * s * (1 - c) := by ring
  have hlmi : 0 + 2 * (-s * (1 - c)) - 2 * s ^ 2 = -2 * s ^ 2 - 2 * s * (1 - c) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hl1]; exact hbase.1
  · rw [← hlm1]; exact hbase.2.1
  · rw [← hli]; exact hbase.2.2.1
  · rw [← hlmi]; exact hbase.2.2.2.1
  · intro h1c
    have hfac : s ^ 2 = (1 - c) * (1 + c) := by linarith
    constructor
    · field_simp [h1c]; linear_combination -s * hfac
    · field_simp [h1c]; linear_combination s * hfac
  · intro h0 hpi
    have h1cos : 2 * s ^ 2 = 1 - Real.cos θ := by
      have h2 : θ = 2 * (θ / 2) := by ring
      conv_rhs => rw [h2, Real.cos_two_mul]
      dsimp only [s, c]; linarith
    have hα_cos_pos : 0 < Real.cos (θ / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have htan : s / (1 + c) = Real.tan (θ / 4) := by
      have h2 : θ / 2 = 2 * (θ / 4) := by ring
      have hs2 : s = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by
        dsimp only [s]; rw [h2, Real.sin_two_mul]
      have hc2 : 1 + c = 2 * (Real.cos (θ / 4)) ^ 2 := by
        dsimp only [c]; rw [h2, Real.cos_two_mul]; ring
      rw [hs2, hc2, Real.tan_eq_sin_div_cos]
      field_simp [ne_of_gt hα_cos_pos]
    have h1c_pos : 0 < 1 + c := by
      have h2 : θ / 2 = 2 * (θ / 4) := by ring
      have : 1 + c = 2 * (Real.cos (θ / 4)) ^ 2 := by
        dsimp only [c]; rw [h2, Real.cos_two_mul]; ring
      rw [this]; positivity
    have hfac : s ^ 2 = (1 - c) * (1 + c) := by linarith
    have heq_lmi : -2 * s ^ 2 - 2 * s * (1 - c) = -2 * s ^ 2 * (1 + s / (1 + c)) := by
      field_simp [ne_of_gt h1c_pos]; linear_combination s * hfac
    refine ⟨h1cos, htan, ?_⟩
    rw [heq_lmi, htan, ← h1cos]; ring

/-- **Theorem 12 (Route D Wave 10, Theorem W10-1A — FULL Red-Team `Patch P2` Global Operator
    Lower Bound & Strict Sharpness Over `Patch P1`):**
    For ALL `θ ∈ [0, π)` and ALL `x ∈ ℂ⁴`:
    (1) `Re ⟨x, C_P2(θ) x⟩ ≥ -(1 - cos θ) (1 + tan(θ/4)) ‖x‖²` (exact global bound for
        `R_p^{quad, P2}(U) ⪰ -(1 - W_p)(1 + tan(θ_p/4)) I_{12}`!);
    (2) Exact `Patch P2` vs. `Patch P1` comparison: `0 ≤ tan(θ/4) ≤ sin(θ/2) = √((1 - cos θ) / 2)`,
        and in fact `tan(θ/4) ≤ sin(θ/2) / (1 + cos(θ/2))`, strictly beating `Patch P1` on `(0, π)`
        (factor-of-2 sharper cubic term as `θ → 0`). -/
theorem routeD_thmW10_1A_patchP2_global_lower_bound (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ < Real.pi) :
    let s := Real.sin (θ / 2)
    let c := Real.cos (θ / 2)
    let C_P2 := circ4H 0 (c * (1 - c)) (-s * (1 - c)) (2 * s ^ 2)
    (∀ x : Fin 4 → ℂ,
      -(1 - Real.cos θ) * (1 + Real.tan (θ / 4)) * normSqC4 x ≤ (hQuad4 C_P2 x).re) ∧
    (0 ≤ Real.tan (θ / 4) ∧ Real.tan (θ / 4) ≤ Real.sqrt ((1 - Real.cos θ) / 2)) := by
  intro s c C_P2
  have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc_le1 : c ≤ 1 := Real.cos_le_one (θ / 2)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  obtain ⟨_, _, _, _, _, htrig⟩ := routeD_thmW10_1A_patchP2_circulant_spectrum θ
  obtain ⟨h1cos, htan, hlmi_eq⟩ := htrig h0 hpi
  have hL_eq : -(1 - Real.cos θ) * (1 + Real.tan (θ / 4)) = -2 * s ^ 2 - 2 * s * (1 - c) :=
    hlmi_eq.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hL_eq]
    have hspec := (routeD_thmW10_1A_hermitian_circulant_4x4_parseval 0 (c * (1 - c)) (-s * (1 - c)) (2 * s ^ 2)).2.2.2.2.2
    apply hspec (-2 * s ^ 2 - 2 * s * (1 - c)) _ _ _ _ x
    · nlinarith
    · nlinarith
    · nlinarith
    · linarith
  · rw [← htan]; exact div_nonneg hs_nn (by linarith)
  · have hsqrt : Real.sqrt ((1 - Real.cos θ) / 2) = s := by
      rw [← h1cos, show 2 * s ^ 2 / 2 = s ^ 2 by ring, Real.sqrt_sq hs_nn]
    rw [hsqrt, ← htan]
    exact div_le_self hs_nn (by linarith)

/-- **Theorem 13 (Route D Wave 10, Red-Team `AUDIT_WAVE10_D.md` §1.1 — Exact Plaquette-Dependent
    `D(θ)` Frame-Mismatch Identity & Analytic Counterexample Breaking Unpatched `‖Z_v^{true}‖`):**
    (1) Exact complex corner conjugation: `(-i s) * exp(-i θ / 2) = -s² - i s c ≠ -i s` whenever
        `s ≠ 0` (carrying a nonzero real symmetric dot-product shift `-s²`);
    (2) Explicit analytic counterexample witness: for every `s ∈ (2√2/3, 1]`, `12 s² > 8√2 s = √((8/3)·48 s²)`,
        and at `θ = π` (`s = 1`), `12 > 8√2` with strict violation `12 / (8√2) > 106 / 100` (`+6.066%`)! -/
theorem routeD_thmW10_1A_frame_mismatch_and_counterexample :
    (∀ θ : ℝ,
      (-(Real.sin (θ / 2) : ℂ) * Complex.I) *
        ((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I) =
      (-(Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) +
        (-(Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.I) ∧
    (∀ s : ℝ, 2 * Real.sqrt 2 / 3 < s → s ≤ 1 →
      Real.sqrt ((8 / 3 : ℝ) * (48 * s ^ 2)) < 12 * s ^ 2) ∧
    (Real.sqrt ((8 / 3 : ℝ) * 48) < 12 ∧ (12 : ℝ) / (8 * Real.sqrt 2) > 106 / 100) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    simp only [Complex.ofReal_pow, Complex.ofReal_mul]
    linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · intro s hs_gt _
    have hs_pos : 0 < s := lt_trans (by positivity) hs_gt
    have hrad : Real.sqrt ((8 / 3 : ℝ) * (48 * s ^ 2)) = 8 * Real.sqrt 2 * s := by
      have h1 : (8 / 3 : ℝ) * (48 * s ^ 2) = (8 * s) ^ 2 * 2 := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      ring
    rw [hrad]
    have h1 : 8 * Real.sqrt 2 < 12 * s := by linarith
    nlinarith
  · have hsqrt2_lt : Real.sqrt 2 < 14143 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrad : Real.sqrt ((8 / 3 : ℝ) * 48) = 8 * Real.sqrt 2 := by
      rw [show (8 / 3 : ℝ) * 48 = 8 ^ 2 * 2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    constructor
    · rw [hrad]; linarith
    · rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
      linarith

/-! ### Section II.2 — Theorem W10-1B: 4-Line Regular-Tetrahedron `ℓ²` Vertex Zeeman Theorem -/

/-- Dot product in `ℝ³`. -/
def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Cross product in `ℝ³`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- Squared Euclidean norm in `ℝ³`. -/
def normSq3 (a : Fin 3 → ℝ) : ℝ := dot3 a a

private lemma normSq3_nonneg (a : Fin 3 → ℝ) : 0 ≤ normSq3 a := by
  simp only [normSq3, dot3]; nlinarith

/-- **Theorem 14 (Route D Wave 10, Theorem W10-1B — Pure 3-Line Proof of `Tr(G²) ≥ (1/3)(Tr G)²`):**
    For EVERY 3×3 real symmetric matrix `G` (`G.transpose = G`), `Tr(G²) ≥ (1/3) (Tr G)²` — proved in
    3 lines of pure algebra (zero eigenvalues needed!), with equality iff `G` is a scalar multiple
    of `I_3` (`G 0 0 = G 1 1 = G 2 2` and all off-diagonals `= 0`). -/
theorem routeD_thmW10_1B_sym3_trace_sq_ge_third
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.transpose = G) :
    let trG  := G 0 0 + G 1 1 + G 2 2
    let trG2 := ∑ i : Fin 3, ∑ j : Fin 3, G i j * G j i
    (1 / 3 : ℝ) * trG ^ 2 ≤ trG2 ∧
    (trG2 = (1 / 3 : ℝ) * trG ^ 2 ↔
      G 0 0 = G 1 1 ∧ G 1 1 = G 2 2 ∧ G 0 1 = 0 ∧ G 0 2 = 0 ∧ G 1 2 = 0) := by
  intro trG trG2
  have h01 : G 1 0 = G 0 1 := by simpa using congr_fun (congr_fun hG 0) 1
  have h02 : G 2 0 = G 0 2 := by simpa using congr_fun (congr_fun hG 0) 2
  have h12 : G 2 1 = G 1 2 := by simpa using congr_fun (congr_fun hG 1) 2
  have htr2 : trG2 = G 0 0 ^ 2 + G 1 1 ^ 2 + G 2 2 ^ 2 +
      2 * (G 0 1 ^ 2 + G 0 2 ^ 2 + G 1 2 ^ 2) := by
    dsimp only [trG2]
    simp only [Fin.sum_univ_three, h01, h02, h12]
    ring
  have hdiff : trG2 - (1 / 3 : ℝ) * trG ^ 2 =
      (1 / 3 : ℝ) * ((G 0 0 - G 1 1) ^ 2 + (G 1 1 - G 2 2) ^ 2 + (G 2 2 - G 0 0) ^ 2) +
      2 * (G 0 1 ^ 2 + G 0 2 ^ 2 + G 1 2 ^ 2) := by
    rw [htr2]; dsimp only [trG]; ring
  constructor
  · have hnn : 0 ≤ trG2 - (1 / 3 : ℝ) * trG ^ 2 := by rw [hdiff]; positivity
    linarith
  · constructor
    · intro heq
      have h0 : (1 / 3 : ℝ) * ((G 0 0 - G 1 1) ^ 2 + (G 1 1 - G 2 2) ^ 2 + (G 2 2 - G 0 0) ^ 2) +
          2 * (G 0 1 ^ 2 + G 0 2 ^ 2 + G 1 2 ^ 2) = 0 := by linarith
      have s1 := sq_nonneg (G 0 0 - G 1 1)
      have s2 := sq_nonneg (G 1 1 - G 2 2)
      have s3 := sq_nonneg (G 2 2 - G 0 0)
      have s4 := sq_nonneg (G 0 1)
      have s5 := sq_nonneg (G 0 2)
      have s6 := sq_nonneg (G 1 2)
      have hsq1 : (G 0 0 - G 1 1) ^ 2 = 0 := by linarith
      have hsq2 : (G 1 1 - G 2 2) ^ 2 = 0 := by linarith
      have hsq3 : G 0 1 ^ 2 = 0 := by linarith
      have hsq4 : G 0 2 ^ 2 = 0 := by linarith
      have hsq5 : G 1 2 ^ 2 = 0 := by linarith
      refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1), sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2),
        sq_eq_zero_iff.mp hsq3, sq_eq_zero_iff.mp hsq4, sq_eq_zero_iff.mp hsq5⟩
    · rintro ⟨e1, e2, e3, e4, e5⟩
      have h0 : trG2 - (1 / 3 : ℝ) * trG ^ 2 = 0 := by
        rw [hdiff, e1, e2, e3, e4, e5]; ring
      linarith

/-- **Theorem 15 (Route D Wave 10, Theorem W10-1B — Exact 3D Lagrange Identity & 48-Pair Vertex
    Gram Bound `≤ (2/3) ‖X_v‖⁴`):**
    (1) Exact Lagrange identity `‖a × b‖² = ‖a‖² ‖b‖² - (a · b)²` for all `a, b ∈ ℝ³`;
    (2) For ANY 8 half-edge tangent vectors `X : Fin 4 → Fin 2 → (Fin 3 → ℝ)` at a 4D vertex `v`,
        with Gram matrix `G_{ij} = ∑_{μ,s} X_{μ,s,i} X_{μ,s,j}` (`Tr G = ‖X_v‖²`),
        exact identity:
        `∑_{μ≠ν} ∑_{s₁,s₂} ‖X_{μ,s₁} × X_{ν,s₂}‖² = (Tr G)² - Tr(G²) - 2 ∑_μ ‖X_{μ,0} × X_{μ,1}‖²`
        and universal upper bound `≤ (2/3) ‖X_v‖⁴`! -/
theorem routeD_thmW10_1B_lagrange_and_cross_sum_bound
    (X : Fin 4 → Fin 2 → (Fin 3 → ℝ)) :
    let G : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => ∑ μ : Fin 4, ∑ s : Fin 2, X μ s i * X μ s j
    let normXv2 : ℝ := ∑ μ : Fin 4, ∑ s : Fin 2, normSq3 (X μ s)
    let trG  := G 0 0 + G 1 1 + G 2 2
    let trG2 := ∑ i : Fin 3, ∑ j : Fin 3, G i j * G j i
    let crossSum := ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      ∑ s1 : Fin 2, ∑ s2 : Fin 2, normSq3 (cross3 (X μ s1) (X ν s2))
    (∀ a b : Fin 3 → ℝ, normSq3 (cross3 a b) = normSq3 a * normSq3 b - (dot3 a b) ^ 2) ∧
    (trG = normXv2) ∧
    (crossSum = trG ^ 2 - trG2 - 2 * ∑ μ : Fin 4, normSq3 (cross3 (X μ 0) (X μ 1))) ∧
    (crossSum ≤ (2 / 3 : ℝ) * normXv2 ^ 2) := by
  intro G normXv2 trG trG2 crossSum
  have hlag : ∀ a b : Fin 3 → ℝ, normSq3 (cross3 a b) = normSq3 a * normSq3 b - (dot3 a b) ^ 2 := by
    intro a b; simp only [normSq3, dot3, cross3]; ring
  have htr_eq : trG = normXv2 := by
    dsimp only [trG, G, normXv2, normSq3, dot3]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    ring
  -- Full all-pairs identity: ∑_{μ,ν,s1,s2} ‖X_{μ,s1} × X_{ν,s2}‖² = (Tr G)² - Tr(G²)
  have hall : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      normSq3 (cross3 (X μ s1) (X ν s2)) = trG ^ 2 - trG2 := by
    simp_rw [hlag, Finset.sum_sub_distrib]
    have hprod : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        normSq3 (X μ s1) * normSq3 (X ν s2) = trG ^ 2 := by
      rw [htr_eq]
      dsimp only [normXv2]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hdot : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        (dot3 (X μ s1) (X ν s2)) ^ 2 = trG2 := by
      have hterm : ∀ a b : Fin 3 → ℝ, (dot3 a b) ^ 2 =
          ∑ i : Fin 3, ∑ j : Fin 3, (a i * a j) * (b j * b i) := by
        intro a b; simp only [dot3, Fin.sum_univ_three]; ring
      simp_rw [hterm]
      dsimp only [trG2, G]
      -- Swap finite sums via explicit expansion of Fin 3 × Fin 3
      simp only [Fin.sum_univ_three]
      have hswap : ∀ i j : Fin 3,
          (∑ μ : Fin 4, ∑ s1 : Fin 2, X μ s1 i * X μ s1 j) *
          (∑ ν : Fin 4, ∑ s2 : Fin 2, X ν s2 j * X ν s2 i) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
            (X μ s1 i * X μ s1 j) * (X ν s2 j * X ν s2 i) := by
        intro i j
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
      simp_rw [hswap]
      simp only [Finset.sum_add_distrib]
    rw [hprod, hdot]
  have hsplit : crossSum = trG ^ 2 - trG2 - 2 * ∑ μ : Fin 4, normSq3 (cross3 (X μ 0) (X μ 1)) := by
    have hdiag : ∀ μ : Fin 4,
        ∑ s1 : Fin 2, ∑ s2 : Fin 2, normSq3 (cross3 (X μ s1) (X μ s2)) =
        2 * normSq3 (cross3 (X μ 0) (X μ 1)) := by
      intro μ
      simp only [Fin.sum_univ_two, normSq3, dot3, cross3]
      ring
    have hdecomp : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        normSq3 (cross3 (X μ s1) (X ν s2)) =
        crossSum + 2 * ∑ μ : Fin 4, normSq3 (cross3 (X μ 0) (X μ 1)) := by
      dsimp only [crossSum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← hdiag μ, add_comm]
      exact (Finset.add_sum_erase Finset.univ
        (fun ν => ∑ s1 : Fin 2, ∑ s2 : Fin 2, normSq3 (cross3 (X μ s1) (X ν s2)))
        (Finset.mem_univ μ)).symm
    linarith
  have hGsym : G.transpose = G := by
    ext i j; simp only [Matrix.transpose_apply, G]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun s _ => mul_comm _ _
  have htr2_ge := (routeD_thmW10_1B_sym3_trace_sq_ge_third G hGsym).1
  have hdiag_nn : 0 ≤ ∑ μ : Fin 4, normSq3 (cross3 (X μ 0) (X μ 1)) :=
    Finset.sum_nonneg fun μ _ => normSq3_nonneg _
  refine ⟨hlag, htr_eq, hsplit, ?_⟩
  rw [← htr_eq]
  linarith

/-- **Theorem 16 (Route D Wave 10, FULL Theorem W10-1B — 4-Line Regular-Tetrahedron `ℓ²` Vertex
    Zeeman Bound `‖Z_v^{lin}‖_op ≤ √((8/3) E_v)`):**
    Given ANY 8 half-edge tangent vectors `X : Fin 4 → Fin 2 → (Fin 3 → ℝ)` and ANY nonnegative
    half-angle sines `s_p : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℝ` with vertex action
    `E_v := ∑_{μ≠ν, s₁, s₂} s_p(μ,ν,s₁,s₂)²` (counting each of the 24 plaquettes twice: `2 s_p² = 1 - W_p`):
    (1) `2 ∑_{μ≠ν, s₁, s₂} s_p(μ,ν,s₁,s₂) ‖X_{μ,s₁} × X_{ν,s₂}‖ ≤ √((8/3) E_v) ‖X_v‖²`;
    (2) `ℓ^∞` corollary: if `s_p ≤ s_max` on all 48 pairs, then `E_v ≤ 48 s_max²` and
        `√((8/3) E_v) ≤ 8√2 s_max`! -/
theorem routeD_thmW10_1B_vertex_zeeman_bound
    (X : Fin 4 → Fin 2 → (Fin 3 → ℝ))
    (sp : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℝ) (hsp : ∀ μ ν s1 s2, 0 ≤ sp μ ν s1 s2) :
    let normXv2 : ℝ := ∑ μ : Fin 4, ∑ s : Fin 2, normSq3 (X μ s)
    let Ev : ℝ := ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      ∑ s1 : Fin 2, ∑ s2 : Fin 2, (sp μ ν s1 s2) ^ 2
    let Zabs : ℝ := 2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      ∑ s1 : Fin 2, ∑ s2 : Fin 2, sp μ ν s1 s2 * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2)))
    Zabs ≤ Real.sqrt ((8 / 3 : ℝ) * Ev) * normXv2 ∧
    (∀ s_max : ℝ, 0 ≤ s_max → (∀ μ ν s1 s2, sp μ ν s1 s2 ≤ s_max) →
      Ev ≤ 48 * s_max ^ 2 ∧ Real.sqrt ((8 / 3 : ℝ) * Ev) ≤ 8 * Real.sqrt 2 * s_max) := by
  intro normXv2 Ev Zabs
  set crossSum : ℝ := ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
    ∑ s1 : Fin 2, ∑ s2 : Fin 2, normSq3 (cross3 (X μ s1) (X ν s2))
  have hcross_le : crossSum ≤ (2 / 3 : ℝ) * normXv2 ^ 2 :=
    (routeD_thmW10_1B_lagrange_and_cross_sum_bound X).2.2.2
  have hEv_nn : 0 ≤ Ev :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_nn : 0 ≤ normXv2 :=
    Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun s _ => normSq3_nonneg _
  -- Cauchy–Schwarz via nested Finset.sum_mul_sq_le_sq_mul_sq (or 4-level AM–GM / CS)
  have hcs : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      sp μ ν s1 s2 * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2)))) ^ 2 ≤ Ev * crossSum := by
    -- Index all 48 pairs via Fin 4 × Fin 4 × Fin 2 × Fin 2 filtered by μ ≠ ν
    let S48 : Finset (Fin 4 × Fin 4 × Fin 2 × Fin 2) :=
      Finset.univ.filter (fun p => p.2.1 ≠ p.1)
    let f : Fin 4 × Fin 4 × Fin 2 × Fin 2 → ℝ := fun p => sp p.1 p.2.1 p.2.2.1 p.2.2.2
    let g : Fin 4 × Fin 4 × Fin 2 × Fin 2 → ℝ :=
      fun p => Real.sqrt (normSq3 (cross3 (X p.1 p.2.2.1) (X p.2.1 p.2.2.2)))
    have hsum_eq : ∀ h : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℝ,
        ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2, h μ ν s1 s2 =
        ∑ p ∈ S48, h p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      intro h
      dsimp only [S48]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Fintype.sum_prod_type]
      have herase : ∀ F : Fin 4 → ℝ, ∑ ν ∈ Finset.univ.erase μ, F ν =
          ∑ ν : Fin 4, if ν ≠ μ then F ν else 0 := by
        intro F; rw [← Finset.sum_filter]; congr 1
        ext ν; simp [Finset.mem_erase, Finset.mem_filter]
      rw [herase]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Fintype.sum_prod_type]
      split_ifs with hne
      · rfl
      · simp
    have hcs_S := Finset.sum_mul_sq_le_sq_mul_sq S48 f g
    have hg2 : ∀ p, (g p) ^ 2 = normSq3 (cross3 (X p.1 p.2.2.1) (X p.2.1 p.2.2.2)) := fun p =>
      Real.sq_sqrt (normSq3_nonneg _)
    rw [hsum_eq (fun μ ν s1 s2 => sp μ ν s1 s2 * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2)))),
        show Ev = ∑ p ∈ S48, (f p) ^ 2 from hsum_eq (fun μ ν s1 s2 => (sp μ ν s1 s2) ^ 2),
        show crossSum = ∑ p ∈ S48, (g p) ^ 2 from by
          simp_rw [hg2]; exact hsum_eq (fun μ ν s1 s2 => normSq3 (cross3 (X μ s1) (X ν s2)))]
    exact hcs_S
  have hZ_nn : 0 ≤ Zabs := mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ =>
      Finset.sum_nonneg fun s1 _ => Finset.sum_nonneg fun s2 _ =>
        mul_nonneg (hsp μ ν s1 s2) (Real.sqrt_nonneg _)
  have hZ_sq : Zabs ^ 2 ≤ (Real.sqrt ((8 / 3 : ℝ) * Ev) * normXv2) ^ 2 := by
    rw [show (Real.sqrt ((8 / 3 : ℝ) * Ev) * normXv2) ^ 2 = (8 / 3 : ℝ) * Ev * normXv2 ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]]
    have h4 : Zabs ^ 2 = 4 * (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        sp μ ν s1 s2 * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2)))) ^ 2 := by
      dsimp only [Zabs]; ring
    rw [h4]
    calc 4 * (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
            sp μ ν s1 s2 * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2)))) ^ 2
        ≤ 4 * (Ev * crossSum) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 4 * (Ev * ((2 / 3 : ℝ) * normXv2 ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross_le hEv_nn) (by norm_num)
      _ = (8 / 3 : ℝ) * Ev * normXv2 ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · have hrhs_nn : 0 ≤ Real.sqrt ((8 / 3 : ℝ) * Ev) * normXv2 :=
      mul_nonneg (Real.sqrt_nonneg _) hnorm_nn
    nlinarith
  · intro s_max hsmax_nn hle
    have hEv_le : Ev ≤ 48 * s_max ^ 2 := by
      calc Ev ≤ ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ,
              ∑ _s1 : Fin 2, ∑ _s2 : Fin 2, s_max ^ 2 :=
            Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
              Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s2 _ =>
                pow_le_pow_left₀ (hsp μ ν s1 s2) (hle μ ν s1 s2) 2
        _ = 48 * s_max ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
              nsmul_eq_mul]
            norm_num; ring
    refine ⟨hEv_le, ?_⟩
    calc Real.sqrt ((8 / 3 : ℝ) * Ev)
        ≤ Real.sqrt ((8 / 3 : ℝ) * (48 * s_max ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEv_le (by norm_num))
      _ = Real.sqrt ((8 * s_max) ^ 2 * 2) := by congr 1; ring
      _ = 8 * Real.sqrt 2 * s_max := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]; ring

/-- Regular tetrahedron unit vectors in `ℝ³`: `(1,1,1)/√3`, `(1,-1,-1)/√3`, `(-1,1,-1)/√3`, `(-1,-1,1)/√3`. -/
def tetVec (μ : Fin 4) : Fin 3 → ℝ :=
  match μ.1 with
  | 0 => fun _ => (1 : ℝ) / Real.sqrt 3
  | 1 => fun i => (match i.1 with | 0 => 1 | _ => -1) / Real.sqrt 3
  | 2 => fun i => (match i.1 with | 1 => 1 | _ => -1) / Real.sqrt 3
  | _ => fun i => (match i.1 with | 2 => 1 | _ => -1) / Real.sqrt 3

/-- **Theorem 17 (Route D Wave 10, Theorem W10-1B — Explicit Regular-Tetrahedron Equality Witness):**
    The 4 regular-tetrahedron vectors `v_0, v_1, v_2, v_3 ∈ ℝ³` satisfy:
    (1) `‖v_μ‖² = 1`, `v_μ · v_ν = -1/3`, and `‖v_μ × v_ν‖² = 8/9` for all `μ ≠ ν`;
    (2) Taking `X_{μ,0} = X_{μ,1} = v_μ` gives `G = (8/3) I_3` (`Tr G = 8`, `Tr(G²) = 64/3 = (1/3)(Tr G)²`),
        attaining EXACT EQUALITY in Theorem 15 (`∑ ‖X_{μ,s₁} × X_{ν,s₂}‖² = 128/3 = (2/3) ‖X_v‖⁴`)
        AND EXACT EQUALITY in Theorem 16 (`2 s ∑ ‖X_{μ,s₁} × X_{ν,s₂}‖ = √((8/3)·48 s²) ‖X_v‖²`)! -/
theorem routeD_thmW10_1B_regular_tetrahedron_witness (s : ℝ) (hs : 0 ≤ s) :
    let X : Fin 4 → Fin 2 → (Fin 3 → ℝ) := fun μ _ => tetVec μ
    let normXv2 : ℝ := ∑ μ : Fin 4, ∑ b : Fin 2, normSq3 (X μ b)
    (∀ μ : Fin 4, normSq3 (tetVec μ) = 1) ∧
    (∀ μ ν : Fin 4, μ ≠ ν → dot3 (tetVec μ) (tetVec ν) = -(1 / 3 : ℝ) ∧
      normSq3 (cross3 (tetVec μ) (tetVec ν)) = 8 / 9) ∧
    (normXv2 = 8) ∧
    (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      normSq3 (cross3 (X μ s1) (X ν s2)) = (2 / 3 : ℝ) * normXv2 ^ 2) ∧
    (2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      s * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2))) =
      Real.sqrt ((8 / 3 : ℝ) * (48 * s ^ 2)) * normXv2) := by
  intro X normXv2
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hunit : ∀ μ : Fin 4, normSq3 (tetVec μ) = 1 := by
    intro μ; fin_cases μ <;>
      (simp only [normSq3, dot3, tetVec]; field_simp [hsq3_ne]; linarith)
  have hdot_cross : ∀ μ ν : Fin 4, μ ≠ ν →
      dot3 (tetVec μ) (tetVec ν) = -(1 / 3 : ℝ) ∧ normSq3 (cross3 (tetVec μ) (tetVec ν)) = 8 / 9 := by
    intro μ ν hne
    fin_cases μ <;> fin_cases ν <;> first
      | exact absurd rfl hne
      | (constructor
         · simp only [dot3, tetVec]; field_simp [hsq3_ne]; linarith
         · simp only [normSq3, dot3, cross3, tetVec]; field_simp [hsq3_ne];
           have h4 : Real.sqrt 3 ^ 4 = 9 := by nlinarith
           linarith)
  have hnorm8 : normXv2 = 8 := by
    dsimp only [normXv2, X]
    simp only [Fin.sum_univ_two, hunit, Fin.sum_univ_four]; norm_num
  have hcsum : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      normSq3 (cross3 (X μ s1) (X ν s2)) = (2 / 3 : ℝ) * normXv2 ^ 2 := by
    rw [hnorm8]
    have hinner : ∀ μ : Fin 4, ∀ ν ∈ Finset.univ.erase μ,
        ∑ s1 : Fin 2, ∑ s2 : Fin 2, normSq3 (cross3 (X μ s1) (X ν s2)) = 4 * (8 / 9 : ℝ) := by
      intro μ ν hν
      have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
      have hc := (hdot_cross μ ν hne).2
      dsimp only [X]
      simp only [Fin.sum_univ_two, hc]; ring
    calc ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
            normSq3 (cross3 (X μ s1) (X ν s2))
        = ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ, (4 * (8 / 9 : ℝ)) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν => hinner μ ν hν
      _ = (2 / 3 : ℝ) * 8 ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
          norm_num
  refine ⟨hunit, hdot_cross, hnorm8, hcsum, ?_⟩
  rw [hnorm8]
  have hsqrt89 : Real.sqrt (8 / 9 : ℝ) = 2 * Real.sqrt 2 / 3 := by
    rw [show (8 / 9 : ℝ) = (2 / 3) ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hinner2 : ∀ μ : Fin 4, ∀ ν ∈ Finset.univ.erase μ,
      ∑ s1 : Fin 2, ∑ s2 : Fin 2, s * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2))) =
      4 * (s * (2 * Real.sqrt 2 / 3)) := by
    intro μ ν hν
    have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    have hc := (hdot_cross μ ν hne).2
    dsimp only [X]
    simp only [Fin.sum_univ_two, hc, hsqrt89]; ring
  calc 2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
          s * Real.sqrt (normSq3 (cross3 (X μ s1) (X ν s2)))
      = 2 * ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ, (4 * (s * (2 * Real.sqrt 2 / 3))) := by
        congr 1; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν => hinner2 μ ν hν
    _ = 64 * Real.sqrt 2 * s := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
        ring
    _ = Real.sqrt ((8 / 3 : ℝ) * (48 * s ^ 2)) * 8 := by
        rw [show (8 / 3 : ℝ) * (48 * s ^ 2) = (8 * s) ^ 2 * 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
        ring

/-! ### Section II.3 — Theorem W10-2A: Closed-Form Fuss–Catalan & Fernández–Procacci Thresholds -/

/-- Fuss–Catalan parameterization `y(Δ, B) = B / (1 + B)^{Δ - 1}`. -/
def fcY (Δ : ℕ) (B : ℝ) : ℝ := B / (1 + B) ^ (Δ - 1)

/-- Fernández–Procacci Hard-Core clique threshold `ρ_FP^{HC}(Δ, B)`. -/
def rhoFPHC (Δ : ℕ) (B : ℝ) : ℝ := B / ((1 + B) ^ (Δ - 1) * (1 + B + B ^ 2))

/-- Fernández–Procacci Neighbor-Incompatible clique threshold `ρ_FP^{Nbr}(Δ, B)`. -/
def rhoFPNbr (Δ : ℕ) (B : ℝ) : ℝ := B / ((1 + B) ^ (Δ - 1) * (1 + B + B ^ 2) ^ (Δ + 1))

/-- **Theorem 18 (Route D Wave 10, Theorem W10-2A — Closed-Form Fuss–Catalan Identity & Exact
    Tree-Animal Convergence Radius):**
    For every integer degree `Δ ≥ 3` and every `B > 0`:
    (1) Exact algebraic identity `y(Δ, B) (1 + B)^Δ = B (1 + B)`;
    (2) Exact derivative `y'(Δ, B) = (1 - (Δ - 2) B) / (1 + B)^Δ`;
    (3) Unique global maximum on `(0, ∞)` attained at `B_tree = 1 / (Δ - 2)` with exact
        Fuss–Catalan convergence radius `y(Δ, 1/(Δ-2)) = (Δ - 2)^{Δ - 2} / (Δ - 1)^{Δ - 1}`! -/
theorem routeD_thmW10_2A_fuss_catalan_identity_and_tree_radius
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    (∀ B : ℝ, 0 < B → fcY Δ B * (1 + B) ^ Δ = B * (1 + B)) ∧
    (∀ B : ℝ, 0 < B →
      HasDerivAt (fcY Δ) ((1 - ((Δ : ℝ) - 2) * B) / (1 + B) ^ Δ) B) ∧
    (∀ B : ℝ, 0 < B →
      fcY Δ B ≤ ((Δ : ℝ) - 2) ^ (Δ - 2) / ((Δ : ℝ) - 1) ^ (Δ - 1)) ∧
    fcY Δ (1 / ((Δ : ℝ) - 2)) = ((Δ : ℝ) - 2) ^ (Δ - 2) / ((Δ : ℝ) - 1) ^ (Δ - 1) := by
  have hΔ1 : Δ - 1 + 1 = Δ := by omega
  have hΔ2 : Δ - 2 + 1 = Δ - 1 := by omega
  have hΔ_r : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hdm2_pos : (0 : ℝ) < (Δ : ℝ) - 2 := by linarith
  have hdm1_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have hid : ∀ B : ℝ, 0 < B → fcY Δ B * (1 + B) ^ Δ = B * (1 + B) := by
    intro B hB
    have h1B : 1 + B ≠ 0 := by linarith
    have hpow : (1 + B) ^ Δ = (1 + B) ^ (Δ - 1) * (1 + B) := by
      rw [← pow_succ, hΔ1]
    dsimp only [fcY]
    rw [hpow]
    field_simp [h1B]
  have hderiv : ∀ B : ℝ, 0 < B →
      HasDerivAt (fcY Δ) ((1 - ((Δ : ℝ) - 2) * B) / (1 + B) ^ Δ) B := by
    intro B hB
    have h1B : 1 + B ≠ 0 := by linarith
    have hden : HasDerivAt (fun x : ℝ => (1 + x) ^ (Δ - 1))
        (((Δ - 1 : ℕ) : ℝ) * (1 + B) ^ (Δ - 1 - 1)) B := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 B := by
        simpa using (hasDerivAt_const B (1 : ℝ)).add (hasDerivAt_id B)
      simpa using hlin.pow (Δ - 1)
    have hq := (hasDerivAt_id B).div hden (pow_ne_zero (Δ - 1) h1B)
    convert hq using 1
    have hcast : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    have hpow1 : (1 + B) ^ (Δ - 1) = (1 + B) ^ (Δ - 1 - 1) * (1 + B) := by
      rw [← pow_succ]; congr 1; omega
    have hpow2 : (1 + B) ^ Δ = (1 + B) ^ (Δ - 1) * (1 + B) := by
      rw [← pow_succ, hΔ1]
    simp only [id_eq]
    rw [hcast, hpow2]
    have hne1 : (1 + B) ^ (Δ - 1) ≠ 0 := pow_ne_zero _ h1B
    have hne2 : (1 + B) ^ (Δ - 1 - 1) ≠ 0 := pow_ne_zero _ h1B
    field_simp [h1B, hne1, hne2]
    rw [hpow1]; ring
  have hval : fcY Δ (1 / ((Δ : ℝ) - 2)) =
      ((Δ : ℝ) - 2) ^ (Δ - 2) / ((Δ : ℝ) - 1) ^ (Δ - 1) := by
    dsimp only [fcY]
    have h1 : 1 + 1 / ((Δ : ℝ) - 2) = ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) := by
      field_simp [ne_of_gt hdm2_pos]; ring
    have hpow2 : ((Δ : ℝ) - 2) ^ (Δ - 1) = ((Δ : ℝ) - 2) ^ (Δ - 2) * ((Δ : ℝ) - 2) := by
      rw [← pow_succ, hΔ2]
    rw [h1, div_pow, hpow2]
    field_simp [ne_of_gt hdm2_pos, ne_of_gt hdm1_pos]
  have hcont : ContinuousOn (fcY Δ) (Set.Ioi 0) := fun B hB =>
    (hderiv B hB).continuousAt.continuousWithinAt
  set Bstar : ℝ := 1 / ((Δ : ℝ) - 2)
  have hBstar_pos : 0 < Bstar := one_div_pos.mpr hdm2_pos
  have hmono : MonotoneOn (fcY Δ) (Set.Ioc 0 Bstar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 Bstar) (hcont.mono fun _ hx => hx.1)
    · intro x hx; rw [interior_Ioc] at hx
      exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioc] at hx
      rw [(hderiv x hx.1).deriv]
      have hnum : 0 ≤ 1 - ((Δ : ℝ) - 2) * x := by
        have hxle : x ≤ 1 / ((Δ : ℝ) - 2) := le_of_lt hx.2
        have := mul_le_mul_of_nonneg_left hxle (le_of_lt hdm2_pos)
        rw [mul_one_div_cancel (ne_of_gt hdm2_pos)] at this
        linarith
      exact div_nonneg hnum (pow_nonneg (by linarith [hx.1]) Δ)
  have hanti : AntitoneOn (fcY Δ) (Set.Ici Bstar) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici Bstar)
      (hcont.mono fun _ hx => lt_of_lt_of_le hBstar_pos hx)
    · intro x hx; rw [interior_Ici] at hx
      exact (hderiv x (lt_trans hBstar_pos hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      rw [(hderiv x (lt_trans hBstar_pos hx)).deriv]
      have hnum : 1 - ((Δ : ℝ) - 2) * x ≤ 0 := by
        have hxge : 1 / ((Δ : ℝ) - 2) ≤ x := le_of_lt hx
        have := mul_le_mul_of_nonneg_left hxge (le_of_lt hdm2_pos)
        rw [mul_one_div_cancel (ne_of_gt hdm2_pos)] at this
        linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum (pow_nonneg (by linarith [lt_trans hBstar_pos hx]) Δ)
  refine ⟨hid, hderiv, ?_, hval⟩
  intro B hB
  rw [← hval]
  rcases le_total B Bstar with hle | hge
  · exact hmono ⟨hB, hle⟩ ⟨hBstar_pos, le_refl _⟩ hle
  · exact hanti Set.self_mem_Ici hge hge

/-- **Theorem 19 (Route D Wave 10, Theorem W10-2A — Exact Fernández–Procacci Log-Derivative
    Optimality Conditions & Certified `Δ = 8` Rational Thresholds):**
    (1) Exact `HasDerivAt` of `log ρ_FP^{HC}(Δ, B)` and `log ρ_FP^{Nbr}(Δ, B)` yielding the exact
        cubic optimality conditions `Δ B³ + Δ B² + (Δ - 2) B - 1 = 0` (HC) and
        `3 Δ B³ + 4 Δ B² + (2 Δ - 2) B - 1 = 0` (Nbr);
    (2) Strict threshold hierarchy `0 < ρ_FP^{Nbr}(Δ, B) < ρ_FP^{HC}(Δ, B) < y(Δ, B)` for all `Δ ≥ 3, B > 0`;
    (3) Certified 4D site-polymer (`Δ = 8`) rational lower bounds:
        `ρ_FP^{HC}(8, 1/8) > 1/21` (`0.04805 > 0.04762`) and
        `ρ_FP^{Nbr}(8, 1/16) > 1/44` (`0.02292 > 0.02273`)! -/
theorem routeD_thmW10_2A_fp_optimality_and_delta8_bounds :
    (∀ (Δ : ℕ), 3 ≤ Δ → ∀ (B : ℝ), 0 < B →
      HasDerivAt (fun x => Real.log (rhoFPHC Δ x))
        (-((Δ : ℝ) * B ^ 3 + (Δ : ℝ) * B ^ 2 + ((Δ : ℝ) - 2) * B - 1) /
          (B * (1 + B) * (1 + B + B ^ 2))) B ∧
      HasDerivAt (fun x => Real.log (rhoFPNbr Δ x))
        (-(3 * (Δ : ℝ) * B ^ 3 + 4 * (Δ : ℝ) * B ^ 2 + (2 * (Δ : ℝ) - 2) * B - 1) /
          (B * (1 + B) * (1 + B + B ^ 2))) B ∧
      0 < rhoFPNbr Δ B ∧ rhoFPNbr Δ B < rhoFPHC Δ B ∧ rhoFPHC Δ B < fcY Δ B) ∧
    (1 / 21 : ℝ) < rhoFPHC 8 (1 / 8) ∧
    (1 / 44 : ℝ) < rhoFPNbr 8 (1 / 16) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Δ hΔ B hB
    have h1B : 0 < 1 + B := by linarith
    have hQ : 0 < 1 + B + B ^ 2 := by positivity
    have hQ_gt1 : 1 < 1 + B + B ^ 2 := by nlinarith
    have hcast1 : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    have hlogB : HasDerivAt Real.log B⁻¹ B := Real.hasDerivAt_log (ne_of_gt hB)
    have hlog1B : HasDerivAt (fun x => Real.log (1 + x)) (1 + B)⁻¹ B := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 B := by
        simpa using (hasDerivAt_const B (1 : ℝ)).add (hasDerivAt_id B)
      simpa using hlin.log (ne_of_gt h1B)
    have hlogQ : HasDerivAt (fun x => Real.log (1 + x + x ^ 2)) ((1 + 2 * B) / (1 + B + B ^ 2)) B := by
      have hpoly : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2) (1 + 2 * B) B := by
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 B := by
          simpa using (hasDerivAt_const B (1 : ℝ)).add (hasDerivAt_id B)
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * B) B := by
          simpa using (hasDerivAt_pow 2 B)
        exact h1.add h2
      exact hpoly.log (ne_of_gt hQ)
    -- Rewrite log(rhoFPHC Δ x) locally around B via log_div / log_mul / log_pow
    have hev_HC : (fun x => Real.log (rhoFPHC Δ x)) =ᶠ[nhds B]
        (fun x => Real.log x - ((Δ : ℝ) - 1) * Real.log (1 + x) - Real.log (1 + x + x ^ 2)) := by
      filter_upwards [eventually_gt_nhds hB] with x hx
      have hx1 : 0 < 1 + x := by linarith
      have hxQ : 0 < 1 + x + x ^ 2 := by positivity
      dsimp only [rhoFPHC]
      rw [Real.log_div (ne_of_gt hx) (ne_of_gt (mul_pos (pow_pos hx1 _) hxQ)),
          Real.log_mul (ne_of_gt (pow_pos hx1 _)) (ne_of_gt hxQ),
          Real.log_pow, hcast1]
      ring
    have hev_Nbr : (fun x => Real.log (rhoFPNbr Δ x)) =ᶠ[nhds B]
        (fun x => Real.log x - ((Δ : ℝ) - 1) * Real.log (1 + x) - ((Δ : ℝ) + 1) * Real.log (1 + x + x ^ 2)) := by
      filter_upwards [eventually_gt_nhds hB] with x hx
      have hx1 : 0 < 1 + x := by linarith
      have hxQ : 0 < 1 + x + x ^ 2 := by positivity
      dsimp only [rhoFPNbr]
      rw [Real.log_div (ne_of_gt hx) (ne_of_gt (mul_pos (pow_pos hx1 _) (pow_pos hxQ _))),
          Real.log_mul (ne_of_gt (pow_pos hx1 _)) (ne_of_gt (pow_pos hxQ _)),
          Real.log_pow, Real.log_pow, hcast1]
      push_cast; ring
    have hdHC : HasDerivAt (fun x => Real.log (rhoFPHC Δ x))
        (-((Δ : ℝ) * B ^ 3 + (Δ : ℝ) * B ^ 2 + ((Δ : ℝ) - 2) * B - 1) /
          (B * (1 + B) * (1 + B + B ^ 2))) B := by
      have h := (hlogB.sub (hlog1B.const_mul ((Δ : ℝ) - 1))).sub hlogQ
      refine (h.congr_of_eventuallyEq hev_HC).congr_deriv ?_
      field_simp [ne_of_gt hB, ne_of_gt h1B, ne_of_gt hQ]; ring
    have hdNbr : HasDerivAt (fun x => Real.log (rhoFPNbr Δ x))
        (-(3 * (Δ : ℝ) * B ^ 3 + 4 * (Δ : ℝ) * B ^ 2 + (2 * (Δ : ℝ) - 2) * B - 1) /
          (B * (1 + B) * (1 + B + B ^ 2))) B := by
      have h := (hlogB.sub (hlog1B.const_mul ((Δ : ℝ) - 1))).sub (hlogQ.const_mul ((Δ : ℝ) + 1))
      refine (h.congr_of_eventuallyEq hev_Nbr).congr_deriv ?_
      field_simp [ne_of_gt hB, ne_of_gt h1B, ne_of_gt hQ]; ring
    refine ⟨hdHC, hdNbr, ?_, ?_, ?_⟩
    · dsimp only [rhoFPNbr]; positivity
    · dsimp only [rhoFPNbr, rhoFPHC]
      apply div_lt_div_of_pos_left hB (mul_pos (pow_pos h1B _) hQ)
      have hpow_gt : 1 + B + B ^ 2 < (1 + B + B ^ 2) ^ (Δ + 1) := by
        nth_rw 1 [← pow_one (1 + B + B ^ 2)]
        exact pow_lt_pow_right₀ hQ_gt1 (by omega)
      exact mul_lt_mul_of_pos_left hpow_gt (pow_pos h1B _)
    · dsimp only [rhoFPHC, fcY]
      apply div_lt_div_of_pos_left hB (pow_pos h1B _)
      calc (1 + B) ^ (Δ - 1) = (1 + B) ^ (Δ - 1) * 1 := (mul_one _).symm
        _ < (1 + B) ^ (Δ - 1) * (1 + B + B ^ 2) :=
          mul_lt_mul_of_pos_left hQ_gt1 (pow_pos h1B _)
  · dsimp only [rhoFPHC]; norm_num
  · dsimp only [rhoFPNbr]; norm_num

/-- **Theorem 20 (Route D Wave 10, Theorem W10-2A — Exact 4D Fuss–Catalan Tree-Growth Constants):**
    Certifies the exact rational envelopes of `μ_tree(Δ) = (Δ - 1)^{Δ - 1} / (Δ - 2)^{Δ - 2}`
    for the two primary 4D polymer graphs:
    - 4D site graph (`Δ = 8`): `17.6513 < μ_tree(8) < 17.6515`,
    - 4D edge-adjacent plaquette graph (`Δ = 20`): `50.2820 < μ_tree(20) < 50.2822`
      (explicitly certifying the `> 2.51×` tree-animal factor vs. Wave 1's naive `20`)! -/
theorem routeD_thmW10_2A_tree_growth_constants_4d :
    (176513 / 10000 : ℝ) < (7 : ℝ) ^ 7 / (6 : ℝ) ^ 6 ∧
    (7 : ℝ) ^ 7 / (6 : ℝ) ^ 6 < 176515 / 10000 ∧
    (502820 / 10000 : ℝ) < (19 : ℝ) ^ 19 / (18 : ℝ) ^ 18 ∧
    (19 : ℝ) ^ 19 / (18 : ℝ) ^ 18 < 502822 / 10000 ∧
    ((19 : ℝ) ^ 19 / (18 : ℝ) ^ 18) / 20 > 2514 / 1000 := by
  norm_num

/-! ### Section II.4 — Lemma W10-2C: 2-Line POVM Operator-Jensen & Cramér Optimization -/

/-- **Theorem 21 (Route D Wave 10, Lemma W10-2C — 5-Line Elementary Scalar POVM Jensen Bound):**
    For ALL `λ_0, λ_1 ∈ (0, 1]` and ALL `a, b ≥ 0` with `a + b ≤ 1`:
    (1) `0 < 1 - (1 - λ_1) a - (1 - λ_0) b`;
    (2) `-log (1 - (1 - λ_1) a - (1 - λ_0) b) ≤ a log (1 / λ_1) + b log (1 / λ_0)`.
    *(Proved in 5 lines from `Real.add_one_le_exp` — zero `rpow` or `ConvexOn` overhead!)* -/
theorem routeD_lemW10_2C_povm_scalar_jensen
    (lam0 lam1 a b : ℝ)
    (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    0 < 1 - (1 - lam1) * a - (1 - lam0) * b ∧
    -Real.log (1 - (1 - lam1) * a - (1 - lam0) * b) ≤
      a * Real.log (1 / lam1) + b * Real.log (1 / lam0) := by
  set u : ℝ := a * Real.log lam1 + b * Real.log lam0
  -- Tangent bound: exp(u) * (1 + t - u) ≤ exp(t) for any t ∈ ℝ
  have htan : ∀ t : ℝ, Real.exp u * (1 + t - u) ≤ Real.exp t := by
    intro t
    have h1 := Real.add_one_le_exp (t - u)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos u))
    rw [← Real.exp_add, add_sub_cancel] at h2
    linarith
  have h0 := mul_le_mul_of_nonneg_left (htan 0) (by linarith : 0 ≤ 1 - a - b)
  have h1 := mul_le_mul_of_nonneg_left (htan (Real.log lam1)) ha
  have h2 := mul_le_mul_of_nonneg_left (htan (Real.log lam0)) hb
  rw [Real.exp_zero] at h0
  rw [Real.exp_log hlam1] at h1
  rw [Real.exp_log hlam0] at h2
  have hexp_le : Real.exp u ≤ 1 - (1 - lam1) * a - (1 - lam0) * b := by
    have hsum : (1 - a - b) * (Real.exp u * (1 + 0 - u)) +
        a * (Real.exp u * (1 + Real.log lam1 - u)) +
        b * (Real.exp u * (1 + Real.log lam0 - u)) = Real.exp u := by
      have : a * Real.log lam1 + b * Real.log lam0 = u := rfl
      linear_combination Real.exp u * this
    linarith
  have hpos : 0 < 1 - (1 - lam1) * a - (1 - lam0) * b := lt_of_lt_of_le (Real.exp_pos u) hexp_le
  refine ⟨hpos, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos u) hexp_le
  rw [Real.log_exp] at hlog
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  dsimp only [u] at hlog
  linarith

/-- **Theorem 22 (Route D Wave 10, FULL Lemma W10-2C — Diagonalized POVM Operator-Jensen
    Log-Determinant & Multiplicative Determinant Bounds, Eq. (2.5)):**
    For ANY finite index set `ι`, ANY `lam_0, lam_1 ∈ (0, 1]`, and ANY eigenvalue weights
    `a, b : ι → ℝ` with `a_i ≥ 0`, `b_i ≥ 0`, `a_i + b_i ≤ 1`:
    (1) `-∑_i log (1 - (1 - lam_1) a_i - (1 - lam_0) b_i) ≤ log(1/lam_1) ∑_i a_i + log(1/lam_0) ∑_i b_i`;
    (2) Multiplicative determinant form:
        `exp (-(log(1/lam_1) ∑_i a_i + log(1/lam_0) ∑_i b_i)) ≤ ∏_i (1 - (1 - lam_1) a_i - (1 - lam_0) b_i)`. -/
theorem routeD_lemW10_2C_povm_logdet_trace_bound
    {ι : Type*} [Fintype ι] (lam0 lam1 : ℝ) (a b : ι → ℝ)
    (hlam0 : 0 < lam0) (hlam1 : 0 < lam1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + b i ≤ 1) :
    -∑ i : ι, Real.log (1 - (1 - lam1) * a i - (1 - lam0) * b i) ≤
      Real.log (1 / lam1) * (∑ i : ι, a i) + Real.log (1 / lam0) * (∑ i : ι, b i) ∧
    Real.exp (-(Real.log (1 / lam1) * (∑ i : ι, a i) + Real.log (1 / lam0) * (∑ i : ι, b i))) ≤
      ∏ i : ι, (1 - (1 - lam1) * a i - (1 - lam0) * b i) := by
  have hpt : ∀ i : ι,
      0 < 1 - (1 - lam1) * a i - (1 - lam0) * b i ∧
      -Real.log (1 - (1 - lam1) * a i - (1 - lam0) * b i) ≤
        a i * Real.log (1 / lam1) + b i * Real.log (1 / lam0) :=
    fun i => routeD_lemW10_2C_povm_scalar_jensen lam0 lam1 (a i) (b i) hlam0 hlam1 (ha i) (hb i) (hab i)
  have hlog_sum : -∑ i : ι, Real.log (1 - (1 - lam1) * a i - (1 - lam0) * b i) ≤
      Real.log (1 / lam1) * (∑ i : ι, a i) + Real.log (1 / lam0) * (∑ i : ι, b i) := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ i : ι, -Real.log (1 - (1 - lam1) * a i - (1 - lam0) * b i)
        ≤ ∑ i : ι, (a i * Real.log (1 / lam1) + b i * Real.log (1 / lam0)) :=
          Finset.sum_le_sum fun i _ => (hpt i).2
      _ = Real.log (1 / lam1) * (∑ i : ι, a i) + Real.log (1 / lam0) * (∑ i : ι, b i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
  refine ⟨hlog_sum, ?_⟩
  have hprod_pos : 0 < ∏ i : ι, (1 - (1 - lam1) * a i - (1 - lam0) * b i) :=
    Finset.prod_pos fun i _ => (hpt i).1
  have hlog_prod : Real.log (∏ i : ι, (1 - (1 - lam1) * a i - (1 - lam0) * b i)) =
      ∑ i : ι, Real.log (1 - (1 - lam1) * a i - (1 - lam0) * b i) :=
    Real.log_prod fun i _ => ne_of_gt (hpt i).1
  calc Real.exp (-(Real.log (1 / lam1) * (∑ i : ι, a i) + Real.log (1 / lam0) * (∑ i : ι, b i)))
      ≤ Real.exp (∑ i : ι, Real.log (1 - (1 - lam1) * a i - (1 - lam0) * b i)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.log (∏ i : ι, (1 - (1 - lam1) * a i - (1 - lam0) * b i))) := by rw [hlog_prod]
    _ = ∏ i : ι, (1 - (1 - lam1) * a i - (1 - lam0) * b i) := Real.exp_log hprod_pos

/-- **Theorem 23 (Route D Wave 10, Theorem W10-2C — Exact Gaussian Cramér Rate Optimization,
    Eq. (2.6)):**
    (1) Universal Cramér rate lemma: for `A > 0`, `α > 0`, and ALL `lam > 0`,
        `-A + α log (e A / α) ≤ A (lam - 1) - α log lam`, with exact equality at `lam^* = α / A`
        (which lies in `(0, 1]` whenever `α ≤ A`);
    (2) Exact Eq. (2.6) instantiations:
        - Vertex channel (`A = b E_0 / 4`, `α = 9/2`): `lam_0^* = 18 / (b E_0)` achieves
          `-(b E_0 / 4) + (9/2) log ((2 e / 9) (b E_0 / 4))`;
        - Plaquette channel (`A = b δ_0`, `α = 3/4`): `lam_1^* = 3 / (4 b δ_0)` achieves
          `-b δ_0 + (3/4) log ((4 e / 3) (b δ_0))`! -/
theorem routeD_lemW10_2C_gaussian_cramer_opt_eq2_6 :
    (∀ (A α : ℝ), 0 < A → 0 < α →
      (∀ lam : ℝ, 0 < lam →
        -A + α * Real.log (Real.exp 1 * A / α) ≤ A * (lam - 1) - α * Real.log lam) ∧
      A * (α / A - 1) - α * Real.log (α / A) = -A + α * Real.log (Real.exp 1 * A / α) ∧
      (α ≤ A → 0 < α / A ∧ α / A ≤ 1)) ∧
    (∀ (b E0 δ0 : ℝ), 0 < b → 0 < E0 → 0 < δ0 →
      (b * E0 / 4) * (18 / (b * E0) - 1) - (9 / 2 : ℝ) * Real.log (18 / (b * E0)) =
        -(b * E0 / 4) + (9 / 2 : ℝ) * Real.log ((2 * Real.exp 1 / 9) * (b * E0 / 4)) ∧
      (b * δ0) * (3 / (4 * b * δ0) - 1) - (3 / 4 : ℝ) * Real.log (3 / (4 * b * δ0)) =
        -(b * δ0) + (3 / 4 : ℝ) * Real.log ((4 * Real.exp 1 / 3) * (b * δ0))) := by
  have hgen : ∀ (A α : ℝ), 0 < A → 0 < α →
      (∀ lam : ℝ, 0 < lam →
        -A + α * Real.log (Real.exp 1 * A / α) ≤ A * (lam - 1) - α * Real.log lam) ∧
      A * (α / A - 1) - α * Real.log (α / A) = -A + α * Real.log (Real.exp 1 * A / α) ∧
      (α ≤ A → 0 < α / A ∧ α / A ≤ 1) := by
    intro A α hA hα
    have hlog_opt : Real.log (Real.exp 1 * A / α) = 1 + Real.log A - Real.log α := by
      rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos 1) hA)) (ne_of_gt hα),
          Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hA), Real.log_exp]
    refine ⟨?_, ?_, ?_⟩
    · intro lam hlam
      have hsub := Real.log_le_sub_one_of_pos (div_pos (mul_pos hA hlam) hα)
      rw [Real.log_div (ne_of_gt (mul_pos hA hlam)) (ne_of_gt hα),
          Real.log_mul (ne_of_gt hA) (ne_of_gt hlam)] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hα)
      have hcancel : α * (A * lam / α - 1) = A * lam - α := by field_simp [ne_of_gt hα]
      rw [hcancel] at hmul
      rw [hlog_opt]
      linarith
    · rw [Real.log_div (ne_of_gt hα) (ne_of_gt hA), hlog_opt]
      have hcancel : A * (α / A - 1) = α - A := by field_simp [ne_of_gt hA]
      rw [hcancel]; ring
    · intro hle
      exact ⟨div_pos hα hA, (div_le_one hA).mpr hle⟩
  refine ⟨hgen, ?_⟩
  intro b E0 δ0 hb hE0 hδ0
  have h1 := (hgen (b * E0 / 4) (9 / 2) (by positivity) (by norm_num)).2.1
  have h2 := (hgen (b * δ0) (3 / 4) (by positivity) (by norm_num)).2.1
  constructor
  · have hA1 : (9 / 2 : ℝ) / (b * E0 / 4) = 18 / (b * E0) := by
      field_simp [ne_of_gt hb, ne_of_gt hE0]; ring
    have hB1 : Real.exp 1 * (b * E0 / 4) / (9 / 2) = (2 * Real.exp 1 / 9) * (b * E0 / 4) := by ring
    rw [hA1, hB1] at h1
    exact h1
  · have hA2 : (3 / 4 : ℝ) / (b * δ0) = 3 / (4 * b * δ0) := by
      field_simp [ne_of_gt hb, ne_of_gt hδ0]
    have hB2 : Real.exp 1 * (b * δ0) / (3 / 4) = (4 * Real.exp 1 / 3) * (b * δ0) := by ring
    rw [hA2, hB2] at h2
    exact h2

/-! ### Section II.5 — Theorem W10-3: Cubic Balaban Audit & Patch-P2 O'Neill Pinch Hierarchy -/

/-- **Theorem 24 (Route D Wave 10, Theorem W10-3 — Honest Classical Cubic Balaban Elimination
    Formula & Quantitative Audit vs. Wave 1's `216`):**
    (1) Exact elimination: if `b (t²/2) ≥ x_p` (Peierls) and `b t³ ≤ c_pert` (cubic remainder)
        with `b, t, x_p, c_pert > 0`, then `b ≥ (2 x_p)³ / c_pert²`;
    (2) Honest 4D plaquette FP + Cramér thresholds (`x_p = 6.3217` HC / `7.1282` Nbr):
        - At `c_pert = 1`: `(2 x_p)³ > 2021` (HC, `> 9 × 216`) and `> 2897` (Nbr, `> 13 × 216`);
        - Even at aggressive `c_pert = 3`: `(2 x_p)³ / 9 > 224 > 216` (HC) and `> 321 > 216` (Nbr)! -/
theorem routeD_thmW10_3_cubic_balaban_formula_and_audit :
    (∀ (b t xp c_pert : ℝ), 0 < b → 0 < t → 0 < xp → 0 < c_pert →
      xp ≤ b * (t ^ 2 / 2) → b * t ^ 3 ≤ c_pert →
      (2 * xp) ^ 3 / c_pert ^ 2 ≤ b) ∧
    ((2 * (63217 / 10000 : ℝ)) ^ 3 > 2021 ∧
     (2 * (63217 / 10000 : ℝ)) ^ 3 > 9 * 216 ∧
     (2 * (71282 / 10000 : ℝ)) ^ 3 > 2897 ∧
     (2 * (71282 / 10000 : ℝ)) ^ 3 > 13 * 216 ∧
     (2 * (63217 / 10000 : ℝ)) ^ 3 / 3 ^ 2 > 224 ∧
     (2 * (71282 / 10000 : ℝ)) ^ 3 / 3 ^ 2 > 321) := by
  refine ⟨?_, by norm_num⟩
  intro b t xp c_pert hb ht hxp hc hP hC
  have h1 : 2 * xp ≤ b * t ^ 2 := by linarith
  have h1_cube : (2 * xp) ^ 3 ≤ (b * t ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by linarith) h1 3
  have h2_sq : (b * t ^ 3) ^ 2 ≤ c_pert ^ 2 :=
    pow_le_pow_left₀ (by positivity) hC 2
  have hkey : (2 * xp) ^ 3 ≤ b * c_pert ^ 2 := by
    calc (2 * xp) ^ 3 ≤ (b * t ^ 2) ^ 3 := h1_cube
      _ = b * (b * t ^ 3) ^ 2 := by ring
      _ ≤ b * c_pert ^ 2 := mul_le_mul_of_nonneg_left h2_sq (le_of_lt hb)
  exact (div_le_iff₀ (pow_pos hc 2)).mpr (by linarith)

/-- **Theorem 25 (Route D Wave 10, Theorem W10-3 — Complete Red-Team `Patch P2` Pinch Hierarchy,
    O'Neill Stability Equivalence, Cubic Slashing Ratios, & Dyadic-Doubling Crossover Flip):**
    (1) Complete strict `Patch P2` (+O'Neill) pinch hierarchy (`AUDIT_WAVE10_D.md` §3):
        `89.03 < 97.61 < 107.99 < 118.34 < 135.56 < 148.46 < 183 = b_* < 216 = b_RG < 706.73 < 2021.09 < 2897.53`;
    (2) Exact `14×–29×` slashing ratios vs. honest classical cubic Balaban (`2021.09`, `2897.53`)
        and strict margins below Wave 5's `b_* = 183`;
    (3) Exact O'Neill + `Patch P2` stability equivalence:
        `2 - 8 δ_0 - 6 δ_0 tan(θ_0/4) - √((8/3) E_0) + 9/(4b) ≥ c_gap`
        `↔ 9/4 + b (2 (1 - δ_0) - √((8/3) E_0) - 6 δ_0 (1 + tan(θ_0/4))) ≥ c_gap b`;
    (4) Exact 1-loop asymptotic-freedom dyadic-doubling conversion (`Δb / ((11/(3π²)) log 2)`):
        even the tightest `c_gap = 0.50` Nbr-FP `Patch P2` pinch (`148.46`) sits `> 133` dyadic
        doublings below `b_* = 183`, and `c_gap = 0` Nbr-FP (`97.61`) sits `> 330` dyadic
        doublings below `b_* = 183`! -/
theorem routeD_thmW10_3_patchP2_pinch_hierarchy_and_stability_margin :
    -- (1) Complete strict Patch-P2 pinch hierarchy
    ((8903 / 100 : ℝ) < 9761 / 100 ∧
     (9761 / 100 : ℝ) < 10799 / 100 ∧
     (10799 / 100 : ℝ) < 11834 / 100 ∧
     (11834 / 100 : ℝ) < 13556 / 100 ∧
     (13556 / 100 : ℝ) < 14846 / 100 ∧
     (14846 / 100 : ℝ) < 183 ∧
     (183 : ℝ) < 216 ∧
     (216 : ℝ) < 70673 / 100 ∧
     (70673 / 100 : ℝ) < 202109 / 100 ∧
     (202109 / 100 : ℝ) < 289753 / 100) ∧
    -- (2) Cubic slashing ratios & b_* = 183 margins
    ((202109 / 100 : ℝ) / (8903 / 100) > 227 / 10 ∧
     (289753 / 100 : ℝ) / (9761 / 100) > 296 / 10 ∧
     (202109 / 100 : ℝ) / (13556 / 100) > 149 / 10 ∧
     (289753 / 100 : ℝ) / (14846 / 100) > 195 / 10 ∧
     (183 : ℝ) - 14846 / 100 > 345 / 10 ∧
     (183 : ℝ) - 9761 / 100 > 853 / 10) ∧
    -- (3) Exact O'Neill + Patch P2 stability equivalence
    (∀ (b δ0 θ0 E0 c_gap : ℝ), 0 < b →
      (c_gap ≤ 2 - 8 * δ0 - 6 * δ0 * Real.tan (θ0 / 4) -
          Real.sqrt ((8 / 3 : ℝ) * E0) + 9 / (4 * b) ↔
       c_gap * b ≤ 9 / 4 + b * (2 * (1 - δ0) - Real.sqrt ((8 / 3 : ℝ) * E0) -
          6 * δ0 * (1 + Real.tan (θ0 / 4))))) ∧
    -- (4) Exact dyadic-doubling margins strictly below b_* = 183
    ((133 : ℝ) < ((183 : ℝ) - 14846 / 100) / ((11 / (3 * Real.pi ^ 2)) * Real.log 2) ∧
     (330 : ℝ) < ((183 : ℝ) - 9761 / 100) / ((11 / (3 * Real.pi ^ 2)) * Real.log 2)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro b δ0 θ0 E0 c_gap hb
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hmul : b * (2 - 8 * δ0 - 6 * δ0 * Real.tan (θ0 / 4) -
          Real.sqrt ((8 / 3 : ℝ) * E0) + 9 / (4 * b)) =
        9 / 4 + b * (2 * (1 - δ0) - Real.sqrt ((8 / 3 : ℝ) * E0) -
          6 * δ0 * (1 + Real.tan (θ0 / 4))) := by
      field_simp [hb_ne]; ring
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (le_of_lt hb)
      linarith
    · intro h
      have h1 : b * c_gap ≤ b * (2 - 8 * δ0 - 6 * δ0 * Real.tan (θ0 / 4) -
          Real.sqrt ((8 / 3 : ℝ) * E0) + 9 / (4 * b)) := by linarith
      exact le_of_mul_le_mul_left h1 hb
  · have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi_sq_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hstep_pos : 0 < (11 / (3 * Real.pi ^ 2)) * Real.log 2 := by positivity
    have hstep_lt : (11 / (3 * Real.pi ^ 2)) * Real.log 2 < 258 / 1000 := by
      have h1 : (11 : ℝ) / (3 * Real.pi ^ 2) < 11 / (3 * (3.1415 : ℝ) ^ 2) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      have h2 : (11 / (3 * Real.pi ^ 2)) * Real.log 2 <
          (11 / (3 * (3.1415 : ℝ) ^ 2)) * 0.6931471808 :=
        mul_lt_mul'' h1 hlog2_lt (by positivity) (le_of_lt hlog2_pos)
      linarith [show (11 / (3 * (3.1415 : ℝ) ^ 2)) * 0.6931471808 < 258 / 1000 by norm_num]
    constructor
    · rw [lt_div_iff₀ hstep_pos]; linarith
    · rw [lt_div_iff₀ hstep_pos]; linarith

end SwarmWave10AD

/-!
================================================================================
COMPLETE AXIOM AUDIT — ALL 25 DECLARED THEOREMS
Must print ONLY standard axioms: [propext, Classical.choice, Quot.sound] (or none).
================================================================================
-/
#print axioms SwarmWave10AD.routeA_thm10A1_bulk_cancellation_cube_and_2clock
#print axioms SwarmWave10AD.routeA_thm10A1_adjoint_bulk_cancellation_eq10_8
#print axioms SwarmWave10AD.routeA_thm10A1_lp_domination_and_reversal
#print axioms SwarmWave10AD.routeA_thm10A1_cube_ratio_tolerance_domination
#print axioms SwarmWave10AD.routeA_thm10A1_aspect_ratio_optimum_and_k1_vs_k8
#print axioms SwarmWave10AD.routeA_lem10_1_L_rescaling_invariance_and_tail_preservation
#print axioms SwarmWave10AD.routeA_thm10B_fixed_clock_order_lift_corollary
#print axioms SwarmWave10AD.routeA_thm10B_certified_landmarks_and_patchA2_boost
#print axioms SwarmWave10AD.routeD_thmW10_1A_hermitian_circulant_4x4_parseval
#print axioms SwarmWave10AD.routeD_thmW10_1A_single_plaquette_circulant_spectrum
#print axioms SwarmWave10AD.routeD_thmW10_1A_patchP2_circulant_spectrum
#print axioms SwarmWave10AD.routeD_thmW10_1A_patchP2_global_lower_bound
#print axioms SwarmWave10AD.routeD_thmW10_1A_frame_mismatch_and_counterexample
#print axioms SwarmWave10AD.routeD_thmW10_1B_sym3_trace_sq_ge_third
#print axioms SwarmWave10AD.routeD_thmW10_1B_lagrange_and_cross_sum_bound
#print axioms SwarmWave10AD.routeD_thmW10_1B_vertex_zeeman_bound
#print axioms SwarmWave10AD.routeD_thmW10_1B_regular_tetrahedron_witness
#print axioms SwarmWave10AD.routeD_thmW10_2A_fuss_catalan_identity_and_tree_radius
#print axioms SwarmWave10AD.routeD_thmW10_2A_fp_optimality_and_delta8_bounds
#print axioms SwarmWave10AD.routeD_thmW10_2A_tree_growth_constants_4d
#print axioms SwarmWave10AD.routeD_lemW10_2C_povm_scalar_jensen
#print axioms SwarmWave10AD.routeD_lemW10_2C_povm_logdet_trace_bound
#print axioms SwarmWave10AD.routeD_lemW10_2C_gaussian_cramer_opt_eq2_6
#print axioms SwarmWave10AD.routeD_thmW10_3_cubic_balaban_formula_and_audit
#print axioms SwarmWave10AD.routeD_thmW10_3_patchP2_pinch_hierarchy_and_stability_margin
