/-
Formal Lean 4.28.0 certification of Wave 7 Swarm Breakthroughs (Red-Team Audited):

  PART I — Route B Wave 7 (`route_b_affinity/WAVE7_HOLONOMY_DOBRUSHIN.md` +
           `route_e_redteam/AUDIT_WAVE7_B.md` — 4/4 CLEAN SWEEP FULL PASS):
    1. `routeB_thmW7_0_susy_trig_identity`: 3-line exact SUSY trigonometric identity
       3 + (-2 cos θ / sin θ + (x/10) sin θ)^2 - (2/sin^2 θ + (x/10) cos θ) + (6/25) x^2 sin^2 θ
         = 2/sin^2 θ - 1 - (x/2) cos θ + (x^2/4) sin^2 θ;
    2. `routeB_thmW7_0_susy_deriv_factorization`: exact `HasDerivAt` for
       f_x(θ) = -2 cos θ / sin θ + (x/10) sin θ certifying f_x'(θ) = 2/sin^2 θ + (x/10) cos θ
       and 3 + f_x(θ)^2 - f_x'(θ) + (6/25) x^2 sin^2 θ = V_x(θ);
    3. `routeB_thmW7_0_mixed_angle_constants`: orthogonal superposition bound
       a cos^2 ψ + b sin^2 ψ <= 5/48, √(5/48) < 8√2/(9π), and s=1 Dobrushin lift
       (1/18)√(48/5) = 2√15/45 > 1721/10000 > 9/56;
    4. `routeB_thmW7_1_tilted_stationarity_bound`: exact |V|-canceling stationary
       tilted-measure W_1 bound of Theorem W7-1(3) (Bubley-Dyer path coupling);
    5. `routeB_thmW7_2A_plaquette_amgm_bound`: single-plaquette transverse eigenvalue
       bound -cos θ + √(1 + λ^2 + 2 λ cos θ) <= 1/(2λ) + λ (exact slack (u - λ)^2/(2λ))
       and longitudinal bound -cos θ + |λ + cos θ| <= max(λ, 2 - λ) <= 1/(2λ) + λ for λ >= 1/2;
    6. `routeB_thmW7_2A_tetrahedron_hessian_and_threshold`: AM-GM minimum
       4√6 <= 3/λ + 8λ (attained uniquely at λ_* = √6/4 > 1/2), explicit 4-vector regular
       tetrahedron attainment (horizontal ∑ t_μ = 0, unit norm, pairwise dot -1/3, Rayleigh -4√6),
       and B_1 O'Neill-BE threshold 5/2 - 4√6 b > 0 ↔ b < 5√6/48 > 2551/10000 > 2131/10000;
    7. `routeB_thmW7_2B_A7_exact_inversion`: exact 7x7 tree-gauge Dobrushin linear system
       (I_7 - g A_7) x = e_0, exact rational sum ∑ x_i = (1 + g)/(1 - 4g - 6g^2), and
       coordinate nonnegativity on [0, (√37 - 5)/12);
    8. `routeB_thmW7_2B_threshold_and_hierarchy`: exact equivalence
       6 g(1 + g)/(1 - 4g - 6g^2) < 1 ↔ g < (√37 - 5)/12 ↔ b < (√37 - 5)/√15, and strict
       hierarchy 9/56 < 0.2131 < 0.2333 < 5√6/48 < 0.2795 < (√37 - 5)/√15 < 0.2796;
    9. `routeB_thmW7_2B_weighted_alpha_bounds`: exact η = 0 collapse of α_η^{sp}, α_η^{temp}
       to 6g(1+g)/(1 - 4g - 6g^2) and exponential bounds α_η^{sp} <= e^{(3/2)η} α_0,
       α_η^{temp} <= e^η α_0 yielding explicit OS gap η_DS >= (2/3) log(1/α_0) > 0;
   10. `routeB_thmW7_3A_maxwell_B1_exact`: exact closed-form 4D Maxwell harmonic vector
       A = (-7/48, 1/48, 7/48, -1/48, 0, 0, 0, 0) on B_1(v): gauge-fixing ∑ A_i = 0,
       Euler-Lagrange L(K_{2,2,2,2}) A = -e_0 + e_2, α_DS^{Maxwell}(B_1) = 2 > 1,
       and self-plaquette Kantorovich lower bound 6|A_0 - A_2| = 7/4 > 1.

  PART II — Route A Wave 7 (`route_a_pressure/WAVE7_SMALL_N_SEED.md` +
            `route_e_redteam/AUDIT_WAVE7_AD.md` §1):
   11. `routeA_thm7B_spatial_drop_identity`: exact 3-line 4-axis spatial-drop identity Eq. (7.2)
       H_{s/t}(t; k, s1, s2) = H_{k/t}(t; s, s1, s2) - (s/t) H_{k/s}(s; t, s1, s2);
   12. `routeA_thm7B_discrete_jensen_T_ge_rho`: Eq. (7.4) regime T >= ρ (both ρ <= T <= 1
       via convexity of x^σ and T > 1 via w_j^σ <= w_j => H_σ > (σ - 1) log 2 >= h_σ(λ_min));
   13. `routeA_thm7B_fsigma_derivs_and_convex`: exact HasDerivAt for f_σ(z) = σ z^{-d} - z^{-(d+cδ)}
       and f_σ'(z), proving StrictAntiOn and ConvexOn on [z_min, ∞) under Eq. (7.3);
   14. `routeA_thm7B_log_linearization`: elementary log linearization
       (σ - 1) log(1 + T) + log((1 + T)/(1 + W)) >= (1/(1 + T))(σ T - W);
   15. `routeA_thm7B_discrete_jensen_T_lt_rho`: Eq. (7.4) regime T < ρ (both the impossible
       branch S >= C/z_min => False and the finite Jensen bound H_σ >= (S/(1+ρ)) f_σ(C/S));
   16. `routeA_thm7B_Slb_monotone_replacement`: strict monotonicity of S ↦ S f_σ(C/S) on
       (0, C/z_min] under Eq. (7.3), justifying replacing S by S_lb(ζ);
   17. `routeA_thm7A_holder_step1_bound`: exact Multi-Clock Holder inequality
       U_a^{k-a+1} <= U_{a-1}^{k-a} U_k and Eq. (7.1);
   18. `routeA_thm7A_holder_patched_monotonicity`: Red-Team's exact necessary & sufficient
       monotonicity condition (u_a/u_{a-1})^{k-a}[(k-a+1) + u_a(k-a+1 - k/a)] <= k/a
       certifying max_{x in [0, u_a]} g(x) = g(u_a);
   19. `routeA_thm7A_holder_redteam_counterexample`: formal certification of Agent 5's
       counterexample (a=2, k=3, u_a=9/10, u_1=180/149) refuting the unpatched line-56 clause.

  PART III — Route D Wave 7 (`route_d_rg_bridge/WAVE7_ONESHOT_LUV.md` +
             `route_e_redteam/AUDIT_WAVE7_AD.md` §2):
   20. `complex_trig_sym_identities`: foundational complex exponential/trig identities
       vC(2p) = (1 + e^{ip}) vC(p) and -(1/4)(1 - e^{-ip}) vC(p) = sin^2(p/2);
   21. `routeD_lemW7_1_sym9_markov_factorization`: D = 3 (`sym9`) exact factorization
       M3(p) D(p) = D(2p) Mt3(p), nonnegativity, row-stochasticity ∑_ν Mt3_{μν} = 1,
       and exact gauge covariance M3(p) v(p) = v(2p);
   22. `routeD_lemW7_1_sym9_corners_and_lower_triangular`: D = 3 vanishing at ALL 7 nonzero
       corners M3(πσ) = 0 and exact lower-block-triangularity w^* M3(p) v(p) = 0 for w ⊥ v(2p);
   23. `routeD_lemW7_1_sym27_markov_factorization`: D = 4 (`sym27`, with Red-Team's fixed
       `-1/4` sign!) exact factorization M4(p) D(p) = D(2p) Mt4(p), nonnegativity,
       row-stochasticity ∑_ν Mt4_{μν} = 1, and exact gauge covariance M4(p) v(p) = v(2p);
   24. `routeD_lemW7_1_sym27_corners_and_sign_bug_witness`: D = 4 vanishing at ALL 15 nonzero
       corners M4(πσ) = 0 + explicit witness that the buggy `+1/4` sign breaks gauge covariance;
   25. `routeD_lemW7_1_zero_aliasing_j0_exists`: Agent 5's 1-line maximal-j_0 corner-hit
       lemma for ALL D >= 1, ALL L = 2^k >= 2, and ALL m not divisible by 2^k;
   26. `routeD_lemW7_1_zero_aliasing_product_zero`: ordered matrix product vanishing
       ∏_{j=0}^{k-1} M(2^j p_m) = 0 (general + instantiated for D=3 `sym9` and D=4 `sym27`);
   27. `routeD_thmW7_UV2B_woodbury_eq15`: exact 1-line finite-dimensional Woodbury operator
       bound 0 <= κ ⟨y, P x⟩ <= ‖y‖^2 whenever (Q + κ Pᵀ P) x = Pᵀ y, Q ⪰ 0, κ > 0;
   28. `routeD_thmW7_UV2B_commutator_eq16`: exact non-Gaussian `sym9` mixing commutator
       κ_phys λ_fine ‖P_L‖^2 = ((π/(2L))/sin(π/(2L))) √(1 + sin^2(π/(2L))) in (1, 1.571]
       for all L >= 2 (with exact L = 2 value π√3/4 < 1.37);
   29. `routeD_thmW7_UV3A_rg_cancellation`: exact 1-loop RG cancellation
       2^j exp(γ b_j) = exp(γ b) for γ = 3π^2/11, uniform 19,755x safety margin,
       and certified hierarchy 183 < 184 < 205 < 216.

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

open Real Finset BigOperators

namespace SwarmWave7

/-! ============================================================================
    PART I — ROUTE B WAVE 7
    (`WAVE7_HOLONOMY_DOBRUSHIN.md` + `AUDIT_WAVE7_B.md` — 4/4 CLEAN SWEEP PASS)
    ============================================================================ -/

/-- Superpotential `f_x(θ) = -2 cos θ / sin θ + (x/10) sin θ` of Theorem W7-0. -/
def susySuperpotential (x θ : ℝ) : ℝ :=
  -2 * (Real.cos θ / Real.sin θ) + (x / 10) * Real.sin θ

/-- Schrödinger radial potential `V_x(θ) = 2/sin²θ - 1 - (x/2) cos θ + (x²/4) sin²θ`. -/
def susyPotential (x θ : ℝ) : ℝ :=
  2 / (Real.sin θ) ^ 2 - 1 - (x / 2) * Real.cos θ + (x ^ 2 / 4) * (Real.sin θ) ^ 2

/-- **Theorem 1 (Route B Wave 7, Theorem W7-0 Eq. 4):**
    Exact 3-line supersymmetric trigonometric identity for all `θ, x ∈ ℝ` with `sin θ ≠ 0`. -/
theorem routeB_thmW7_0_susy_trig_identity (x θ : ℝ) (hs : Real.sin θ ≠ 0) :
    3 + (susySuperpotential x θ) ^ 2 - (2 / (Real.sin θ) ^ 2 + (x / 10) * Real.cos θ)
      + (6 / 25 : ℝ) * x ^ 2 * (Real.sin θ) ^ 2
      = susyPotential x θ := by
  unfold susySuperpotential susyPotential
  have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hs]
  nlinarith [hcs]

/-- **Theorem 2 (Route B Wave 7, Theorem W7-0 Eq. 4 Derivative Factorization):**
    `HasDerivAt` for `f_x(θ)` giving `f_x'(θ) = 2/sin²θ + (x/10) cos θ`, hence
    `3 + f_x(θ)² - f_x'(θ) + (6/25) x² sin²θ = V_x(θ)`. -/
theorem routeB_thmW7_0_susy_deriv_factorization (x θ : ℝ) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (susySuperpotential x) (2 / (Real.sin θ) ^ 2 + (x / 10) * Real.cos θ) θ ∧
    3 + (susySuperpotential x θ) ^ 2 - (2 / (Real.sin θ) ^ 2 + (x / 10) * Real.cos θ)
      + (6 / 25 : ℝ) * x ^ 2 * (Real.sin θ) ^ 2 = susyPotential x θ := by
  constructor
  · unfold susySuperpotential
    have h1 : HasDerivAt (fun t => Real.cos t / Real.sin t)
        ((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / (Real.sin θ) ^ 2) θ :=
      (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
    have h2 : HasDerivAt (fun t => -2 * (Real.cos t / Real.sin t))
        (-2 * ((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / (Real.sin θ) ^ 2)) θ :=
      h1.const_mul (-2)
    have h3 : HasDerivAt (fun t => (x / 10) * Real.sin t) ((x / 10) * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (x / 10)
    have hsum := h2.add h3
    convert hsum using 1
    have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hs]
    nlinarith [hsc]
  · exact routeB_thmW7_0_susy_trig_identity x θ hs

/-- **Theorem 3 (Route B Wave 7, Theorem W7-0 Mixed-Angle Constants & s=1 Lift):**
    (1) Orthogonal Beckmann superposition `a cos²ψ + b sin²ψ ≤ 5/48` when `a ≤ 1/12`, `b ≤ 5/48`;
    (2) Strict improvement `√(5/48) < 8√2 / (9π)` (eliminating the `√2` triangle-inequality gap);
    (3) Single-link `s=1` 4D Dobrushin lift `(1/18)√(48/5) = 2√15/45 > 1721/10000 > 9/56`. -/
theorem routeB_thmW7_0_mixed_angle_constants :
    (∀ (a b ψ : ℝ), a ≤ 1 / 12 → b ≤ 5 / 48 →
      a * (Real.cos ψ) ^ 2 + b * (Real.sin ψ) ^ 2 ≤ 5 / 48) ∧
    Real.sqrt (5 / 48) < 8 * Real.sqrt 2 / (9 * Real.pi) ∧
    (1 / 18 : ℝ) * Real.sqrt (48 / 5) = 2 * Real.sqrt 15 / 45 ∧
    (9 / 56 : ℝ) < (1721 / 10000 : ℝ) ∧
    (1721 / 10000 : ℝ) < 2 * Real.sqrt 15 / 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b ψ ha hb
    have h1 : (Real.cos ψ) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : (Real.sin ψ) ^ 2 ≥ 0 := sq_nonneg _
    have h3 : (Real.cos ψ) ^ 2 + (Real.sin ψ) ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
    nlinarith
  · have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hL : (0 : ℝ) ≤ Real.sqrt (5 / 48) := Real.sqrt_nonneg _
    have hR : (0 : ℝ) < 8 * Real.sqrt 2 / (9 * Real.pi) := by positivity
    have hsq : (Real.sqrt (5 / 48)) ^ 2 < (8 * Real.sqrt 2 / (9 * Real.pi)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 48), div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (3.1416 - Real.pi)]
    nlinarith [sq_nonneg (8 * Real.sqrt 2 / (9 * Real.pi) - Real.sqrt (5 / 48))]
  · have h1 : (48 / 5 : ℝ) = (4 / 5) ^ 2 * 15 := by norm_num
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    ring
  · norm_num
  · have hsq : ((1721 / 10000 : ℝ)) ^ 2 < (2 * Real.sqrt 15 / 45) ^ 2 := by
      simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
      norm_num
    have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 15 / 45 := by positivity
    nlinarith

/-- **Theorem 4 (Route B Wave 7, Theorem W7-1(3) Tilted Stationarity Contraction):**
    Exact `|V|`-canceling stationary Wasserstein bound from Bubley–Dyer path coupling:
    if `W ≤ (1 - (m₀/V)(1 - α)) W + (C/V) h` with `m₀ > 0`, `V > 0`, `α < 1`, then
    `W ≤ (C / (m₀ (1 - α))) h`. -/
theorem routeB_thmW7_1_tilted_stationarity_bound
    (W m0 V α C h : ℝ)
    (hm0 : 0 < m0) (hV : 0 < V) (hα : α < 1)
    (hstat : W ≤ (1 - (m0 / V) * (1 - α)) * W + (C / V) * h) :
    W ≤ (C / (m0 * (1 - α))) * h := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hden : 0 < m0 * (1 - α) := mul_pos hm0 h1α
  have h2 : (m0 / V) * (1 - α) * W ≤ (C / V) * h := by linarith
  have h3 : (m0 * (1 - α) * W) / V ≤ (C * h) / V := by
    convert h2 using 1 <;> ring
  have h4 : m0 * (1 - α) * W ≤ C * h := (div_le_div_iff_of_pos_right hV).mp h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- **Theorem 5 (Route B Wave 7, Theorem W7-2(A) Single-Plaquette AM–GM Bounds):**
    For all `λ ≥ 1/2` and `θ ∈ ℝ`, setting `u := √(1 + λ² + 2 λ cos θ)`:
    (1) Exact transverse slack `(1/(2λ) + λ) - (-cos θ + u) = (u - λ)² / (2λ) ≥ 0`;
    (2) Exact longitudinal slack `(1/(2λ) + λ) - (2 - λ) = (2λ - 1)² / (2λ) ≥ 0`,
        hence `-cos θ + |λ + cos θ| ≤ max λ (2 - λ) ≤ 1/(2λ) + λ`. -/
theorem routeB_thmW7_2A_plaquette_amgm_bound (lam θ : ℝ) (hlam : 1 / 2 ≤ lam) :
    let u := Real.sqrt (1 + lam ^ 2 + 2 * lam * Real.cos θ)
    (1 / (2 * lam) + lam) - (-Real.cos θ + u) = (u - lam) ^ 2 / (2 * lam) ∧
    -Real.cos θ + u ≤ 1 / (2 * lam) + lam ∧
    (1 / (2 * lam) + lam) - (2 - lam) = (2 * lam - 1) ^ 2 / (2 * lam) ∧
    -Real.cos θ + |lam + Real.cos θ| ≤ 1 / (2 * lam) + lam := by
  intro u
  have hlam_pos : 0 < lam := by linarith
  have hrad : 0 ≤ 1 + lam ^ 2 + 2 * lam * Real.cos θ := by
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith [sq_nonneg (lam - 1)]
  have hu2 : u ^ 2 = 1 + lam ^ 2 + 2 * lam * Real.cos θ := Real.sq_sqrt hrad
  have htr : (1 / (2 * lam) + lam) - (-Real.cos θ + u) = (u - lam) ^ 2 / (2 * lam) := by
    field_simp [ne_of_gt hlam_pos]
    nlinarith [hu2]
  have hlo : (1 / (2 * lam) + lam) - (2 - lam) = (2 * lam - 1) ^ 2 / (2 * lam) := by
    field_simp [ne_of_gt hlam_pos]
    ring
  refine ⟨htr, ?_, hlo, ?_⟩
  · have hnn : 0 ≤ (u - lam) ^ 2 / (2 * lam) := by positivity
    linarith
  · have hnn : 0 ≤ (2 * lam - 1) ^ 2 / (2 * lam) := by positivity
    have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have h1 : lam ≤ 1 / (2 * lam) + lam := by
      have : 0 < 1 / (2 * lam) := by positivity
      linarith
    have h2 : 2 - lam ≤ 1 / (2 * lam) + lam := by linarith
    rcases abs_cases (lam + Real.cos θ) with ⟨hab, _⟩ | ⟨hab, _⟩
    · rw [hab]; linarith
    · rw [hab]; linarith

/-- **Theorem 6 (Route B Wave 7, Theorem W7-2(A) Vertex-Star AM–GM, Regular Tetrahedron & B₁ LSI):**
    (1) `∀ λ > 0, 4√6 ≤ 3/λ + 8λ`, attained at `λ_* = √6 / 4 > 1/2`;
    (2) Explicit regular tetrahedron `t₀, t₁, t₂, t₃ ∈ ℝ³` with `∑ t_μ = 0`, `‖t_μ‖² = 1`,
        `⟨t_μ, t_ν⟩ = -1/3` (`μ ≠ ν`), and exact Rayleigh quotient `24(-4√(2/3))/8 = -4√6`;
    (3) `B₁` O'Neill–Bakry–Émery threshold: `5/2 - 4√6 b > 0 ↔ b < 5√6 / 48`, with
        `2131/10000 < 2551/10000 < 5√6 / 48` (beating the global 4D Watson ceiling `0.2131`). -/
theorem routeB_thmW7_2A_tetrahedron_hessian_and_threshold :
    (∀ lam : ℝ, 0 < lam → 4 * Real.sqrt 6 ≤ 3 / lam + 8 * lam) ∧
    (3 / (Real.sqrt 6 / 4) + 8 * (Real.sqrt 6 / 4) = 4 * Real.sqrt 6) ∧
    ((1 / 2 : ℝ) < Real.sqrt 6 / 4) ∧
    (let t : Fin 4 → Fin 3 → ℝ :=
        ![![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3],
          ![1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3],
          ![-1 / Real.sqrt 3, 1 / Real.sqrt 3, -1 / Real.sqrt 3],
          ![-1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3]]
     (∀ a : Fin 3, ∑ μ : Fin 4, t μ a = 0) ∧
     (∀ μ : Fin 4, ∑ a : Fin 3, (t μ a) ^ 2 = 1) ∧
     (∀ μ ν : Fin 4, μ ≠ ν → ∑ a : Fin 3, t μ a * t ν a = -(1 / 3 : ℝ))) ∧
    ((24 : ℝ) * (-4 * Real.sqrt (2 / 3)) / 8 = -4 * Real.sqrt 6) ∧
    (∀ b : ℝ, 0 < 5 / 2 - 4 * Real.sqrt 6 * b ↔ b < 5 * Real.sqrt 6 / 48) ∧
    ((2131 / 10000 : ℝ) < 2551 / 10000 ∧ (2551 / 10000 : ℝ) < 5 * Real.sqrt 6 / 48) := by
  have hs6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    have hpos : 0 < 3 / lam + 8 * lam := by positivity
    have hsq : (4 * Real.sqrt 6) ^ 2 ≤ (3 / lam + 8 * lam) ^ 2 := by
      have hdiff : (3 / lam + 8 * lam) ^ 2 - (4 * Real.sqrt 6) ^ 2 = (3 / lam - 8 * lam) ^ 2 := by
        rw [mul_pow, hs6_sq]
        field_simp [ne_of_gt hlam]
        ring
      nlinarith [sq_nonneg (3 / lam - 8 * lam)]
    nlinarith
  · field_simp [ne_of_gt hs6_pos]
    nlinarith [hs6_sq]
  · have hsq : ((1 / 2 : ℝ)) ^ 2 < (Real.sqrt 6 / 4) ^ 2 := by
      simp only [div_pow, hs6_sq]; norm_num
    nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · intro a
      fin_cases a <;> simp [Fin.sum_univ_four] <;> ring
    · intro μ
      fin_cases μ <;> simp [Fin.sum_univ_three] <;> field_simp [hs3_ne] <;> nlinarith [hs3_sq]
    · intro μ ν hne
      fin_cases μ <;> fin_cases ν
      all_goals first
        | exact absurd rfl hne
        | (simp [Fin.sum_univ_three]; field_simp [hs3_ne]; nlinarith [hs3_sq])
  · have h23 : (2 / 3 : ℝ) = (1 / 3) ^ 2 * 6 := by norm_num
    rw [h23, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    ring
  · intro b
    constructor
    · intro h
      have h1 : 4 * Real.sqrt 6 * b < 5 / 2 := by linarith
      have h2 : b < (5 / 2) / (4 * Real.sqrt 6) := by
        rwa [lt_div_iff₀ (by positivity), mul_comm]
      have heq : (5 / 2) / (4 * Real.sqrt 6) = 5 * Real.sqrt 6 / 48 := by
        field_simp [ne_of_gt hs6_pos]
        nlinarith [hs6_sq]
      linarith
    · intro hb
      have h1 : 4 * Real.sqrt 6 * b < 4 * Real.sqrt 6 * (5 * Real.sqrt 6 / 48) :=
        mul_lt_mul_of_pos_left hb (by positivity)
      have heq : 4 * Real.sqrt 6 * (5 * Real.sqrt 6 / 48) = 5 / 2 := by
        have : 4 * Real.sqrt 6 * (5 * Real.sqrt 6 / 48) = 20 * (Real.sqrt 6) ^ 2 / 48 := by ring
        rw [this, hs6_sq]; norm_num
      linarith
  · constructor
    · norm_num
    · have hsq : ((2551 / 10000 : ℝ)) ^ 2 < (5 * Real.sqrt 6 / 48) ^ 2 := by
        simp only [div_pow, mul_pow, hs6_sq]; norm_num
      have hpos : (0 : ℝ) ≤ 5 * Real.sqrt 6 / 48 := by positivity
      nlinarith

/-- Axis index on the 7 active tree-gauge links of `B₁(v)` (`e_j = +1` gauged to `I`):
    `0 ↔ +0, 1 ↔ -0, 2 ↔ -1, 3 ↔ +2, 4 ↔ -2, 5 ↔ +3, 6 ↔ -3`. -/
def b1Axis : Fin 7 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3

/-- Exact `7 × 7` adjacency matrix `A_7` on the 7 active links of `B₁(v)`. -/
def A7Mat : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j => if b1Axis i ≠ b1Axis j then 1 else 0

/-- Exact rational solution `x = (I_7 - g A_7)⁻¹ e_0` of Theorem W7-2(B). -/
def x7Sol (g : ℝ) : Fin 7 → ℝ :=
  let D := (1 + 2 * g) * (1 - 4 * g - 6 * g ^ 2)
  ![ (1 - 2 * g - 9 * g ^ 2 - 6 * g ^ 3) / D,
     (5 * g ^ 2 + 6 * g ^ 3) / D,
     g * (1 + 2 * g) / D,
     g * (1 + g) / D,
     g * (1 + g) / D,
     g * (1 + g) / D,
     g * (1 + g) / D ]

/-- **Theorem 7 (Route B Wave 7, Theorem W7-2(B) Exact `7 × 7` Rational Inversion):**
    For every `g ∈ ℝ` with `1 + 2 g ≠ 0` and `1 - 4 g - 6 g² ≠ 0`:
    (1) `x = x7Sol g` satisfies the exact `7 × 7` system `(I_7 - g A_7) x = e_0`;
    (2) Exact cancellation of `(1 + 2 g)`: `∑_{i : Fin 7} x_i = (1 + g) / (1 - 4 g - 6 g²)`;
    (3) On `g ∈ [0, (√37 - 5)/12)`, `1 - 4 g - 6 g² > 0` and every coordinate `x_i ≥ 0`. -/
theorem routeB_thmW7_2B_A7_exact_inversion :
    (∀ g : ℝ, 1 + 2 * g ≠ 0 → 1 - 4 * g - 6 * g ^ 2 ≠ 0 →
      (∀ i : Fin 7,
        (∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) i j * x7Sol g j)
          = if i = 0 then 1 else 0) ∧
      (∑ i : Fin 7, x7Sol g i = (1 + g) / (1 - 4 * g - 6 * g ^ 2))) ∧
    (∀ g : ℝ, 0 ≤ g → g < (Real.sqrt 37 - 5) / 12 →
      0 < 1 - 4 * g - 6 * g ^ 2 ∧
      0 < 1 + 2 * g ∧
      ∀ i : Fin 7, 0 ≤ x7Sol g i) := by
  constructor
  · intro g h1 h2
    have hD : (1 + 2 * g) * (1 - 4 * g - 6 * g ^ 2) ≠ 0 := mul_ne_zero h1 h2
    set D : ℝ := (1 + 2 * g) * (1 - 4 * g - 6 * g ^ 2)
    have hx0 : x7Sol g 0 * D = 1 - 2 * g - 9 * g ^ 2 - 6 * g ^ 3 := div_mul_cancel₀ _ hD
    have hx1 : x7Sol g 1 * D = 5 * g ^ 2 + 6 * g ^ 3 := div_mul_cancel₀ _ hD
    have hx2 : x7Sol g 2 * D = g * (1 + 2 * g) := div_mul_cancel₀ _ hD
    have hx3 : x7Sol g 3 * D = g * (1 + g) := div_mul_cancel₀ _ hD
    have hx4 : x7Sol g 4 * D = g * (1 + g) := div_mul_cancel₀ _ hD
    have hx5 : x7Sol g 5 * D = g * (1 + g) := div_mul_cancel₀ _ hD
    have hx6 : x7Sol g 6 * D = g * (1 + g) := div_mul_cancel₀ _ hD
    constructor
    · intro i
      apply mul_right_cancel₀ hD
      rw [Finset.sum_mul]
      simp_rw [mul_assoc]
      fin_cases i
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 0 j * (x7Sol g j * D) = 1 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 1 j * (x7Sol g j * D) = 0 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 2 j * (x7Sol g j * D) = 0 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 3 j * (x7Sol g j * D) = 0 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 4 j * (x7Sol g j * D) = 0 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 5 j * (x7Sol g j * D) = 0 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
      · change ∑ j : Fin 7, ((1 : Matrix (Fin 7) (Fin 7) ℝ) - g • A7Mat) 6 j * (x7Sol g j * D) = 0 * D
        simp [Fin.sum_univ_seven, A7Mat, b1Axis, Matrix.one_apply, hx0, hx1, hx2, hx3, hx4, hx5, hx6, D]; ring
    · apply mul_right_cancel₀ hD
      rw [Finset.sum_mul, Fin.sum_univ_seven, hx0, hx1, hx2, hx3, hx4, hx5, hx6]
      have hR : (1 + g) / (1 - 4 * g - 6 * g ^ 2) * D = (1 + g) * (1 + 2 * g) := by
        dsimp [D]
        rw [mul_comm (1 + 2 * g), ← mul_assoc, div_mul_cancel₀ _ h2]
      rw [hR]; ring
  · intro g hg0 hglt
    have hs37_sq : (Real.sqrt 37) ^ 2 = 37 := Real.sq_sqrt (by norm_num)
    have hs37_lt : Real.sqrt 37 < 61 / 10 := by
      have : (Real.sqrt 37) ^ 2 < (61 / 10 : ℝ) ^ 2 := by rw [hs37_sq]; norm_num
      nlinarith [Real.sqrt_nonneg 37]
    have hg_ub : g < 11 / 120 := by linarith
    have hq_pos : 0 < 1 - 4 * g - 6 * g ^ 2 := by nlinarith
    have h12_pos : 0 < 1 + 2 * g := by linarith
    have hD_pos : 0 < (1 + 2 * g) * (1 - 4 * g - 6 * g ^ 2) := mul_pos h12_pos hq_pos
    refine ⟨hq_pos, h12_pos, ?_⟩
    intro i
    fin_cases i <;> simp [x7Sol]
    · exact div_nonneg (by nlinarith) (le_of_lt hD_pos)
    · exact div_nonneg (by positivity) (le_of_lt hD_pos)
    · exact div_nonneg (by nlinarith) (le_of_lt hD_pos)
    · exact div_nonneg (by nlinarith) (le_of_lt hD_pos)
    · exact div_nonneg (by nlinarith) (le_of_lt hD_pos)
    · exact div_nonneg (by nlinarith) (le_of_lt hD_pos)
    · exact div_nonneg (by nlinarith) (le_of_lt hD_pos)

/-- **Theorem 8 (Route B Wave 7, Theorem W7-2(B) Surd Threshold & Strict Benchmark Hierarchy):**
    (1) For `g ≥ 0` with `1 - 4 g - 6 g² > 0`:
        `6 g (1 + g) / (1 - 4 g - 6 g²) < 1 ↔ g < (√37 - 5)/12`;
    (2) With `g(b) = √(5/48) b` (`b > 0`): `g(b) < (√37 - 5)/12 ↔ b < (√37 - 5)/√15`;
    (3) Complete strict hierarchy beating Wave 5 (`9/56`), global Watson ceiling (`0.2131`),
        Fernández–Procacci 4D polymer (`0.2333`), and `B₁` O'Neill–BE (`5√6/48`):
        `9/56 < 0.2131 < 0.2333 < 5√6/48 < 0.2795 < (√37 - 5)/√15 < 0.2796`. -/
theorem routeB_thmW7_2B_threshold_and_hierarchy :
    (∀ g : ℝ, 0 ≤ g → 0 < 1 - 4 * g - 6 * g ^ 2 →
      (6 * g * (1 + g) / (1 - 4 * g - 6 * g ^ 2) < 1 ↔ g < (Real.sqrt 37 - 5) / 12)) ∧
    (∀ b : ℝ, 0 < b →
      (Real.sqrt (5 / 48) * b < (Real.sqrt 37 - 5) / 12 ↔
        b < (Real.sqrt 37 - 5) / Real.sqrt 15)) ∧
    ((9 / 56 : ℝ) < 2131 / 10000 ∧
     (2131 / 10000 : ℝ) < 2333 / 10000 ∧
     (2333 / 10000 : ℝ) < 5 * Real.sqrt 6 / 48 ∧
     5 * Real.sqrt 6 / 48 < 2795 / 10000 ∧
     (2795 / 10000 : ℝ) < (Real.sqrt 37 - 5) / Real.sqrt 15 ∧
     (Real.sqrt 37 - 5) / Real.sqrt 15 < 2796 / 10000) := by
  have hs37_sq : (Real.sqrt 37) ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hs37_pos : (0 : ℝ) < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hs15_sq : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs15_pos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg hq
    rw [div_lt_one hq]
    have hpoly : 6 * g * (1 + g) < 1 - 4 * g - 6 * g ^ 2 ↔ (12 * g + 5) ^ 2 < (Real.sqrt 37) ^ 2 := by
      rw [hs37_sq]
      constructor <;> intro h <;> nlinarith
    rw [hpoly]
    have h12g5 : 0 ≤ 12 * g + 5 := by linarith
    constructor
    · intro hsq
      have : 12 * g + 5 < Real.sqrt 37 := by nlinarith
      linarith
    · intro hlt
      have : 12 * g + 5 < Real.sqrt 37 := by linarith
      nlinarith
  · intro b _hb
    have hcoef : Real.sqrt (5 / 48) = Real.sqrt 15 / 12 := by
      have h1 : (5 / 48 : ℝ) = (1 / 12) ^ 2 * 15 := by norm_num
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 12)]
      ring
    rw [hcoef]
    have h1 : Real.sqrt 15 / 12 * b < (Real.sqrt 37 - 5) / 12 ↔
        Real.sqrt 15 * b < Real.sqrt 37 - 5 := by
      constructor <;> intro h <;> linarith
    rw [h1, lt_div_iff₀ hs15_pos, mul_comm]
  · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · have : (2333 / 10000 : ℝ) ^ 2 < (5 * Real.sqrt 6 / 48) ^ 2 := by
        simp only [div_pow, mul_pow, hs6_sq]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    · have : (5 * Real.sqrt 6 / 48) ^ 2 < (2795 / 10000 : ℝ) ^ 2 := by
        simp only [div_pow, mul_pow, hs6_sq]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    · rw [lt_div_iff₀ hs15_pos]
      -- Need (2795/10000) * √15 + 5 < √37. Bound √15 < 3.8730 and √37 > 6.0827!
      have hs15_lt : Real.sqrt 15 < 3873 / 1000 := by
        have : (Real.sqrt 15) ^ 2 < (3873 / 1000 : ℝ) ^ 2 := by rw [hs15_sq]; norm_num
        nlinarith [Real.sqrt_nonneg 15]
      have hs37_gt : (60827 / 10000 : ℝ) < Real.sqrt 37 := by
        have : (60827 / 10000 : ℝ) ^ 2 < (Real.sqrt 37) ^ 2 := by rw [hs37_sq]; norm_num
        nlinarith [Real.sqrt_nonneg 37]
      nlinarith
    · rw [div_lt_iff₀ hs15_pos]
      -- Need √37 - 5 < (2796/10000) * √15. Bound √37 < 6.0828 and √15 > 3.8729!
      have hs15_gt : (38729 / 10000 : ℝ) < Real.sqrt 15 := by
        have : (38729 / 10000 : ℝ) ^ 2 < (Real.sqrt 15) ^ 2 := by rw [hs15_sq]; norm_num
        nlinarith [Real.sqrt_nonneg 15]
      have hs37_lt : Real.sqrt 37 < 60828 / 10000 := by
        have : (Real.sqrt 37) ^ 2 < (60828 / 10000 : ℝ) ^ 2 := by rw [hs37_sq]; norm_num
        nlinarith [Real.sqrt_nonneg 37]
      nlinarith

/-- Time-weighted spatial & temporal Dobrushin coefficients `α_η^{sp}(g)` and `α_η^{temp}(g)`
    of Theorem W7-2(B). -/
def alphaSp (g η : ℝ) : ℝ :=
  let x := x7Sol g
  g * (4 * (x 0 + x 1 + x 2 + 2 * x 3 + 2 * Real.exp (η / 2) * x 3)
    + 2 * (Real.exp η * (x 0 + x 1 + 4 * x 3) + Real.exp (3 * η / 2) * x 2))

def alphaTemp (g η : ℝ) : ℝ :=
  let x := x7Sol g
  6 * g * (x 0 + Real.exp η * x 1 + Real.exp (η / 2) * (x 2 + 4 * x 3))

/-- **Theorem 9 (Route B Wave 7, Theorem W7-2(B) Time-Weighted Contraction & Explicit OS Gap):**
    For all `g ∈ (0, (√37 - 5)/12)` and `η ≥ 0`:
    (1) Exact `η = 0` identity `α_0^{sp}(g) = α_0^{temp}(g) = 6 g(1 + g)/(1 - 4g - 6g²) =: α₀(g) < 1`;
    (2) `α_η^{sp}(g) ≤ e^{(3/2)η} α₀(g)` and `α_η^{temp}(g) ≤ e^η α₀(g)`;
    (3) Hence for every `η ∈ [0, (2/3) log(1/α₀(g)))`, `max(α_η^{sp}(g), α_η^{temp}(g)) < 1`! -/
theorem routeB_thmW7_2B_weighted_alpha_bounds
    (g η : ℝ) (hg0 : 0 < g) (hglt : g < (Real.sqrt 37 - 5) / 12) (hη : 0 ≤ η) :
    let α0 := 6 * g * (1 + g) / (1 - 4 * g - 6 * g ^ 2)
    alphaSp g 0 = α0 ∧
    alphaTemp g 0 = α0 ∧
    0 < α0 ∧ α0 < 1 ∧
    alphaSp g η ≤ Real.exp (3 * η / 2) * α0 ∧
    alphaTemp g η ≤ Real.exp η * α0 ∧
    (η < (2 / 3 : ℝ) * Real.log (1 / α0) → max (alphaSp g η) (alphaTemp g η) < 1) := by
  intro α0
  have hinv := routeB_thmW7_2B_A7_exact_inversion.2 g (le_of_lt hg0) hglt
  rcases hinv with ⟨hq, h12, hxnn⟩
  have hsum := (routeB_thmW7_2B_A7_exact_inversion.1 g (ne_of_gt h12) (ne_of_gt hq)).2
  have hx_eq : x7Sol g 0 + x7Sol g 1 + x7Sol g 2 + 4 * x7Sol g 3 =
      (1 + g) / (1 - 4 * g - 6 * g ^ 2) := by
    have hsum' : ∑ i : Fin 7, x7Sol g i = x7Sol g 0 + x7Sol g 1 + x7Sol g 2 + 4 * x7Sol g 3 := by
      simp [Fin.sum_univ_succ, x7Sol]; ring
    linarith
  have hα0_eq : α0 = 6 * g * (x7Sol g 0 + x7Sol g 1 + x7Sol g 2 + 4 * x7Sol g 3) := by
    rw [hx_eq]; dsimp [α0]; ring
  have hα0_pos : 0 < α0 := by dsimp [α0]; positivity
  have hα0_lt1 : α0 < 1 :=
    (routeB_thmW7_2B_threshold_and_hierarchy.1 g (le_of_lt hg0) hq).mpr hglt
  have hsp0 : alphaSp g 0 = α0 := by
    unfold alphaSp; simp; linarith [hα0_eq]
  have htm0 : alphaTemp g 0 = α0 := by
    unfold alphaTemp; simp; linarith [hα0_eq]
  have he0 : 1 ≤ Real.exp (η / 2) := Real.one_le_exp (by linarith)
  have he1 : Real.exp (η / 2) ≤ Real.exp η := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp η ≤ Real.exp (3 * η / 2) := Real.exp_le_exp.mpr (by linarith)
  have hx0 : 0 ≤ x7Sol g 0 := hxnn 0
  have hx1 : 0 ≤ x7Sol g 1 := hxnn 1
  have hx2 : 0 ≤ x7Sol g 2 := hxnn 2
  have hx3 : 0 ≤ x7Sol g 3 := hxnn 3
  have hsp_ub : alphaSp g η ≤ Real.exp (3 * η / 2) * α0 := by
    rw [hα0_eq]; unfold alphaSp; dsimp only
    have h1 : 1 ≤ Real.exp (3 * η / 2) := by linarith
    have h2 : Real.exp (η / 2) ≤ Real.exp (3 * η / 2) := by linarith
    have hcore : 4 * (x7Sol g 0 + x7Sol g 1 + x7Sol g 2 + 2 * x7Sol g 3 +
          2 * Real.exp (η / 2) * x7Sol g 3) +
        2 * (Real.exp η * (x7Sol g 0 + x7Sol g 1 + 4 * x7Sol g 3) +
          Real.exp (3 * η / 2) * x7Sol g 2) ≤
        Real.exp (3 * η / 2) * (6 * (x7Sol g 0 + x7Sol g 1 + x7Sol g 2 + 4 * x7Sol g 3)) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hcore (le_of_lt hg0)
    linarith
  have htm_ub : alphaTemp g η ≤ Real.exp η * α0 := by
    rw [hα0_eq]; unfold alphaTemp; dsimp only
    have h1 : 1 ≤ Real.exp η := by linarith
    have hcore : x7Sol g 0 + Real.exp η * x7Sol g 1 + Real.exp (η / 2) * (x7Sol g 2 + 4 * x7Sol g 3) ≤
        Real.exp η * (x7Sol g 0 + x7Sol g 1 + x7Sol g 2 + 4 * x7Sol g 3) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hcore (by positivity : (0 : ℝ) ≤ 6 * g)
    linarith
  refine ⟨hsp0, htm0, hα0_pos, hα0_lt1, hsp_ub, htm_ub, ?_⟩
  intro hη_lt
  have h1 : 3 * η / 2 < Real.log (1 / α0) := by linarith
  have h2 : Real.exp (3 * η / 2) < 1 / α0 := by
    calc Real.exp (3 * η / 2) < Real.exp (Real.log (1 / α0)) := Real.exp_lt_exp.mpr h1
      _ = 1 / α0 := Real.exp_log (by positivity)
  have h3 : Real.exp (3 * η / 2) * α0 < 1 := by
    have := (lt_div_iff₀ hα0_pos).mp h2
    linarith
  have h4 : Real.exp η * α0 < 1 := by nlinarith
  exact max_lt (lt_of_le_of_lt hsp_ub h3) (lt_of_le_of_lt htm_ub h4)

/-- Exact `8 × 8` graph Laplacian `L(K_{2,2,2,2})` on the 8 radial links of `B₁(v)`. -/
def lapK2222 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i = j then 6
    else if i.1 / 2 = j.1 / 2 then 0
    else -1

/-- Exact closed-form 4D Maxwell harmonic vector on `B₁(v)` (Theorem W7-3(A)). -/
def maxwellB1Vec : Fin 8 → ℝ :=
  ![-(7 / 48), 1 / 48, 7 / 48, -(1 / 48), 0, 0, 0, 0]

/-- **Theorem 10 (Route B Wave 7, Theorem W7-3(A) Exact Closed-Form 4D Maxwell on `B₁(v)`):**
    Verifies on the 8-link star `B₁(v)` that `A = (-7/48, 1/48, 7/48, -1/48, 0, 0, 0, 0)` satisfies:
    (1) Exact gauge constraint `∑ A_i = 0`;
    (2) Exact discrete Maxwell Euler–Lagrange equation `(L(K_{2,2,2,2}) A)_i = -δ_{i,0} + δ_{i,2}`;
    (3) Exact scale-invariant Coulomb Dobrushin coefficient `α_DS^{Maxwell}(B₁) = 6 ∑ |A_i| = 2 > 1`;
    (4) Exact self-plaquette Kantorovich lower bound `6 |A_0 - A_2| = 7/4 > 1`. -/
theorem routeB_thmW7_3A_maxwell_B1_exact :
    (∑ i : Fin 8, maxwellB1Vec i = 0) ∧
    (∀ i : Fin 8,
      (∑ j : Fin 8, lapK2222 i j * maxwellB1Vec j) =
        (if i = 0 then (-1 : ℝ) else if i = 2 then 1 else 0)) ∧
    (6 * ∑ i : Fin 8, |maxwellB1Vec i| = 2) ∧
    (6 * |maxwellB1Vec 0 - maxwellB1Vec 2| = 7 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_eight, maxwellB1Vec]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_eight, lapK2222, maxwellB1Vec] <;> norm_num
  · simp [Fin.sum_univ_eight, maxwellB1Vec]; norm_num
  · simp [maxwellB1Vec]; norm_num

/-! ============================================================================
    PART II — ROUTE A WAVE 7
    (`WAVE7_SMALL_N_SEED.md` + `AUDIT_WAVE7_AD.md` §1)
    ============================================================================ -/

/-- Order-`v` Rényi cost `H_v(a; b, c, d) = v log Z(a, b, c, d) - log Z(v a, b, c, d)`. -/
def renyiCost (logZ : ℝ → ℝ → ℝ → ℝ → ℝ) (v a b c d : ℝ) : ℝ :=
  v * logZ a b c d - logZ (v * a) b c d

/-- **Theorem 11 (Route A Wave 7, Theorem 7B Eq. 7.2 — Exact 4-Axis Spatial-Drop Identity):**
    Pure 3-line algebraic identity from symmetry of `logZ` in its first two arguments. -/
theorem routeA_thm7B_spatial_drop_identity
    (logZ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsym : ∀ x y s1 s2, logZ x y s1 s2 = logZ y x s1 s2)
    (t s k s1 s2 : ℝ) (ht : t ≠ 0) (hs : s ≠ 0) :
    renyiCost logZ (s / t) t k s1 s2 =
      renyiCost logZ (k / t) t s s1 s2 - (s / t) * renyiCost logZ (k / s) s t s1 s2 := by
  unfold renyiCost
  have h1 : (s / t) * t = s := div_mul_cancel₀ s ht
  have h2 : (k / t) * t = k := div_mul_cancel₀ k ht
  have h3 : (k / s) * s = k := div_mul_cancel₀ k hs
  rw [h1, h2, h3, hsym s k s1 s2, hsym s t s1 s2, hsym k t s1 s2]
  field_simp [ht, hs]
  ring

/-- Binary Rényi cost `h_σ(z) = σ log(1 + e^{-z}) - log(1 + e^{-σ z})`. -/
def hBin (σ z : ℝ) : ℝ :=
  σ * Real.log (1 + Real.exp (-z)) - Real.log (1 + Real.exp (-(σ * z)))

/-- **Theorem 12 (Route A Wave 7, Theorem 7B Eq. 7.4 — Regime `T ≥ ρ`):**
    For any finite excited weights `w : Fin N → ℝ` with `w_j ∈ [0, 1]`, `T := ∑ w_j`, `σ > 1`,
    `λ_min > 0`, `ρ := exp(-λ_min)`: if `T ≥ ρ` (covering BOTH `ρ ≤ T ≤ 1` and `T > 1`!), then
    `σ log(1 + T) - log(1 + ∑ w_j^σ) ≥ h_σ(λ_min)`. -/
theorem routeA_thm7B_discrete_jensen_T_ge_rho
    {N : ℕ} (w : Fin N → ℝ) (σ lam_min : ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (hσ : 1 < σ) (hlam : 0 < lam_min)
    (hT_ge : Real.exp (-lam_min) ≤ ∑ j : Fin N, w j) :
    hBin σ lam_min ≤
      σ * Real.log (1 + ∑ j : Fin N, w j) - Real.log (1 + ∑ j : Fin N, (w j) ^ σ) := by
  set T : ℝ := ∑ j : Fin N, w j
  set W : ℝ := ∑ j : Fin N, (w j) ^ σ
  have hρ_pos : 0 < Real.exp (-lam_min) := Real.exp_pos _
  have hρ_le1 : Real.exp (-lam_min) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hT_pos : 0 < T := lt_of_lt_of_le hρ_pos hT_ge
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hw0 j) σ
  -- Helper: φ(t) = σ log(1 + t) - log(1 + t^σ) is monotone increasing on [0, 1]
  have hφ_mono : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
      σ * Real.log (1 + a) - Real.log (1 + a ^ σ) ≤
      σ * Real.log (1 + b) - Real.log (1 + b ^ σ) := by
    intro a b ha hab hb1
    let φ : ℝ → ℝ := fun t => σ * Real.log (1 + t) - Real.log (1 + t ^ σ)
    have hderiv : ∀ t ∈ Set.Icc a b,
        HasDerivAt φ (σ / (1 + t) - (σ * t ^ (σ - 1)) / (1 + t ^ σ)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have h1 : HasDerivAt (fun x => σ * Real.log (1 + x)) (σ / (1 + t)) t := by
        have hl : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
          have := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
          simpa using this
        have := hl.const_mul σ
        simpa [mul_div_assoc] using this
      have h2 : HasDerivAt (fun x => Real.log (1 + x ^ σ))
          ((σ * t ^ (σ - 1)) / (1 + t ^ σ)) t := by
        have hp : HasDerivAt (fun x => x ^ σ) (σ * t ^ (σ - 1)) t := by
          simpa using Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos)) (p := σ)
        have h1p : HasDerivAt (fun x => 1 + x ^ σ) (σ * t ^ (σ - 1)) t := by
          simpa using hp.const_add 1
        have hpos_den : 0 < 1 + t ^ σ := by
          have := Real.rpow_pos_of_pos ht_pos σ; linarith
        exact h1p.log (ne_of_gt hpos_den)
      exact h1.sub h2
    have hcont : ContinuousOn φ (Set.Icc a b) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc a b)) := by
      intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hd_nn : ∀ t ∈ Set.Ioo a b, 0 ≤ deriv φ t := by
      intro t ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have ht_pos : 0 < t := lt_trans ha ht.1
      have ht_le1 : t ≤ 1 := le_trans (le_of_lt ht.2) hb1
      have htp : 0 < t ^ σ := Real.rpow_pos_of_pos ht_pos σ
      have htp1 : t ^ (σ - 1) ≤ 1 := Real.rpow_le_one (le_of_lt ht_pos) ht_le1 (by linarith)
      have hpow_mul : t * t ^ (σ - 1) = t ^ σ := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos, add_sub_cancel]
      rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
      have : σ * t ^ (σ - 1) * (1 + t) = σ * (t ^ (σ - 1) + t ^ σ) := by
        nlinarith [hpow_mul]
      nlinarith
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
      intro t ht; rw [interior_Icc] at ht; exact hd_nn t ht)
    exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hhBin_eq : hBin σ lam_min =
      σ * Real.log (1 + Real.exp (-lam_min)) - Real.log (1 + (Real.exp (-lam_min)) ^ σ) := by
    unfold hBin
    rw [← Real.exp_mul]
    ring_nf
  rw [hhBin_eq]
  by_cases hT1 : T ≤ 1
  · -- Subcase 1: ρ ≤ T ≤ 1. Since 0 ≤ w_j/T ≤ 1 and σ > 1, ∑ w_j^σ ≤ T^σ.
    have hW_le : W ≤ T ^ σ := by
      have hdiv : ∑ j : Fin N, (w j / T) ^ σ ≤ ∑ j : Fin N, w j / T := by
        apply Finset.sum_le_sum
        intro j _
        have hq0 : 0 ≤ w j / T := div_nonneg (hw0 j) (le_of_lt hT_pos)
        have hq1 : w j / T ≤ 1 := by
          rw [div_le_one hT_pos]
          exact Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ j)
        exact Real.rpow_le_self_of_le_one hq0 hq1 (le_of_lt hσ)
      have hsum1 : ∑ j : Fin N, w j / T = 1 := by
        rw [← Finset.sum_div, div_self (ne_of_gt hT_pos)]
      have hfactor : ∑ j : Fin N, (w j / T) ^ σ = W / T ^ σ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Real.div_rpow (hw0 j) (le_of_lt hT_pos) σ
      rw [hfactor, hsum1] at hdiv
      rwa [div_le_one (Real.rpow_pos_of_pos hT_pos σ)] at hdiv
    have hlog_le : Real.log (1 + W) ≤ Real.log (1 + T ^ σ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hstep := hφ_mono (Real.exp (-lam_min)) T hρ_pos hT_ge hT1
    linarith
  · -- Subcase 2: T > 1. Since w_j ∈ [0, 1] and σ > 1, W ≤ T, so H_σ ≥ (σ-1) log(1+T) > h_σ(0) ≥ h_σ(λ_min).
    push_neg at hT1
    have hW_le_T : W ≤ T := by
      apply Finset.sum_le_sum
      intro j _
      exact Real.rpow_le_self_of_le_one (hw0 j) (hw1 j) (le_of_lt hσ)
    have hlogW : Real.log (1 + W) ≤ Real.log (1 + T) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog2 : Real.log 2 ≤ Real.log (1 + T) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hmono1 := hφ_mono (Real.exp (-lam_min)) 1 hρ_pos hρ_le1 (le_refl 1)
    have h1pow : (1 : ℝ) ^ σ = 1 := Real.one_rpow σ
    rw [h1pow] at hmono1
    have h1plus1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1plus1] at hmono1
    nlinarith

/-- Auxiliary function `f_σ(z) = σ z^{-d} - z^{-(d + c δ)}` of Theorem 7B Eq. (7.4). -/
def fSigma (σ c d δ z : ℝ) : ℝ :=
  σ * z ^ (-d) - z ^ (-(d + c * δ))

/-- **Theorem 13 (Route A Wave 7, Theorem 7B Eq. 7.3 — Monotonicity & Convexity of `f_σ`):**
    Under Eq. (7.3), `f_σ` is strictly decreasing and convex on `[z_min, ∞)`. -/
theorem routeA_thm7B_fsigma_derivs_and_convex
    (σ c d δ z_min : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hδ : 0 < δ) (hzmin : 0 < z_min)
    (h73_1 : (d + c * δ) * z_min ^ (-(c * δ)) < σ * d)
    (h73_2 : (d + c * δ) * (d + c * δ + 1) * z_min ^ (-(c * δ)) < σ * d * (d + 1)) :
    (∀ z : ℝ, 0 < z →
      HasDerivAt (fSigma σ c d δ)
        (z ^ (-(d + 1)) * (-σ * d + (d + c * δ) * z ^ (-(c * δ)))) z ∧
      HasDerivAt (fun t => t ^ (-(d + 1)) * (-σ * d + (d + c * δ) * t ^ (-(c * δ))))
        (z ^ (-(d + 2)) * (σ * d * (d + 1) - (d + c * δ) * (d + c * δ + 1) * z ^ (-(c * δ)))) z) ∧
    StrictAntiOn (fSigma σ c d δ) (Set.Ici z_min) ∧
    ConvexOn ℝ (Set.Ici z_min) (fSigma σ c d δ) := by
  have hd1 : ∀ z : ℝ, 0 < z →
      HasDerivAt (fSigma σ c d δ)
        (z ^ (-(d + 1)) * (-σ * d + (d + c * δ) * z ^ (-(c * δ)))) z := by
    intro z hz
    unfold fSigma
    have h1 : HasDerivAt (fun t => σ * t ^ (-d)) (σ * (-d * z ^ (-d - 1))) z :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := -d)).const_mul σ
    have h2 : HasDerivAt (fun t => t ^ (-(d + c * δ)))
        (-(d + c * δ) * z ^ (-(d + c * δ) - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := -(d + c * δ))
    convert h1.sub h2 using 1
    have he1 : -d - 1 = -(d + 1) := by ring
    have he2 : -(d + c * δ) - 1 = -(d + 1) + -(c * δ) := by ring
    rw [he1, he2, Real.rpow_add hz]
    ring
  have hd2 : ∀ z : ℝ, 0 < z →
      HasDerivAt (fun t => t ^ (-(d + 1)) * (-σ * d + (d + c * δ) * t ^ (-(c * δ))))
        (z ^ (-(d + 2)) * (σ * d * (d + 1) - (d + c * δ) * (d + c * δ + 1) * z ^ (-(c * δ)))) z := by
    intro z hz
    have h_eq : (fun t => t ^ (-(d + 1)) * (-σ * d + (d + c * δ) * t ^ (-(c * δ)))) =ᶠ[nhds z]
        (fun t => (-σ * d) * t ^ (-(d + 1)) + (d + c * δ) * t ^ (-(d + c * δ + 1))) := by
      filter_upwards [eventually_gt_nhds hz] with t ht
      have : -(d + c * δ + 1) = -(d + 1) + -(c * δ) := by ring
      rw [this, Real.rpow_add ht]; ring
    have h1 : HasDerivAt (fun t => (-σ * d) * t ^ (-(d + 1)))
        ((-σ * d) * (-(d + 1) * z ^ (-(d + 1) - 1))) z :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := -(d + 1))).const_mul (-σ * d)
    have h2 : HasDerivAt (fun t => (d + c * δ) * t ^ (-(d + c * δ + 1)))
        ((d + c * δ) * (-(d + c * δ + 1) * z ^ (-(d + c * δ + 1) - 1))) z :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz)) (p := -(d + c * δ + 1))).const_mul (d + c * δ)
    have hsum := (h1.add h2).congr_of_eventuallyEq h_eq
    convert hsum using 1
    have he1 : -(d + 1) - 1 = -(d + 2) := by ring
    have he2 : -(d + c * δ + 1) - 1 = -(d + 2) + -(c * δ) := by ring
    rw [he1, he2, Real.rpow_add hz]
    ring
  have hpow_anti : ∀ z : ℝ, z_min ≤ z → z ^ (-(c * δ)) ≤ z_min ^ (-(c * δ)) := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le hzmin hz
    rw [Real.rpow_neg (le_of_lt hz_pos), Real.rpow_neg (le_of_lt hzmin)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hzmin (c * δ))
      (Real.rpow_le_rpow (le_of_lt hzmin) hz (by positivity))
  refine ⟨fun z hz => ⟨hd1 z hz, hd2 z hz⟩, ?_, ?_⟩
  · -- StrictAntiOn on [z_min, ∞)
    apply strictAntiOn_of_deriv_neg (convex_Ici z_min)
    · exact fun z hz => (hd1 z (lt_of_lt_of_le hzmin hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz_pos : 0 < z := lt_trans hzmin hz
      rw [(hd1 z hz_pos).deriv]
      have hzp : 0 < z ^ (-(d + 1)) := Real.rpow_pos_of_pos hz_pos _
      have hle := hpow_anti z (le_of_lt hz)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ d + c * δ)
      have hbr : -σ * d + (d + c * δ) * z ^ (-(c * δ)) < 0 := by linarith
      exact mul_neg_of_pos_of_neg hzp hbr
  · -- ConvexOn on [z_min, ∞) via nonneg second derivative
    apply convexOn_of_deriv2_nonneg (convex_Ici z_min)
    · exact fun z hz => (hd1 z (lt_of_lt_of_le hzmin hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact (hd1 z (lt_trans hzmin hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz_pos : 0 < z := lt_trans hzmin hz
      have heq : deriv (fSigma σ c d δ) =ᶠ[nhds z]
          (fun t => t ^ (-(d + 1)) * (-σ * d + (d + c * δ) * t ^ (-(c * δ)))) := by
        filter_upwards [eventually_gt_nhds hz_pos] with y hy
        exact (hd1 y hy).deriv
      exact ((hd2 z hz_pos).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz_pos : 0 < z := lt_trans hzmin hz
      have heq : deriv (fSigma σ c d δ) =ᶠ[nhds z]
          (fun t => t ^ (-(d + 1)) * (-σ * d + (d + c * δ) * t ^ (-(c * δ)))) := by
        filter_upwards [eventually_gt_nhds hz_pos] with y hy
        exact (hd1 y hy).deriv
      have hd2z := (hd2 z hz_pos).congr_of_eventuallyEq heq
      rw [Function.iterate_succ_apply', Function.iterate_one, hd2z.deriv]
      have hzp : 0 < z ^ (-(d + 2)) := Real.rpow_pos_of_pos hz_pos _
      have hle := hpow_anti z (le_of_lt hz)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (d + c * δ) * (d + c * δ + 1))
      have hbr : 0 ≤ σ * d * (d + 1) - (d + c * δ) * (d + c * δ + 1) * z ^ (-(c * δ)) := by
        linarith
      exact mul_nonneg (le_of_lt hzp) hbr

/-- **Theorem 14 (Route A Wave 7, Theorem 7B Log-Linearization Step):**
    For all `σ > 1`, `T ≥ 0`, and `0 ≤ W ≤ T`:
    `(σ T - W) / (1 + T) ≤ σ log(1 + T) - log(1 + W)`. -/
theorem routeA_thm7B_log_linearization
    (σ T W : ℝ) (hσ : 1 < σ) (hT : 0 ≤ T) (hW0 : 0 ≤ W) :
    (σ * T - W) / (1 + T) ≤ σ * Real.log (1 + T) - Real.log (1 + W) := by
  have h1T : 0 < 1 + T := by linarith
  have h1W : 0 < 1 + W := by linarith
  -- Elementary bound: x / (1 + x) ≤ log(1 + x) for x ≥ 0 (since 1 / (1 + x) = 1 - x/(1+x) ≤ exp(-x/(1+x)))
  have hlog1 : T / (1 + T) ≤ Real.log (1 + T) := by
    have hle : 1 - T / (1 + T) ≤ Real.exp (-(T / (1 + T))) := by
      have := Real.add_one_le_exp (-(T / (1 + T))); linarith
    have hpos : 0 < 1 - T / (1 + T) := by
      have : 1 - T / (1 + T) = 1 / (1 + T) := by field_simp [ne_of_gt h1T]; ring
      rw [this]; positivity
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_exp] at hlog
    have heq : 1 - T / (1 + T) = (1 + T)⁻¹ := by field_simp [ne_of_gt h1T]; ring
    rw [heq, Real.log_inv] at hlog
    linarith
  -- Second bound: (T - W)/(1 + T) ≤ log((1 + T)/(1 + W))
  have hlog2 : (T - W) / (1 + T) ≤ Real.log (1 + T) - Real.log (1 + W) := by
    have hle : (1 + W) / (1 + T) ≤ Real.exp (-((T - W) / (1 + T))) := by
      have := Real.add_one_le_exp (-((T - W) / (1 + T)))
      have heq : -((T - W) / (1 + T)) + 1 = (1 + W) / (1 + T) := by
        field_simp [ne_of_gt h1T]; ring
      linarith
    have hlog := Real.log_le_log (div_pos h1W h1T) hle
    rw [Real.log_exp, Real.log_div (ne_of_gt h1W) (ne_of_gt h1T)] at hlog
    linarith
  have hmul : (σ - 1) * (T / (1 + T)) ≤ (σ - 1) * Real.log (1 + T) :=
    mul_le_mul_of_nonneg_left hlog1 (by linarith)
  have hcomb : (σ - 1) * (T / (1 + T)) + (T - W) / (1 + T) = (σ * T - W) / (1 + T) := by
    field_simp [ne_of_gt h1T]; ring
  linarith

/-- **Theorem 15 (Route A Wave 7, Theorem 7B Eq. 7.4 — Regime `T < ρ` Discrete Jensen):**
    For finite excited energies `λ : Fin N → ℝ` with `w_j = exp(-λ_j)`, `T := ∑ w_j < ρ = exp(-λ_min)`,
    `u'/s + d/c = 1`, `a'/s = u'/s - 1/c` (so `w_j^{a'/s} = w_j^{u'/s} z_j` where `z_j = exp(λ_j/c)`),
    `S := ∑ w_j^{u'/s} > 0`, and `∑ w_j^{a'/s} ≤ C`:
    (1) Branch `S ≥ C / z_min` is **impossible** (contradiction!);
    (2) Otherwise `H_σ ≥ (S / (1 + ρ)) * (S / C)^d * (σ - (S / C)^{c δ})`. -/
theorem routeA_thm7B_discrete_jensen_T_lt_rho
    {N : ℕ} (lam : Fin N → ℝ) (σ c d δ u_over_s lam_min C : ℝ)
    (hσ : 1 < σ) (hδ_eq : δ = σ - 1)
    (hc : 0 < c) (hd : 0 < d) (hlam_min : 0 < lam_min) (hC : 0 < C)
    (hrel : u_over_s + d / c = 1)
    (h73_1 : (d + c * δ) * (Real.exp (lam_min / c)) ^ (-(c * δ)) < σ * d)
    (h73_2 : (d + c * δ) * (d + c * δ + 1) * (Real.exp (lam_min / c)) ^ (-(c * δ)) < σ * d * (d + 1))
    (hT_lt : ∑ j : Fin N, Real.exp (-lam j) < Real.exp (-lam_min))
    (hS_pos : 0 < ∑ j : Fin N, (Real.exp (-lam j)) ^ u_over_s)
    (hC_ub : ∑ j : Fin N, (Real.exp (-lam j)) ^ (u_over_s - 1 / c) ≤ C) :
    let S := ∑ j : Fin N, (Real.exp (-lam j)) ^ u_over_s
    let z_min := Real.exp (lam_min / c)
    S < C / z_min ∧
    (S / (1 + Real.exp (-lam_min))) * (S / C) ^ d * (σ - (S / C) ^ (c * δ)) ≤
      σ * Real.log (1 + ∑ j : Fin N, Real.exp (-lam j))
        - Real.log (1 + ∑ j : Fin N, (Real.exp (-lam j)) ^ σ) := by
  intro S z_min
  have hδ : 0 < δ := by linarith
  have hzmin_pos : 0 < z_min := Real.exp_pos _
  -- Every mode has λ_j > λ_min, so z_j := exp(λ_j / c) > z_min
  have hlam_gt : ∀ j : Fin N, lam_min < lam j := by
    intro j
    have hle : Real.exp (-lam j) ≤ ∑ i : Fin N, Real.exp (-lam i) :=
      Finset.single_le_sum (f := fun i => Real.exp (-lam i))
        (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ j)
    have hlt : Real.exp (-lam j) < Real.exp (-lam_min) := lt_of_le_of_lt hle hT_lt
    have := Real.exp_lt_exp.mp hlt
    linarith
  let p : Fin N → ℝ := fun j => (Real.exp (-lam j)) ^ u_over_s / S
  let z : Fin N → ℝ := fun j => Real.exp (lam j / c)
  have hp_pos : ∀ j, 0 < p j := fun j => div_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) hS_pos
  have hp_sum : ∑ j : Fin N, p j = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self (ne_of_gt hS_pos)
  have hz_gt : ∀ j, z_min < z j := fun j =>
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hlam_gt j) hc)
  have hz_mean_eq : ∑ j : Fin N, p j * z j = (∑ j : Fin N, (Real.exp (-lam j)) ^ (u_over_s - 1 / c)) / S := by
    simp only [p, z, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div]
    congr 1
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  have hz_mean_le : ∑ j : Fin N, p j * z j ≤ C / S := by
    rw [hz_mean_eq]
    exact div_le_div_of_nonneg_right hC_ub (le_of_lt hS_pos)
  have hN_nonempty : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : S = 0 := by simp [S, hemp]
    linarith
  have hz_mean_gt : z_min < ∑ j : Fin N, p j * z j := by
    have hlt : ∑ j : Fin N, p j * z_min < ∑ j : Fin N, p j * z j :=
      Finset.sum_lt_sum_of_nonempty hN_nonempty fun j _ => mul_lt_mul_of_pos_left (hz_gt j) (hp_pos j)
    rw [← Finset.sum_mul, hp_sum, one_mul] at hlt
    exact hlt
  have hCS_gt : z_min < C / S := lt_of_lt_of_le hz_mean_gt hz_mean_le
  have hS_lt : S < C / z_min := by
    rw [lt_div_iff₀ hzmin_pos]
    have := (lt_div_iff₀ hS_pos).mp hCS_gt
    linarith
  refine ⟨hS_lt, ?_⟩
  -- Step 1: Log linearization
  set T : ℝ := ∑ j : Fin N, Real.exp (-lam j)
  set W : ℝ := ∑ j : Fin N, (Real.exp (-lam j)) ^ σ
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun j _ => le_of_lt (Real.exp_pos _)
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) σ
  have hlin := routeA_thm7B_log_linearization σ T W hσ hT_nonneg hW_nonneg
  -- Step 2: Identity σ T - W = S * ∑ p_j f_σ(z_j)
  have hid : σ * T - W = S * ∑ j : Fin N, p j * fSigma σ c d δ (z j) := by
    have hsub : σ * T - W = ∑ j : Fin N, (σ * Real.exp (-lam j) - (Real.exp (-lam j)) ^ σ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [p, z, fSigma]
    have hmul_cancel : S * ((Real.exp (-lam j)) ^ u_over_s / S *
        (σ * (Real.exp (lam j / c)) ^ (-d) - (Real.exp (lam j / c)) ^ (-(d + c * δ)))) =
        (Real.exp (-lam j)) ^ u_over_s *
        (σ * (Real.exp (lam j / c)) ^ (-d) - (Real.exp (lam j / c)) ^ (-(d + c * δ))) := by
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hS_pos)]
    rw [hmul_cancel, mul_sub]
    congr 1
    · rw [← mul_assoc, mul_comm ((Real.exp (-lam j)) ^ u_over_s) σ, mul_assoc]
      congr 1
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      have : -lam j * u_over_s + lam j / c * -d = -lam j * (u_over_s + d / c) := by ring
      rw [this, hrel]; ring
    · rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      have : -lam j * u_over_s + lam j / c * -(d + c * δ) = -lam j * (u_over_s + d / c + δ) := by
        field_simp [ne_of_gt hc]; ring
      rw [this, hrel, hδ_eq]; ring
  -- Step 3: Jensen + Anti-monotonicity of f_σ on [z_min, ∞)
  have hfc := routeA_thm7B_fsigma_derivs_and_convex σ c d δ z_min hc hd hδ hzmin_pos h73_1 h73_2
  have hjensen : fSigma σ c d δ (∑ j : Fin N, p j * z j) ≤ ∑ j : Fin N, p j * fSigma σ c d δ (z j) :=
    hfc.2.2.map_sum_le (fun j _ => le_of_lt (hp_pos j)) hp_sum (fun j _ => le_of_lt (hz_gt j))
  have hanti : fSigma σ c d δ (C / S) ≤ fSigma σ c d δ (∑ j : Fin N, p j * z j) :=
    hfc.2.1.antitoneOn (le_of_lt hz_mean_gt) (le_of_lt hCS_gt) hz_mean_le
  have hfs_pos : 0 ≤ fSigma σ c d δ (C / S) := by
    -- f_σ(C/S) = (S/C)^d (σ - (S/C)^{cδ}) ≥ 0 since S/C < z_min^{-1} < 1 and σ > 1
    have hCS_pos : 0 < C / S := div_pos hC hS_pos
    have hSC_lt1 : S / C < 1 := by
      have hz1 : 1 < z_min := Real.one_lt_exp_iff.mpr (div_pos hlam_min hc)
      have : C / S > 1 := lt_trans hz1 hCS_gt
      rw [div_lt_one hC]
      have := (lt_div_iff₀ hS_pos).mp this
      linarith
    have hpow_le : (S / C) ^ (c * δ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (le_of_lt hS_pos) (le_of_lt hC)) (le_of_lt hSC_lt1) (by positivity)
    have hrewrite : fSigma σ c d δ (C / S) = (S / C) ^ d * (σ - (S / C) ^ (c * δ)) := by
      unfold fSigma
      have hinv : (C / S)⁻¹ = S / C := inv_div C S
      rw [Real.rpow_neg (le_of_lt hCS_pos), Real.rpow_neg (le_of_lt hCS_pos),
        ← Real.inv_rpow (le_of_lt hCS_pos), ← Real.inv_rpow (le_of_lt hCS_pos), hinv,
        Real.rpow_add (div_pos hS_pos hC)]
      ring
    rw [hrewrite]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (le_of_lt hS_pos) (le_of_lt hC)) d) (by linarith)
  have hrewrite : fSigma σ c d δ (C / S) = (S / C) ^ d * (σ - (S / C) ^ (c * δ)) := by
    have hCS_pos : 0 < C / S := div_pos hC hS_pos
    unfold fSigma
    have hinv : (C / S)⁻¹ = S / C := inv_div C S
    rw [Real.rpow_neg (le_of_lt hCS_pos), Real.rpow_neg (le_of_lt hCS_pos),
      ← Real.inv_rpow (le_of_lt hCS_pos), ← Real.inv_rpow (le_of_lt hCS_pos), hinv,
      Real.rpow_add (div_pos hS_pos hC)]
    ring
  have hstep1 : S * fSigma σ c d δ (C / S) ≤ σ * T - W := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left (le_trans hanti hjensen) (le_of_lt hS_pos)
  have hstep2 : (S * fSigma σ c d δ (C / S)) / (1 + Real.exp (-lam_min)) ≤
      (σ * T - W) / (1 + T) := by
    calc (S * fSigma σ c d δ (C / S)) / (1 + Real.exp (-lam_min))
        ≤ (S * fSigma σ c d δ (C / S)) / (1 + T) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hS_pos) hfs_pos) (by linarith) (by linarith)
      _ ≤ (σ * T - W) / (1 + T) :=
          div_le_div_of_nonneg_right hstep1 (by linarith)
  calc (S / (1 + Real.exp (-lam_min))) * (S / C) ^ d * (σ - (S / C) ^ (c * δ))
      = (S * fSigma σ c d δ (C / S)) / (1 + Real.exp (-lam_min)) := by rw [hrewrite]; ring
    _ ≤ (σ * T - W) / (1 + T) := hstep2
    _ ≤ σ * Real.log (1 + T) - Real.log (1 + W) := hlin

/-- **Theorem 16 (Route A Wave 7, Theorem 7B Monotonicity in `S`):**
    Under the first inequality of Eq. (7.3), `S ↦ S (S/C)^d (σ - (S/C)^{cδ})` is strictly
    increasing on `(0, C/z_min]`, justifying replacing `S` by its lower bound `S_lb(ζ)`. -/
theorem routeA_thm7B_Slb_monotone_replacement
    (σ c d δ C z_min S_lb S : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hδ : 0 < δ) (hC : 0 < C) (hzmin : 0 < z_min)
    (h73_1 : (d + c * δ) * z_min ^ (-(c * δ)) < σ * d)
    (hSlb_pos : 0 < S_lb) (hSlb_le : S_lb ≤ S) (hS_ub : S ≤ C / z_min) :
    S_lb * (S_lb / C) ^ d * (σ - (S_lb / C) ^ (c * δ)) ≤
      S * (S / C) ^ d * (σ - (S / C) ^ (c * δ)) := by
  let ψ : ℝ → ℝ := fun x => x * (x / C) ^ d * (σ - (x / C) ^ (c * δ))
  have hψ_eq : ∀ x : ℝ, 0 < x →
      ψ x = C * (σ * (x / C) ^ (d + 1) - (x / C) ^ (d + c * δ + 1)) := by
    intro x hx
    dsimp [ψ]
    have hxC : 0 < x / C := div_pos hx hC
    rw [Real.rpow_add hxC, Real.rpow_one, Real.rpow_add hxC, Real.rpow_add hxC, Real.rpow_one]
    field_simp [ne_of_gt hC]
  have hderiv : ∀ x ∈ Set.Icc S_lb S,
      HasDerivAt ψ ((x / C) ^ d * (σ * (d + 1) - (d + c * δ + 1) * (x / C) ^ (c * δ))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hSlb_pos hx.1
    have hxC : 0 < x / C := div_pos hx_pos hC
    have heq : ψ =ᶠ[nhds x]
        fun t => C * (σ * (t / C) ^ (d + 1) - (t / C) ^ (d + c * δ + 1)) := by
      filter_upwards [eventually_gt_nhds hx_pos] with t ht
      exact hψ_eq t ht
    have hlin : HasDerivAt (fun t => t / C) (1 / C) x := (hasDerivAt_id x).div_const C
    have hp1 : HasDerivAt (fun t => (t / C) ^ (d + 1))
        (((d + 1) * (x / C) ^ (d + 1 - 1)) * (1 / C)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxC)) (p := d + 1)).comp x hlin
    have hp2 : HasDerivAt (fun t => (t / C) ^ (d + c * δ + 1))
        (((d + c * δ + 1) * (x / C) ^ (d + c * δ + 1 - 1)) * (1 / C)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxC)) (p := d + c * δ + 1)).comp x hlin
    have hcomb := ((hp1.const_mul σ).sub hp2).const_mul C
    have hfin := hcomb.congr_of_eventuallyEq heq
    convert hfin using 1
    have he1 : d + 1 - 1 = d := by ring
    have he2 : d + c * δ + 1 - 1 = d + c * δ := by ring
    rw [he1, he2, Real.rpow_add hxC]
    field_simp [ne_of_gt hC]
  have hmono : MonotoneOn ψ (Set.Icc S_lb S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc S_lb S)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]
      have hx_pos : 0 < x := lt_trans hSlb_pos hx.1
      have hxC_pos : 0 < x / C := div_pos hx_pos hC
      have hxC_le : x / C ≤ z_min⁻¹ := by
        rw [div_le_iff₀ hC, inv_mul_eq_div]
        exact le_trans (le_of_lt hx.2) hS_ub
      have hpow_le : (x / C) ^ (c * δ) ≤ z_min ^ (-(c * δ)) := by
        rw [Real.rpow_neg (le_of_lt hzmin), ← Real.inv_rpow (le_of_lt hzmin)]
        exact Real.rpow_le_rpow (le_of_lt hxC_pos) hxC_le (by positivity)
      -- From (d + cδ) z_min^{-cδ} < σ d and (d + 1)/d > (d + cδ + 1)/(d + cδ):
      have hbr : 0 < σ * (d + 1) - (d + c * δ + 1) * (x / C) ^ (c * δ) := by
        have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ d + c * δ)
        have h1 : (d + c * δ) * (x / C) ^ (c * δ) < σ * d := lt_of_le_of_lt hmul h73_1
        have hpow_pos : 0 < (x / C) ^ (c * δ) := Real.rpow_pos_of_pos hxC_pos _
        have h2_base : (d + c * δ + 1) * d < (d + 1) * (d + c * δ) := by nlinarith
        have h2 : (d + c * δ + 1) * (x / C) ^ (c * δ) * d <
            (d + 1) * ((d + c * δ) * (x / C) ^ (c * δ)) := by
          have := mul_lt_mul_of_pos_right h2_base hpow_pos
          linarith
        have h3 : (d + 1) * ((d + c * δ) * (x / C) ^ (c * δ)) < (d + 1) * (σ * d) :=
          mul_lt_mul_of_pos_left h1 (by linarith)
        nlinarith
      exact le_of_lt (mul_pos (Real.rpow_pos_of_pos hxC_pos d) hbr)
  exact hmono (Set.left_mem_Icc.mpr hSlb_le) (Set.right_mem_Icc.mpr hSlb_le) hSlb_le

/-- **Theorem 17 (Route A Wave 7, Multi-Clock Hölder Step-1 Lemma Eq. 7.1):**
    For any finite nonnegative weights `μ : Fin N → ℝ` and integers `2 ≤ a < k`, setting
    `U_m := ∑ μ_i^m`, proves `U_a^{k - a + 1} ≤ U_{a - 1}^{k - a} U_k` and Eq. (7.1). -/
theorem routeA_thm7A_holder_step1_bound
    {N : ℕ} (μ : Fin N → ℝ) (a k : ℕ) (u_am1 : ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (ha : 2 ≤ a) (hak : a < k)
    (hu_pos : 0 < u_am1) (hUam1 : ∑ i : Fin N, (μ i) ^ (a - 1) ≤ u_am1) :
    let Ua := ∑ i : Fin N, (μ i) ^ a
    let Uam1 := ∑ i : Fin N, (μ i) ^ (a - 1)
    let Uk := ∑ i : Fin N, (μ i) ^ k
    Ua ^ (k - a + 1) ≤ Uam1 ^ (k - a) * Uk ∧
    ((k : ℝ) / a) * Real.log (1 + Ua) - Real.log (1 + Uk) ≤
      ((k : ℝ) / a) * Real.log (1 + Ua) - Real.log (1 + Ua * (Ua / u_am1) ^ (k - a)) := by
  intro Ua Uam1 Uk
  have hUa_nn : 0 ≤ Ua := Finset.sum_nonneg fun i _ => pow_nonneg (hμ i) a
  have hUam1_nn : 0 ≤ Uam1 := Finset.sum_nonneg fun i _ => pow_nonneg (hμ i) (a - 1)
  have hUk_nn : 0 ≤ Uk := Finset.sum_nonneg fun i _ => pow_nonneg (hμ i) k
  have hpow : Ua ^ (k - a + 1) ≤ Uam1 ^ (k - a) * Uk := by
    by_cases h0 : Uam1 = 0
    · have hμ0 : ∀ i, μ i = 0 := by
        intro i
        have hle : (μ i) ^ (a - 1) ≤ Uam1 :=
          Finset.single_le_sum (fun j _ => pow_nonneg (hμ j) (a - 1)) (Finset.mem_univ i)
        have hpi0 : (μ i) ^ (a - 1) = 0 := le_antisymm (h0 ▸ hle) (pow_nonneg (hμ i) (a - 1))
        exact eq_zero_of_pow_eq_zero hpi0
      have hUa0 : Ua = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hμ0 i, zero_pow (by omega)]
      rw [hUa0, zero_pow (by omega)]
      exact mul_nonneg (pow_nonneg hUam1_nn _) hUk_nn
    · have hUam1_pos : 0 < Uam1 := lt_of_le_of_ne hUam1_nn (Ne.symm h0)
      let p : Fin N → ℝ := fun i => (μ i) ^ (a - 1) / Uam1
      have hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ p i :=
        fun i _ => div_nonneg (pow_nonneg (hμ i) (a - 1)) (le_of_lt hUam1_pos)
      have hp_sum : ∑ i : Fin N, p i = 1 := by
        simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt hUam1_pos)
      have hj_raw := (convexOn_rpow (p := ((k - a + 1 : ℕ) : ℝ))
          (by exact_mod_cast (by omega : 1 ≤ k - a + 1))).map_sum_le hp_nn hp_sum (fun i _ => hμ i)
      simp only [smul_eq_mul, Real.rpow_natCast] at hj_raw
      have hj : (∑ i : Fin N, p i * μ i) ^ (k - a + 1) ≤
          ∑ i : Fin N, p i * (μ i) ^ (k - a + 1) := hj_raw
      have hL : ∑ i : Fin N, p i * μ i = Ua / Uam1 := by
        simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hR : ∑ i : Fin N, p i * (μ i) ^ (k - a + 1) = Uk / Uam1 := by
        simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_add]
        congr 1; omega
      rw [hL, hR, div_pow] at hj
      have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg (le_of_lt hUam1_pos) (k - a + 1))
      have hcancelL : Uam1 ^ (k - a + 1) * (Ua ^ (k - a + 1) / Uam1 ^ (k - a + 1)) =
          Ua ^ (k - a + 1) :=
        mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hUam1_pos))
      have hcancelR : Uam1 ^ (k - a + 1) * (Uk / Uam1) = Uam1 ^ (k - a) * Uk := by
        rw [pow_succ]; field_simp [ne_of_gt hUam1_pos]
      linarith
  refine ⟨hpow, ?_⟩
  have hUk_ge : Ua * (Ua / u_am1) ^ (k - a) ≤ Uk := by
    have h1 : Ua ^ (k - a + 1) ≤ u_am1 ^ (k - a) * Uk :=
      le_trans hpow (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hUam1_nn hUam1 _) hUk_nn)
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hu_pos (k - a))]
    have : Ua * Ua ^ (k - a) = Ua ^ (k - a + 1) := by rw [pow_succ]; ring
    linarith
  have hlog : Real.log (1 + Ua * (Ua / u_am1) ^ (k - a)) ≤ Real.log (1 + Uk) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

/-- Objective function `g(x) = (k/a) log(1 + x) - log(1 + x (x / u_{a-1})^{k - a})` of Eq. (7.1). -/
def holderObj (a k : ℕ) (u_am1 x : ℝ) : ℝ :=
  ((k : ℝ) / a) * Real.log (1 + x) - Real.log (1 + x * (x / u_am1) ^ (k - a))

/-- **Theorem 18 (Route A Wave 7 + Red-Team Patch, Necessary & Sufficient Monotonicity for Eq. 7.1):**
    For integers `2 ≤ a < k` and `u_a, u_{a-1} > 0`, with `p := k - a + 1`:
    (1) Exact derivative `g'(x) = (k/a - (x/u_{a-1})^{k-a} (p + x (p - k/a))) / ((1 + x)(1 + x(x/u_{a-1})^{k-a}))`;
    (2) Red-Team's exact patched condition `(u_a/u_{a-1})^{k-a} (p + u_a (p - k/a)) ≤ k/a`
        holds iff `g'(u_a) ≥ 0`, and implies `∀ x ∈ [0, u_a], g(x) ≤ g(u_a)`. -/
theorem routeA_thm7A_holder_patched_monotonicity
    (a k : ℕ) (u_a u_am1 : ℝ)
    (ha : 2 ≤ a) (hak : a < k) (hua : 0 < u_a) (huam1 : 0 < u_am1) :
    let p : ℝ := (k - a + 1 : ℕ)
    let r_ka : ℝ := (k : ℝ) / a
    (∀ x : ℝ, 0 ≤ x →
      HasDerivAt (holderObj a k u_am1)
        ((r_ka - (x / u_am1) ^ (k - a) * (p + x * (p - r_ka))) /
          ((1 + x) * (1 + x * (x / u_am1) ^ (k - a)))) x) ∧
    ((u_a / u_am1) ^ (k - a) * (p + u_a * (p - r_ka)) ≤ r_ka →
      ∀ x : ℝ, 0 ≤ x → x ≤ u_a → holderObj a k u_am1 x ≤ holderObj a k u_am1 u_a) := by
  intro p r_ka
  have ha_pos : (0 : ℝ) < a := by positivity
  have hp_eq : p = (k : ℝ) - (a : ℝ) + 1 := by
    dsimp [p]
    rw [Nat.cast_add, Nat.cast_sub (le_of_lt hak)]; norm_num
  have hp_gt : r_ka < p := by
    rw [hp_eq]; dsimp [r_ka]
    rw [div_lt_iff₀ ha_pos]
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hak' : (a : ℝ) < k := by exact_mod_cast hak
    nlinarith
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (holderObj a k u_am1)
        ((r_ka - (x / u_am1) ^ (k - a) * (p + x * (p - r_ka))) /
          ((1 + x) * (1 + x * (x / u_am1) ^ (k - a)))) x := by
    intro x hx
    unfold holderObj
    have h1x : 0 < 1 + x := by linarith
    have hden2 : 0 < 1 + x * (x / u_am1) ^ (k - a) := by positivity
    have hd1 : HasDerivAt (fun t => r_ka * Real.log (1 + t)) (r_ka / (1 + x)) x := by
      have hl : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log (ne_of_gt h1x)
      simpa [mul_div_assoc] using hl.const_mul r_ka
    have hd_pow : HasDerivAt (fun t => t * (t / u_am1) ^ (k - a))
        (p * (x / u_am1) ^ (k - a)) x := by
      have heq : (fun t => t * (t / u_am1) ^ (k - a)) =
          (fun t => (1 / u_am1 ^ (k - a)) * t ^ (k - a + 1)) := by
        ext t; rw [div_pow, pow_succ]; ring
      rw [heq]
      have hp' := (hasDerivAt_pow (k - a + 1) x).const_mul (1 / u_am1 ^ (k - a))
      convert hp' using 1
      have : k - a + 1 - 1 = k - a := by omega
      rw [this, div_pow]
      dsimp [p]; ring
    have hd2 : HasDerivAt (fun t => Real.log (1 + t * (t / u_am1) ^ (k - a)))
        ((p * (x / u_am1) ^ (k - a)) / (1 + x * (x / u_am1) ^ (k - a))) x := by
      have h1p : HasDerivAt (fun t => 1 + t * (t / u_am1) ^ (k - a))
          (p * (x / u_am1) ^ (k - a)) x := by
        simpa using hd_pow.const_add 1
      exact h1p.log (ne_of_gt hden2)
    convert hd1.sub hd2 using 1
    field_simp [ne_of_gt h1x, ne_of_gt hden2]
    ring
  refine ⟨hderiv, ?_⟩
  intro hcond x hx0 hxu
  have hmono : MonotoneOn (holderObj a k u_am1) (Set.Icc 0 u_a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u_a)
    · exact fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (le_of_lt ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (le_of_lt ht.1)).deriv]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have ht_le : t ≤ u_a := le_of_lt ht.2
      have hden_pos : 0 < (1 + t) * (1 + t * (t / u_am1) ^ (k - a)) := by positivity
      apply div_nonneg _ (le_of_lt hden_pos)
      have hpow_le : (t / u_am1) ^ (k - a) ≤ (u_a / u_am1) ^ (k - a) :=
        pow_le_pow_left₀ (div_nonneg ht0 (le_of_lt huam1))
          (div_le_div_of_nonneg_right ht_le (le_of_lt huam1)) _
      have hp_pos : 0 < p := by dsimp [p]; positivity
      have hbr_nn : 0 ≤ p + t * (p - r_ka) := by nlinarith
      have hbr_le : p + t * (p - r_ka) ≤ p + u_a * (p - r_ka) := by nlinarith
      have hprod_le : (t / u_am1) ^ (k - a) * (p + t * (p - r_ka)) ≤
          (u_a / u_am1) ^ (k - a) * (p + u_a * (p - r_ka)) :=
        mul_le_mul hpow_le hbr_le hbr_nn (pow_nonneg (div_nonneg (le_of_lt hua) (le_of_lt huam1)) _)
      linarith
  exact hmono ⟨hx0, hxu⟩ ⟨le_of_lt hua, le_refl u_a⟩ hxu

/-- **Theorem 19 (Route A Wave 7, Formal Red-Team Counterexample to Unpatched Line 56):**
    At `(a = 2, k = 3, u_a = 9/10, u_1 = 180/149)`, Agent 1's unpatched condition
    `(k - a + 1)(u_a / u_1)^{k - a} = 149/100 < 3/2 = k/a` HOLDS, yet `g'(9/10) < -1/10 < 0`
    and `g(8/10) > g(9/10)` strictly! -/
theorem routeA_thm7A_holder_redteam_counterexample :
    let u_a : ℝ := 9 / 10
    let u_1 : ℝ := 180 / 149
    ((3 - 2 + 1 : ℕ) : ℝ) * (u_a / u_1) ^ (3 - 2) < (3 : ℝ) / 2 ∧
    deriv (holderObj 2 3 u_1) u_a < -(1 / 10 : ℝ) ∧
    holderObj 2 3 u_1 u_a < holderObj 2 3 u_1 (8 / 10) := by
  intro u_a u_1
  have hu_a_pos : (0 : ℝ) < u_a := by norm_num [u_a]
  have hu_1_pos : (0 : ℝ) < u_1 := by norm_num [u_1]
  have hd := (routeA_thm7A_holder_patched_monotonicity 2 3 u_a u_1 (by omega) (by omega) hu_a_pos hu_1_pos).1
  refine ⟨?_, ?_, ?_⟩
  · dsimp [u_a, u_1]; norm_num
  · rw [(hd u_a (le_of_lt hu_a_pos)).deriv]
    dsimp [u_a, u_1]; norm_num
  · -- Show holderObj 2 3 u_1 is strictly decreasing on [8/10, 9/10] since deriv < 0 on [8/10, 9/10]!
    have hanti : StrictAntiOn (holderObj 2 3 u_1) (Set.Icc (8 / 10 : ℝ) u_a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc (8 / 10 : ℝ) u_a)
      · exact fun t ht => (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t (by linarith [ht.1])).deriv]
        have ht1 : (8 / 10 : ℝ) < t := ht.1
        have ht0 : 0 < t := by linarith
        apply div_neg_of_neg_of_pos _ (by positivity)
        dsimp [u_1]
        -- Numerator is 3/2 - (149/180) t (2 + t/2): at t = 8/10 it is 3/2 - (149/180)(0.8)(2.4) = -0.0893 < 0!
        norm_num
        nlinarith
    exact hanti ⟨le_refl _, by dsimp [u_a]; norm_num⟩
      ⟨by dsimp [u_a]; norm_num, le_refl _⟩ (by dsimp [u_a]; norm_num)

/-! ============================================================================
    PART III — ROUTE D WAVE 7
    (`WAVE7_ONESHOT_LUV.md` + `AUDIT_WAVE7_AD.md` §2)
    ============================================================================ -/

/-- Complex phase `e^{i p}`. -/
def eI (p : ℝ) : ℂ := Complex.exp (Complex.I * (p : ℂ))

/-- Forward difference symbol `v(p) = e^{i p} - 1`. -/
def vC (p : ℝ) : ℂ := eI p - 1

/-- Half-angle squared cosine `c(p) = cos²(p/2)`. -/
def cHalf (p : ℝ) : ℝ := (Real.cos (p / 2)) ^ 2

/-- Half-angle squared sine `s(p) = sin²(p/2)`. -/
def sHalf (p : ℝ) : ℝ := (Real.sin (p / 2)) ^ 2

/-- **Theorem 20 (Route D Wave 7, Complex Trigonometric Building Blocks for Lemma W7-1):**
    (1) `vC(2p) = (1 + e^{ip}) vC(p)`;
    (2) `-(1/4)(1 - e^{-ip}) vC(p) = sin²(p/2)` (the exact Red-Team-fixed `-1/4` identity!);
    (3) `e^{i(p + 2π n)} = e^{ip}` for all `n : ℤ`;
    (4) `e^{iπ} = -1`, `vC(2π n) = 0`, `cHalf π = 0`, `cHalf 0 = 1`. -/
theorem complex_trig_sym_identities :
    (∀ p : ℝ, vC (2 * p) = (1 + eI p) * vC p) ∧
    (∀ p : ℝ, (-(1 / 4 : ℂ)) * (1 - eI (-p)) * vC p = (sHalf p : ℂ)) ∧
    (∀ (p : ℝ) (n : ℤ), eI (p + 2 * Real.pi * (n : ℝ)) = eI p) ∧
    (eI Real.pi = -1 ∧ ∀ n : ℤ, vC (2 * Real.pi * (n : ℝ)) = 0) ∧
    (cHalf Real.pi = 0 ∧ cHalf 0 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    unfold vC eI
    have h2 : Complex.I * ((2 * p : ℝ) : ℂ) = Complex.I * (p : ℂ) + Complex.I * (p : ℂ) := by
      push_cast; ring
    rw [h2, Complex.exp_add]
    ring
  · intro p
    unfold vC eI sHalf
    have hneg : Complex.I * ((-p : ℝ) : ℂ) = -(Complex.I * (p : ℂ)) := by push_cast; ring
    have hmul : Complex.exp (-(Complex.I * (p : ℂ))) * Complex.exp (Complex.I * (p : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hsum : Complex.exp (Complex.I * (p : ℂ)) + Complex.exp (-(Complex.I * (p : ℂ))) =
        2 * (Real.cos p : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.I * (p : ℂ) = (p : ℂ) * Complex.I := by ring
      have h2 : -((p : ℂ) * Complex.I) = -(p : ℂ) * Complex.I := by ring
      rw [h1, h2]; ring
    have htrig : (Real.sin (p / 2)) ^ 2 = (1 - Real.cos p) / 2 := by
      have h := Real.cos_two_mul (p / 2)
      have h2 : 2 * (p / 2) = p := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (p / 2)
      linarith
    rw [hneg, htrig, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (1 / 4 : ℂ) * hmul - (1 / 4 : ℂ) * hsum
  · intro p n
    unfold eI
    have h1 : Complex.I * ((p + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
        Complex.I * (p : ℂ) + (n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · constructor
    · unfold eI; rw [mul_comm]; exact Complex.exp_pi_mul_I
    · intro n
      unfold vC eI
      have h1 : Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
          (n : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I, sub_self]
  · unfold cHalf
    constructor
    · rw [Real.cos_pi_div_two]; norm_num
    · simp

/-- `D = 3` (`sym9`) real row-stochastic Markov matrix `M̃_3(p)`. -/
def Mt3 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν =>
    if μ = ν then
      ∏ α ∈ Finset.univ.erase μ, cHalf (p α)
    else
      (1 / 2 : ℝ) * sHalf (p ν) * (1 + ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α))

/-- `D = 3` (`sym9`) complex Fourier symbol `M_sym9(p)`. -/
def M3 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun μ ν =>
    if μ = ν then
      ((∏ α ∈ Finset.univ.erase μ, cHalf (p α) : ℝ) : ℂ) * (1 + eI (p μ))
    else
      (-(1 / 4 : ℂ)) * (1 - eI (-p ν)) * vC (2 * p μ) *
        (((1 / 2 : ℝ) * (1 + ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α)) : ℝ) : ℂ)

/-- **Theorem 21 (Route D Wave 7, Lemma W7-1 in `D = 3` — `sym9` Markov Factorization):**
    Identically for ALL `p : Fin 3 → ℝ`:
    (1) Exact Markov factorization `M3(p) D(p) = D(2p) Mt3(p)`;
    (2) Entrywise nonnegativity `0 ≤ Mt3(p)_{μν}`;
    (3) Exact row-stochasticity `∑_ν Mt3(p)_{μν} = 1`;
    (4) Exact gauge covariance `M3(p) v(p) = v(2p)`. -/
theorem routeD_lemW7_1_sym9_markov_factorization (p : Fin 3 → ℝ) :
    (M3 p * Matrix.diagonal (fun α => vC (p α)) =
      Matrix.diagonal (fun α => vC (2 * p α)) * (Mt3 p).map Complex.ofReal) ∧
    (∀ μ ν : Fin 3, 0 ≤ Mt3 p μ ν) ∧
    (∀ μ : Fin 3, ∑ ν : Fin 3, Mt3 p μ ν = 1) ∧
    (∀ μ : Fin 3, ∑ ν : Fin 3, M3 p μ ν * vC (p ν) = vC (2 * p μ)) := by
  have hv2 := complex_trig_sym_identities.1
  have hnq := complex_trig_sym_identities.2.1
  have hfac : M3 p * Matrix.diagonal (fun α => vC (p α)) =
      Matrix.diagonal (fun α => vC (2 * p α)) * (Mt3 p).map Complex.ofReal := by
    ext μ ν
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases h : μ = ν
    · subst h
      simp only [M3, Mt3, Matrix.of_apply, ↓reduceIte]
      rw [hv2 (p μ)]
      ring
    · simp only [M3, Mt3, Matrix.of_apply, h, ↓reduceIte]
      have hstep : (-(1 / 4 : ℂ)) * (1 - eI (-p ν)) * vC (2 * p μ) *
          (((1 / 2 : ℝ) * (1 + ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α)) : ℝ) : ℂ) *
          vC (p ν) =
          vC (2 * p μ) * (((-(1 / 4 : ℂ)) * (1 - eI (-p ν)) * vC (p ν)) *
          (((1 / 2 : ℝ) * (1 + ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α)) : ℝ) : ℂ)) := by
        ring
      rw [hstep, hnq (p ν)]
      push_cast; ring
  have hnn : ∀ μ ν : Fin 3, 0 ≤ Mt3 p μ ν := by
    intro μ ν
    simp only [Mt3, Matrix.of_apply]
    split_ifs
    · exact Finset.prod_nonneg fun α _ => sq_nonneg _
    · have hs : 0 ≤ sHalf (p ν) := sq_nonneg _
      have hp : 0 ≤ ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α) :=
        Finset.prod_nonneg fun α _ => sq_nonneg _
      nlinarith
  have hrow : ∀ μ : Fin 3, ∑ ν : Fin 3, Mt3 p μ ν = 1 := by
    intro μ
    have hc0 : cHalf (p 0) = 1 - sHalf (p 0) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 0 / 2)]
    have hc1 : cHalf (p 1) = 1 - sHalf (p 1) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 1 / 2)]
    have hc2 : cHalf (p 2) = 1 - sHalf (p 2) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 2 / 2)]
    have hE0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have hE1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have hE2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    have h02' : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    have h12' : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
    have h21' : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
    fin_cases μ <;>
      simp [Fin.sum_univ_three, Mt3, hE0, hE1, hE2, h02', h12', h21', hc0, hc1, hc2] <;>
      ring
  have hgc : ∀ μ : Fin 3, ∑ ν : Fin 3, M3 p μ ν * vC (p ν) = vC (2 * p μ) := by
    intro μ
    have hent : ∀ ν, M3 p μ ν * vC (p ν) = vC (2 * p μ) * (Mt3 p μ ν : ℂ) := by
      intro ν
      have h := congr_fun (congr_fun hfac μ) ν
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply] using h
    simp_rw [hent, ← Finset.mul_sum]
    have hsumC : ∑ ν : Fin 3, (Mt3 p μ ν : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hrow μ, Complex.ofReal_one]
    rw [hsumC, mul_one]
  exact ⟨hfac, hnn, hrow, hgc⟩

/-- **Theorem 22 (Route D Wave 7, Lemma W7-1 `D = 3` Corner Vanishing & Lower-Block-Triangularity):**
    (1) At ALL 7 nonzero corners `σ : Fin 3 → Bool` (`∃ i, σ i = true`), `M3(π σ) = 0`;
    (2) Exact lower-block-triangular sub-representation: for any `w ⊥ v(2p)`,
        `∑ μ, w μ * (∑ ν, M3 p μ ν * vC (p ν)) = 0` (`P_⊥(2p) M3(p) v(p) = 0`). -/
theorem routeD_lemW7_1_sym9_corners_and_lower_triangular :
    (∀ σ : Fin 3 → Bool, (∃ i : Fin 3, σ i = true) →
      M3 (fun i => if σ i then Real.pi else 0) = 0) ∧
    (∀ (p : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      (∑ μ : Fin 3, w μ * vC (2 * p μ) = 0) →
      ∑ μ : Fin 3, w μ * (∑ ν : Fin 3, M3 p μ ν * vC (p ν)) = 0) := by
  have heIpi := complex_trig_sym_identities.2.2.2.1.1
  have hv2pi := complex_trig_sym_identities.2.2.2.1.2
  have hcpi := complex_trig_sym_identities.2.2.2.2.1
  constructor
  · intro σ ⟨i0, hi0⟩
    ext μ ν
    simp only [M3, Matrix.of_apply, Matrix.zero_apply]
    by_cases h : μ = ν
    · subst h
      simp only [↓reduceIte]
      by_cases hμ : σ μ = true
      · simp only [hμ, ↓reduceIte, heIpi]; ring
      · have hi_ne : i0 ≠ μ := by intro heq; subst heq; exact hμ hi0
        have hmem : i0 ∈ Finset.univ.erase μ := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i0⟩
        have hprod0 : ∏ α ∈ Finset.univ.erase μ, cHalf (if σ α then Real.pi else 0) = 0 :=
          Finset.prod_eq_zero hmem (by simp [hi0, hcpi])
        rw [hprod0]; simp
    · simp only [h, ↓reduceIte]
      have hv0 : vC (2 * if σ μ then Real.pi else 0) = 0 := by
        cases σ μ
        · simpa using hv2pi 0
        · simpa using hv2pi 1
      rw [hv0]; ring
  · intro p w hw
    have hgc := (routeD_lemW7_1_sym9_markov_factorization p).2.2.2
    simp_rw [hgc]
    exact hw

/-- `D = 4` (`sym27`) off-diagonal spectator weight `w_rest(r1, r2) = c1 c2 + (1/2)(c1 s2 + s1 c2) + (1/3) s1 s2`. -/
def wRest4 (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  let S := (Finset.univ.erase μ).erase ν
  (∏ α ∈ S, cHalf (p α))
    + (1 / 2 : ℝ) * (∑ α ∈ S, sHalf (p α) * ∏ β ∈ S.erase α, cHalf (p β))
    + (1 / 3 : ℝ) * (∏ α ∈ S, sHalf (p α))

/-- `D = 4` (`sym27`) real row-stochastic Markov matrix `M̃_4(p)`. -/
def Mt4 (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    if μ = ν then ∏ α ∈ Finset.univ.erase μ, cHalf (p α)
    else sHalf (p ν) * wRest4 p μ ν

/-- `D = 4` (`sym27`) complex Fourier symbol `M_sym27(p)` with Red-Team's FIXED `-1/4` sign! -/
def M4 (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν =>
    if μ = ν then
      ((∏ α ∈ Finset.univ.erase μ, cHalf (p α) : ℝ) : ℂ) * (1 + eI (p μ))
    else
      (-(1 / 4 : ℂ)) * (1 - eI (-p ν)) * vC (2 * p μ) * (wRest4 p μ ν : ℂ)

/-- Unpatched `D = 4` symbol with Agent 4's buggy `+1/4` off-diagonal sign (line 420). -/
def M4Buggy (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν =>
    if μ = ν then
      ((∏ α ∈ Finset.univ.erase μ, cHalf (p α) : ℝ) : ℂ) * (1 + eI (p μ))
    else
      (1 / 4 : ℂ) * (1 - eI (-p ν)) * vC (2 * p μ) * (wRest4 p μ ν : ℂ)

/-- Helper expanding `wRest4 p μ ν` explicitly on the 2-element complementary pair `{r1, r2}`. -/
private lemma wRest4_eq_pair (p : Fin 4 → ℝ) (μ ν r1 r2 : Fin 4)
    (hS : (Finset.univ.erase μ).erase ν = {r1, r2}) (hr : r1 ≠ r2) :
    wRest4 p μ ν = cHalf (p r1) * cHalf (p r2)
      + (1 / 2 : ℝ) * (sHalf (p r1) * cHalf (p r2) + sHalf (p r2) * cHalf (p r1))
      + (1 / 3 : ℝ) * (sHalf (p r1) * sHalf (p r2)) := by
  unfold wRest4
  dsimp only
  rw [hS]
  have h1 : ({r1, r2} : Finset (Fin 4)).erase r1 = {r2} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact absurd rfl hx
      · rfl
    · rintro rfl; exact ⟨hr.symm, Or.inr rfl⟩
  have h2 : ({r1, r2} : Finset (Fin 4)).erase r2 = {r1} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl; exact ⟨hr, Or.inl rfl⟩
  rw [Finset.prod_pair hr, Finset.sum_pair hr, h1, h2, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_pair hr]

/-- **Theorem 23 (Route D Wave 7, Lemma W7-1 in `D = 4` — `sym27` Markov Factorization):**
    With Red-Team's fixed `-1/4` sign, identically for ALL `p : Fin 4 → ℝ`:
    (1) Exact Markov factorization `M4(p) D(p) = D(2p) Mt4(p)`;
    (2) Entrywise nonnegativity `0 ≤ Mt4(p)_{μν}`;
    (3) Exact row-stochasticity `∑_ν Mt4(p)_{μν} = 1`;
    (4) Exact gauge covariance `M4(p) v(p) = v(2p)`. -/
theorem routeD_lemW7_1_sym27_markov_factorization (p : Fin 4 → ℝ) :
    (M4 p * Matrix.diagonal (fun α => vC (p α)) =
      Matrix.diagonal (fun α => vC (2 * p α)) * (Mt4 p).map Complex.ofReal) ∧
    (∀ μ ν : Fin 4, 0 ≤ Mt4 p μ ν) ∧
    (∀ μ : Fin 4, ∑ ν : Fin 4, Mt4 p μ ν = 1) ∧
    (∀ μ : Fin 4, ∑ ν : Fin 4, M4 p μ ν * vC (p ν) = vC (2 * p μ)) := by
  have hv2 := complex_trig_sym_identities.1
  have hnq := complex_trig_sym_identities.2.1
  have hfac : M4 p * Matrix.diagonal (fun α => vC (p α)) =
      Matrix.diagonal (fun α => vC (2 * p α)) * (Mt4 p).map Complex.ofReal := by
    ext μ ν
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases h : μ = ν
    · subst h
      simp only [M4, Mt4, Matrix.of_apply, ↓reduceIte]
      rw [hv2 (p μ)]; ring
    · simp only [M4, Mt4, Matrix.of_apply, h, ↓reduceIte]
      have hstep : (-(1 / 4 : ℂ)) * (1 - eI (-p ν)) * vC (2 * p μ) * (wRest4 p μ ν : ℂ) * vC (p ν) =
          vC (2 * p μ) * (((-(1 / 4 : ℂ)) * (1 - eI (-p ν)) * vC (p ν)) * (wRest4 p μ ν : ℂ)) := by
        ring
      rw [hstep, hnq (p ν)]
      push_cast; ring
  have hnn : ∀ μ ν : Fin 4, 0 ≤ Mt4 p μ ν := by
    intro μ ν
    simp only [Mt4, Matrix.of_apply]
    split_ifs
    · exact Finset.prod_nonneg fun α _ => sq_nonneg _
    · apply mul_nonneg (sq_nonneg _)
      unfold wRest4
      have h1 : 0 ≤ ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α) :=
        Finset.prod_nonneg fun α _ => sq_nonneg _
      have h2 : 0 ≤ ∑ α ∈ (Finset.univ.erase μ).erase ν,
          sHalf (p α) * ∏ β ∈ ((Finset.univ.erase μ).erase ν).erase α, cHalf (p β) :=
        Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _)
          (Finset.prod_nonneg fun β _ => sq_nonneg _)
      have h3 : 0 ≤ ∏ α ∈ (Finset.univ.erase μ).erase ν, sHalf (p α) :=
        Finset.prod_nonneg fun α _ => sq_nonneg _
      linarith
  have hrow : ∀ μ : Fin 4, ∑ ν : Fin 4, Mt4 p μ ν = 1 := by
    intro μ
    have hc0 : cHalf (p 0) = 1 - sHalf (p 0) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 0 / 2)]
    have hc1 : cHalf (p 1) = 1 - sHalf (p 1) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 1 / 2)]
    have hc2 : cHalf (p 2) = 1 - sHalf (p 2) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 2 / 2)]
    have hc3 : cHalf (p 3) = 1 - sHalf (p 3) := by
      unfold cHalf sHalf; linarith [Real.cos_sq_add_sin_sq (p 3 / 2)]
    have hE0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    have hE1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    have hE2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have hE3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    fin_cases μ
    · change ∑ ν : Fin 4, Mt4 p 0 ν = 1
      simp only [Fin.sum_univ_four, Mt4, Matrix.of_apply, ↓reduceIte,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        hE0]
      rw [wRest4_eq_pair p 0 1 2 3 (by decide) (by decide),
        wRest4_eq_pair p 0 2 1 3 (by decide) (by decide),
        wRest4_eq_pair p 0 3 1 2 (by decide) (by decide)]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.prod_singleton, hc1, hc2, hc3]
      ring
    · change ∑ ν : Fin 4, Mt4 p 1 ν = 1
      simp only [Fin.sum_univ_four, Mt4, Matrix.of_apply, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
        hE1]
      rw [wRest4_eq_pair p 1 0 2 3 (by decide) (by decide),
        wRest4_eq_pair p 1 2 0 3 (by decide) (by decide),
        wRest4_eq_pair p 1 3 0 2 (by decide) (by decide)]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.prod_singleton, hc0, hc2, hc3]
      ring
    · change ∑ ν : Fin 4, Mt4 p 2 ν = 1
      simp only [Fin.sum_univ_four, Mt4, Matrix.of_apply, ↓reduceIte,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        hE2]
      rw [wRest4_eq_pair p 2 0 1 3 (by decide) (by decide),
        wRest4_eq_pair p 2 1 0 3 (by decide) (by decide),
        wRest4_eq_pair p 2 3 0 1 (by decide) (by decide)]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.prod_singleton, hc0, hc1, hc3]
      ring
    · change ∑ ν : Fin 4, Mt4 p 3 ν = 1
      simp only [Fin.sum_univ_four, Mt4, Matrix.of_apply, ↓reduceIte,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
        hE3]
      rw [wRest4_eq_pair p 3 0 1 2 (by decide) (by decide),
        wRest4_eq_pair p 3 1 0 2 (by decide) (by decide),
        wRest4_eq_pair p 3 2 0 1 (by decide) (by decide)]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.prod_singleton, hc0, hc1, hc2]
      ring
  have hgc : ∀ μ : Fin 4, ∑ ν : Fin 4, M4 p μ ν * vC (p ν) = vC (2 * p μ) := by
    intro μ
    have hent : ∀ ν, M4 p μ ν * vC (p ν) = vC (2 * p μ) * (Mt4 p μ ν : ℂ) := by
      intro ν
      have h := congr_fun (congr_fun hfac μ) ν
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply] using h
    simp_rw [hent, ← Finset.mul_sum]
    have hsumC : ∑ ν : Fin 4, (Mt4 p μ ν : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hrow μ, Complex.ofReal_one]
    rw [hsumC, mul_one]
  exact ⟨hfac, hnn, hrow, hgc⟩

/-- **Theorem 24 (Route D Wave 7, `D = 4` Corner Vanishing & Red-Team `+1/4` Sign-Bug Witness):**
    (1) At ALL 15 nonzero corners `σ : Fin 4 → Bool`, `M4(π σ) = 0`;
    (2) Formal proof that Agent 4's unpatched `+1/4` sign (`M4Buggy`) BREAKS 4D gauge covariance
        at `p = (π/2, π/2, 0, 0)` (where `(M4Buggy * v)_0 ≠ v(2p)_0`)! -/
theorem routeD_lemW7_1_sym27_corners_and_sign_bug_witness :
    (∀ σ : Fin 4 → Bool, (∃ i : Fin 4, σ i = true) →
      M4 (fun i => if σ i then Real.pi else 0) = 0) ∧
    (let p0 : Fin 4 → ℝ := ![Real.pi / 2, Real.pi / 2, 0, 0]
     ∑ ν : Fin 4, M4Buggy p0 0 ν * vC (p0 ν) ≠ vC (2 * p0 0)) := by
  have heIpi := complex_trig_sym_identities.2.2.2.1.1
  have hv2pi := complex_trig_sym_identities.2.2.2.1.2
  have hcpi := complex_trig_sym_identities.2.2.2.2.1
  constructor
  · intro σ ⟨i0, hi0⟩
    ext μ ν
    simp only [M4, Matrix.of_apply, Matrix.zero_apply]
    by_cases h : μ = ν
    · subst h
      simp only [↓reduceIte]
      by_cases hμ : σ μ = true
      · simp only [hμ, ↓reduceIte, heIpi]; ring
      · have hi_ne : i0 ≠ μ := by intro heq; subst heq; exact hμ hi0
        have hmem : i0 ∈ Finset.univ.erase μ := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i0⟩
        have hprod0 : ∏ α ∈ Finset.univ.erase μ, cHalf (if σ α then Real.pi else 0) = 0 :=
          Finset.prod_eq_zero hmem (by simp [hi0, hcpi])
        rw [hprod0]; simp
    · simp only [h, ↓reduceIte]
      have hv0 : vC (2 * if σ μ then Real.pi else 0) = 0 := by
        cases σ μ
        · simpa using hv2pi 0
        · simpa using hv2pi 1
      rw [hv0]; ring
  · intro p0 heq
    have hgc0 := (routeD_lemW7_1_sym27_markov_factorization p0).2.2.2 0
    -- Subtract the true M4 equation from M4Buggy equation: diagonal cancels, off-diags double!
    have hdiff : ∑ ν : Fin 4, (M4Buggy p0 0 ν - M4 p0 0 ν) * vC (p0 ν) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, heq, hgc0, sub_self]
    have hv0_zero : vC (p0 2) = 0 ∧ vC (p0 3) = 0 := by
      constructor
      · simpa [p0] using hv2pi 0
      · simpa [p0] using hv2pi 0
    have hnq := complex_trig_sym_identities.2.1
    have hterm1 : (M4Buggy p0 0 1 - M4 p0 0 1) * vC (p0 1) =
        -2 * vC (2 * p0 0) * ((sHalf (p0 1) * wRest4 p0 0 1 : ℝ) : ℂ) := by
      simp only [M4Buggy, M4, Matrix.of_apply]
      have hne : (0 : Fin 4) ≠ 1 := by decide
      simp only [hne, ↓reduceIte]
      have hrew : ((1 / 4 : ℂ) * (1 - eI (-p0 1)) * vC (2 * p0 0) * (wRest4 p0 0 1 : ℂ) -
          (-(1 / 4 : ℂ)) * (1 - eI (-p0 1)) * vC (2 * p0 0) * (wRest4 p0 0 1 : ℂ)) * vC (p0 1) =
          -2 * vC (2 * p0 0) * (((-(1 / 4 : ℂ)) * (1 - eI (-p0 1)) * vC (p0 1)) *
            (wRest4 p0 0 1 : ℂ)) := by ring
      rw [hrew, hnq (p0 1)]
      push_cast; ring
    have hsum_simp : ∑ ν : Fin 4, (M4Buggy p0 0 ν - M4 p0 0 ν) * vC (p0 ν) =
        (M4Buggy p0 0 1 - M4 p0 0 1) * vC (p0 1) := by
      rw [Fin.sum_univ_four]
      have h0 : M4Buggy p0 0 0 - M4 p0 0 0 = 0 := by simp [M4Buggy, M4]
      rw [h0, zero_mul, hv0_zero.1, hv0_zero.2, mul_zero, mul_zero]; ring
    rw [hsum_simp, hterm1] at hdiff
    -- Evaluate at p0 = (π/2, π/2, 0, 0): vC(2 * π/2) = vC(π) = -2, sHalf(π/2) = 1/2, wRest4 = 1!
    have hv_pi : vC (2 * p0 0) = -2 := by
      have : 2 * p0 0 = Real.pi := by simp [p0]; ring
      rw [this]; unfold vC; rw [heIpi]; norm_num
    have hs_pi2 : sHalf (p0 1) = 1 / 2 := by
      have : p0 1 / 2 = Real.pi / 4 := by simp [p0]; ring
      unfold sHalf
      rw [this, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hw_1 : wRest4 p0 0 1 = 1 := by
      have h2 : cHalf (p0 2) = 1 ∧ sHalf (p0 2) = 0 := by
        simp [p0, cHalf, sHalf]
      have h3 : cHalf (p0 3) = 1 ∧ sHalf (p0 3) = 0 := by
        simp [p0, cHalf, sHalf]
      rw [wRest4_eq_pair p0 0 1 2 3 (by decide) (by decide), h2.1, h2.2, h3.1, h3.2]
      ring
    rw [hv_pi, hs_pi2, hw_1] at hdiff
    norm_num at hdiff

/-- **Theorem 25 (Route D Wave 7 + Agent 5's 1-Line Zero-Aliasing Corner-Hit Lemma):**
    For ALL `D ≥ 1`, ALL `k ≥ 1` (`L = 2^k`), and ALL integer vectors `m : Fin D → ℤ`
    not divisible by `2^k`, there exist `j₀ ∈ Fin k`, a nonzero corner `σ : Fin D → Bool`,
    and integers `n : Fin D → ℤ` such that for every coordinate `α`:
    `2^{j₀} * (2π m_α / 2^k) = (if σ α then π else 0) + 2π n_α`. -/
theorem routeD_lemW7_1_zero_aliasing_j0_exists
    {D k : ℕ} (hk : 1 ≤ k) (m : Fin D → ℤ)
    (hm : ∃ α : Fin D, ¬ ((2 ^ k : ℤ) ∣ m α)) :
    ∃ (j0 : Fin k) (σ : Fin D → Bool) (n : Fin D → ℤ),
      (∃ α : Fin D, σ α = true) ∧
      ∀ α : Fin D,
        ((2 : ℝ) ^ (j0.1 : ℕ)) * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k) =
          (if σ α then Real.pi else 0) + 2 * Real.pi * (n α : ℝ) := by
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k => ∃ α : Fin D, ¬ ((2 ^ k : ℤ) ∣ (2 : ℤ) ^ j.1 * m α))
  have hS_ne : S.Nonempty := by
    refine ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases hm with ⟨α, hα⟩
    exact ⟨α, by simpa using hα⟩
  let j0 : Fin k := S.max' hS_ne
  have hj0_mem : j0 ∈ S := Finset.max'_mem S hS_ne
  have hj0_prop : ∃ α : Fin D, ¬ ((2 ^ k : ℤ) ∣ (2 : ℤ) ^ j0.1 * m α) :=
    (Finset.mem_filter.mp hj0_mem).2
  -- For EVERY α, 2^k divides 2 * (2^j0 * m α) = 2^{j0 + 1} * m α!
  have hdiv_next : ∀ α : Fin D, (2 ^ k : ℤ) ∣ 2 * ((2 : ℤ) ^ j0.1 * m α) := by
    intro α
    by_cases hlt : j0.1 + 1 < k
    · let j1 : Fin k := ⟨j0.1 + 1, hlt⟩
      have hj1_not : j1 ∉ S := by
        intro hmem
        have hle := Finset.le_max' S j1 hmem
        have : j0.1 + 1 ≤ j0.1 := hle
        omega
      have hnot_ex : ¬ (∃ β : Fin D, ¬ ((2 ^ k : ℤ) ∣ (2 : ℤ) ^ (j0.1 + 1) * m β)) := by
        intro hex
        exact hj1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hex⟩)
      push_neg at hnot_ex
      have h := hnot_ex α
      simpa [pow_succ', mul_assoc] using h
    · have heq : j0.1 + 1 = k := by omega
      have h2k : (2 ^ k : ℤ) = 2 * (2 : ℤ) ^ j0.1 := by
        conv_lhs => rw [← heq, pow_succ']
      have : 2 * ((2 : ℤ) ^ j0.1 * m α) = (2 ^ k : ℤ) * m α := by
        rw [h2k]; ring
      rw [this]
      exact dvd_mul_right _ _
  -- Hence 2^{k - 1} divides 2^j0 * m α for every α!
  have hdiv_half : ∀ α : Fin D, (2 ^ (k - 1) : ℤ) ∣ (2 : ℤ) ^ j0.1 * m α := by
    intro α
    have h := hdiv_next α
    have hk_eq : (2 ^ k : ℤ) = 2 * (2 ^ (k - 1) : ℤ) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hk_eq] at h
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h
  choose q hq using hdiv_half
  let σ : Fin D → Bool := fun α => decide (q α % 2 ≠ 0)
  let n : Fin D → ℤ := fun α => q α / 2
  refine ⟨j0, σ, n, ?_, ?_⟩
  · rcases hj0_prop with ⟨α0, hα0⟩
    refine ⟨α0, ?_⟩
    simp only [σ, decide_eq_true_eq]
    intro hmod0
    apply hα0
    have h2q : (2 : ℤ) ∣ q α0 := Int.dvd_of_emod_eq_zero hmod0
    rcases h2q with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hq α0, hr]
    have hk_eq : (2 ^ k : ℤ) = (2 ^ (k - 1) : ℤ) * 2 := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hk_eq]; ring
  · intro α
    have hq_real : ((2 : ℝ) ^ (j0.1 : ℕ)) * (m α : ℝ) = ((2 : ℝ) ^ (k - 1 : ℕ)) * (q α : ℝ) := by
      have := congr_arg (fun z : ℤ => (z : ℝ)) (hq α)
      push_cast at this
      exact this
    have hk_real : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1 : ℕ) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h2k_ne : (2 : ℝ) ^ (k - 1 : ℕ) ≠ 0 := by positivity
    have hLHS : ((2 : ℝ) ^ (j0.1 : ℕ)) * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k) =
        Real.pi * (q α : ℝ) := by
      rw [hk_real]
      have : ((2 : ℝ) ^ (j0.1 : ℕ)) * (2 * Real.pi * (m α : ℝ) / (2 * (2 : ℝ) ^ (k - 1 : ℕ))) =
          Real.pi * (((2 : ℝ) ^ (j0.1 : ℕ)) * (m α : ℝ)) / (2 : ℝ) ^ (k - 1 : ℕ) := by ring
      rw [this, hq_real]
      field_simp [h2k_ne]
    rw [hLHS]
    have hmod_cases : q α % 2 = 0 ∨ q α % 2 = 1 := Int.emod_two_eq_zero_or_one (q α)
    have hdiv_add : 2 * (q α / 2) + q α % 2 = q α := Int.mul_ediv_add_emod (q α) 2
    rcases hmod_cases with h0 | h1
    · have hσ : σ α = false := by simp [σ, h0]
      rw [hσ]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hqr : (q α : ℝ) = 2 * (n α : ℝ) := by
        have : q α = 2 * n α := by dsimp [n]; linarith
        exact_mod_cast this
      rw [hqr]; ring
    · have hσ : σ α = true := by simp [σ, h1]
      rw [hσ]; simp only [↓reduceIte]
      have hqr : (q α : ℝ) = 2 * (n α : ℝ) + 1 := by
        have : q α = 2 * n α + 1 := by dsimp [n]; linarith
        exact_mod_cast this
      rw [hqr]; ring

/-- Ordered matrix product `M(k - 1) * ... * M(0)` for `k` matrices. -/
def matProdRev {D : ℕ} : (k : ℕ) → (Fin k → Matrix (Fin D) (Fin D) ℂ) → Matrix (Fin D) (Fin D) ℂ
  | 0, _ => 1
  | k + 1, f => f ⟨k, Nat.lt_succ_self k⟩ * matProdRev k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

private lemma matProdRev_eq_zero_of_exists_zero {D : ℕ} :
    ∀ (k : ℕ) (f : Fin k → Matrix (Fin D) (Fin D) ℂ) (j0 : Fin k),
      f j0 = 0 → matProdRev k f = 0
  | 0, _, j0, _ => Fin.elim0 j0
  | k + 1, f, j0, hj0 => by
    unfold matProdRev
    by_cases hlast : j0.1 = k
    · have heq : j0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [← heq, hj0, zero_mul]
    · have hlt : j0.1 < k := by omega
      have ih := matProdRev_eq_zero_of_exists_zero k
        (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j0.1, hlt⟩ (by simpa using hj0)
      rw [ih, mul_zero]

/-- **Theorem 26 (Route D Wave 7, Lemma W7-1 Exact Zero-Aliasing Product Theorem for ALL `L = 2^k`):**
    (1) General theorem: for any `2π`-periodic matrix symbol vanishing at all nonzero corners,
        the `k`-fold dyadic product `∏_{j=0}^{k-1} M(2^j (2π m / 2^k)) = 0` for all `m ≢ 0 (mod 2^k)`;
    (2) Direct instantiation for BOTH `D = 3` (`sym9`: `M3`) and `D = 4` (`sym27`: `M4`)! -/
theorem routeD_lemW7_1_zero_aliasing_product_zero :
    (∀ {D k : ℕ} (M : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℂ),
      1 ≤ k →
      (∀ (p : Fin D → ℝ) (n : Fin D → ℤ), M (fun α => p α + 2 * Real.pi * (n α : ℝ)) = M p) →
      (∀ σ : Fin D → Bool, (∃ α, σ α = true) → M (fun α => if σ α then Real.pi else 0) = 0) →
      ∀ (m : Fin D → ℤ), (∃ α, ¬ ((2 ^ k : ℤ) ∣ m α)) →
      matProdRev k (fun j => M (fun α => (2 : ℝ) ^ j.1 * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k))) = 0) ∧
    (∀ (k : ℕ) (_ : 1 ≤ k) (m : Fin 3 → ℤ), (∃ α, ¬ ((2 ^ k : ℤ) ∣ m α)) →
      matProdRev k (fun j => M3 (fun α => (2 : ℝ) ^ j.1 * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k))) = 0) ∧
    (∀ (k : ℕ) (_ : 1 ≤ k) (m : Fin 4 → ℤ), (∃ α, ¬ ((2 ^ k : ℤ) ∣ m α)) →
      matProdRev k (fun j => M4 (fun α => (2 : ℝ) ^ j.1 * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k))) = 0) := by
  have hgen : ∀ {D k : ℕ} (M : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℂ),
      1 ≤ k →
      (∀ (p : Fin D → ℝ) (n : Fin D → ℤ), M (fun α => p α + 2 * Real.pi * (n α : ℝ)) = M p) →
      (∀ σ : Fin D → Bool, (∃ α, σ α = true) → M (fun α => if σ α then Real.pi else 0) = 0) →
      ∀ (m : Fin D → ℤ), (∃ α, ¬ ((2 ^ k : ℤ) ∣ m α)) →
      matProdRev k (fun j => M (fun α => (2 : ℝ) ^ j.1 * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k))) = 0 := by
    intro D k M hk hper hcor m hm
    rcases routeD_lemW7_1_zero_aliasing_j0_exists hk m hm with ⟨j0, σ, n, hσ, hhit⟩
    apply matProdRev_eq_zero_of_exists_zero k _ j0
    have hfun : (fun α => (2 : ℝ) ^ j0.1 * (2 * Real.pi * (m α : ℝ) / (2 : ℝ) ^ k)) =
        (fun α => (if σ α then Real.pi else 0) + 2 * Real.pi * (n α : ℝ)) := funext hhit
    rw [hfun, hper, hcor σ hσ]
  have heI_per := complex_trig_sym_identities.2.2.1
  have hneg1_sq : ∀ n : ℤ, ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    intro n
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  have hcHalf_per : ∀ (p : ℝ) (n : ℤ), cHalf (p + 2 * Real.pi * (n : ℝ)) = cHalf p := by
    intro p n; unfold cHalf
    have h1 : (p + 2 * Real.pi * (n : ℝ)) / 2 = p / 2 + (n : ℤ) * Real.pi := by ring
    rw [h1, Real.cos_add_int_mul_pi, mul_pow, hneg1_sq]; ring
  have hsHalf_per : ∀ (p : ℝ) (n : ℤ), sHalf (p + 2 * Real.pi * (n : ℝ)) = sHalf p := by
    intro p n; unfold sHalf
    have h1 : (p + 2 * Real.pi * (n : ℝ)) / 2 = p / 2 + (n : ℤ) * Real.pi := by ring
    rw [h1, Real.sin_add_int_mul_pi, mul_pow, hneg1_sq]; ring
  have hvC_per2 : ∀ (p : ℝ) (n : ℤ), vC (2 * (p + 2 * Real.pi * (n : ℝ))) = vC (2 * p) := by
    intro p n; unfold vC
    have h1 : 2 * (p + 2 * Real.pi * (n : ℝ)) = 2 * p + 2 * Real.pi * ((2 * n : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, heI_per]
  have heI_neg_per : ∀ (p : ℝ) (n : ℤ), eI (-(p + 2 * Real.pi * (n : ℝ))) = eI (-p) := by
    intro p n
    have h1 : -(p + 2 * Real.pi * (n : ℝ)) = -p + 2 * Real.pi * ((-n : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, heI_per]
  refine ⟨hgen, ?_, ?_⟩
  · intro k hk m hm
    apply hgen M3 hk _ routeD_lemW7_1_sym9_corners_and_lower_triangular.1 m hm
    intro p n; ext μ ν
    simp only [M3, Matrix.of_apply]
    split_ifs
    · rw [heI_per]
      have hp : ∏ α ∈ Finset.univ.erase μ, cHalf (p α + 2 * Real.pi * ↑(n α)) =
          ∏ α ∈ Finset.univ.erase μ, cHalf (p α) :=
        Finset.prod_congr rfl fun α _ => hcHalf_per (p α) (n α)
      rw [hp]
    · rw [heI_neg_per, hvC_per2]
      have hp : ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α + 2 * Real.pi * ↑(n α)) =
          ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α) :=
        Finset.prod_congr rfl fun α _ => hcHalf_per (p α) (n α)
      rw [hp]
  · intro k hk m hm
    apply hgen M4 hk _ routeD_lemW7_1_sym27_corners_and_sign_bug_witness.1 m hm
    intro p n; ext μ ν
    simp only [M4, Matrix.of_apply]
    split_ifs
    · rw [heI_per]
      have hp : ∏ α ∈ Finset.univ.erase μ, cHalf (p α + 2 * Real.pi * ↑(n α)) =
          ∏ α ∈ Finset.univ.erase μ, cHalf (p α) :=
        Finset.prod_congr rfl fun α _ => hcHalf_per (p α) (n α)
      rw [hp]
    · rw [heI_neg_per, hvC_per2]
      have hw : wRest4 (fun α => p α + 2 * Real.pi * ↑(n α)) μ ν = wRest4 p μ ν := by
        unfold wRest4; dsimp only
        have hp1 : ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α + 2 * Real.pi * ↑(n α)) =
            ∏ α ∈ (Finset.univ.erase μ).erase ν, cHalf (p α) :=
          Finset.prod_congr rfl fun α _ => hcHalf_per (p α) (n α)
        have hp2 : ∏ α ∈ (Finset.univ.erase μ).erase ν, sHalf (p α + 2 * Real.pi * ↑(n α)) =
            ∏ α ∈ (Finset.univ.erase μ).erase ν, sHalf (p α) :=
          Finset.prod_congr rfl fun α _ => hsHalf_per (p α) (n α)
        have hs1 : ∑ α ∈ (Finset.univ.erase μ).erase ν,
              sHalf (p α + 2 * Real.pi * ↑(n α)) *
                ∏ β ∈ ((Finset.univ.erase μ).erase ν).erase α, cHalf (p β + 2 * Real.pi * ↑(n β)) =
            ∑ α ∈ (Finset.univ.erase μ).erase ν,
              sHalf (p α) * ∏ β ∈ ((Finset.univ.erase μ).erase ν).erase α, cHalf (p β) :=
          Finset.sum_congr rfl fun α _ => by
            rw [hsHalf_per]
            congr 1; exact Finset.prod_congr rfl fun β _ => hcHalf_per (p β) (n β)
        rw [hp1, hp2, hs1]
      rw [hw]

/-- **Theorem 27 (Route D Wave 7, Theorem W7-UV2B Eq. 15 — Exact 1-Line Woodbury Operator Bound):**
    For any real matrix `P : Matrix (Fin m) (Fin n) ℝ`, any PSD quadratic form `Q`
    (`∀ x, 0 ≤ ∑ i j, x i * Q i j * x j`), and any `κ > 0`:
    (1) `κ ‖P x‖² ≤ ⟨x, (Q + κ Pᵀ P) x⟩`;
    (2) Whenever `(Q + κ Pᵀ P) x = Pᵀ y` (i.e. `x = (Q + κ Pᵀ P)⁻¹ Pᵀ y`),
        `0 ≤ κ ⟨y, P x⟩ ≤ ‖y‖²`, certifying `κ ‖P (Q + κ Pᵀ P)⁻¹ Pᵀ‖_op ≤ 1`! -/
theorem routeD_thmW7_UV2B_woodbury_eq15
    {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (κ : ℝ) (hκ : 0 < κ)
    (hQ_psd : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j) :
    (∀ x : Fin n → ℝ,
      κ * (∑ a : Fin m, (∑ j : Fin n, P a j * x j) ^ 2) ≤
        (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j) +
        κ * (∑ a : Fin m, (∑ j : Fin n, P a j * x j) ^ 2)) ∧
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ i : Fin n,
        (∑ j : Fin n, Q i j * x j) +
          κ * (∑ a : Fin m, P a i * (∑ j : Fin n, P a j * x j)) =
        ∑ a : Fin m, P a i * y a) →
      0 ≤ κ * (∑ a : Fin m, y a * (∑ j : Fin n, P a j * x j)) ∧
      κ * (∑ a : Fin m, y a * (∑ j : Fin n, P a j * x j)) ≤ ∑ a : Fin m, (y a) ^ 2) := by
  constructor
  · intro x; linarith [hQ_psd x]
  · intro x y hsol
    let Px : Fin m → ℝ := fun a => ∑ j : Fin n, P a j * x j
    -- Dot the equation (Q + κ Pᵀ P) x = Pᵀ y with x:
    have hdot : (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j) +
        κ * (∑ a : Fin m, (Px a) ^ 2) = ∑ a : Fin m, y a * Px a := by
      have h1 : ∑ i : Fin n, x i * ((∑ j : Fin n, Q i j * x j) +
            κ * (∑ a : Fin m, P a i * Px a)) =
          ∑ i : Fin n, x i * (∑ a : Fin m, P a i * y a) :=
        Finset.sum_congr rfl fun i _ => congr_arg (x i * ·) (hsol i)
      have hL1 : ∑ i : Fin n, x i * (∑ j : Fin n, Q i j * x j) =
          ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hL2 : ∑ i : Fin n, x i * (κ * ∑ a : Fin m, P a i * Px a) =
          κ * ∑ a : Fin m, (Px a) ^ 2 := by
        have hstep : ∑ i : Fin n, x i * (κ * ∑ a : Fin m, P a i * Px a) =
            κ * ∑ i : Fin n, ∑ a : Fin m, (P a i * x i) * Px a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hstep, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]; dsimp [Px]; ring
      have hR : ∑ i : Fin n, x i * (∑ a : Fin m, P a i * y a) =
          ∑ a : Fin m, y a * Px a := by
        have hstep : ∑ i : Fin n, x i * (∑ a : Fin m, P a i * y a) =
            ∑ i : Fin n, ∑ a : Fin m, y a * (P a i * x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [mul_add, Finset.sum_add_distrib] at h1
      rw [hL1, hL2, hR] at h1
      exact h1
    have hPx2_nn : 0 ≤ ∑ a : Fin m, (Px a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hy2_nn : 0 ≤ ∑ a : Fin m, (y a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hle_inner : κ * (∑ a : Fin m, (Px a) ^ 2) ≤ ∑ a : Fin m, y a * Px a := by
      linarith [hQ_psd x]
    have hinner_nn : 0 ≤ ∑ a : Fin m, y a * Px a := le_trans (mul_nonneg (le_of_lt hκ) hPx2_nn) hle_inner
    -- Cauchy-Schwarz: (∑ y_a Px_a)^2 ≤ (∑ y_a^2) (∑ Px_a^2)
    have hcs : (∑ a : Fin m, y a * Px a) ^ 2 ≤
        (∑ a : Fin m, (y a) ^ 2) * (∑ a : Fin m, (Px a) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y Px
    refine ⟨mul_nonneg (le_of_lt hκ) hinner_nn, ?_⟩
    by_cases hPx0 : ∑ a : Fin m, (Px a) ^ 2 = 0
    · have hinner0 : ∑ a : Fin m, y a * Px a = 0 := by
        have : (∑ a : Fin m, y a * Px a) ^ 2 ≤ 0 := by rw [hPx0, mul_zero] at hcs; exact hcs
        nlinarith
      rw [hinner0, mul_zero]; exact hy2_nn
    · have hPx2_pos : 0 < ∑ a : Fin m, (Px a) ^ 2 := lt_of_le_of_ne hPx2_nn (Ne.symm hPx0)
      -- Multiply κ * ⟨y, Px⟩ ≤ ‖y‖² by ⟨y, Px⟩:
      -- (κ ⟨y, Px⟩) * (κ ‖Px‖²) ≤ κ ⟨y, Px⟩² ≤ κ ‖y‖² ‖Px‖² => κ ⟨y, Px⟩ ≤ ‖y‖²!
      have h1 : κ * (∑ a : Fin m, y a * Px a) * (∑ a : Fin m, (Px a) ^ 2) ≤
          (∑ a : Fin m, (y a) ^ 2) * (∑ a : Fin m, (Px a) ^ 2) := by
        have h2 : κ * (∑ a : Fin m, (Px a) ^ 2) * (∑ a : Fin m, y a * Px a) ≤
            (∑ a : Fin m, y a * Px a) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hle_inner hinner_nn
          linarith
        have h3 : κ * (∑ a : Fin m, (Px a) ^ 2) * (∑ a : Fin m, y a * Px a) ≤
            (∑ a : Fin m, (y a) ^ 2) * (∑ a : Fin m, (Px a) ^ 2) := le_trans h2 hcs
        linarith
      exact le_of_mul_le_mul_right h1 hPx2_pos

/-- **Theorem 28 (Route D Wave 7, Theorem W7-UV2B Eq. 16 — Non-Gaussian `sym9` Commutator Ratio):**
    With `q_L = 4 b sin(π/(2L)) / √(1 + sin²(π/(2L)))`, `κ_phys = 2π b`, `‖P_L‖² = 1/L`,
    `λ_fine = 1/q_L`: for all `b > 0` and `L ≥ 2`, the non-Gaussian commutator equals
    `((π/(2L)) / sin(π/(2L))) √(1 + sin²(π/(2L)))`, stays strictly `> 1`, and is uniformly
    bounded by `π / √2` (with exact `L = 2` value `π √3 / 4 < 137 / 100`, ZERO `log L` blowup!). -/
theorem routeD_thmW7_UV2B_commutator_eq16 (b L : ℝ) (hb : 0 < b) (hL : 2 ≤ L) :
    let θ := Real.pi / (2 * L)
    let qL := 4 * b * Real.sin θ / Real.sqrt (1 + (Real.sin θ) ^ 2)
    (2 * Real.pi * b) * (1 / qL) * (1 / L) =
      (θ / Real.sin θ) * Real.sqrt (1 + (Real.sin θ) ^ 2) ∧
    1 < (θ / Real.sin θ) * Real.sqrt (1 + (Real.sin θ) ^ 2) ∧
    (θ / Real.sin θ) * Real.sqrt (1 + (Real.sin θ) ^ 2) ≤ Real.pi / Real.sqrt 2 ∧
    ((Real.pi / 4) / Real.sin (Real.pi / 4)) * Real.sqrt (1 + (Real.sin (Real.pi / 4)) ^ 2) =
      Real.pi * Real.sqrt 3 / 4 ∧
    Real.pi * Real.sqrt 3 / 4 < 137 / 100 := by
  intro θ qL
  have hL_pos : 0 < L := by linarith
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_le : θ ≤ Real.pi / 4 := by
    dsimp [θ]
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
  have hθ_lt_pi2 : θ < Real.pi / 2 := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hrad_pos : 0 < 1 + (Real.sin θ) ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + (Real.sin θ) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [qL, θ]
    field_simp [ne_of_gt hb, ne_of_gt hL_pos, ne_of_gt hsin_pos, ne_of_gt hsq_pos]
    ring
  · have hsin_lt : Real.sin θ < θ := Real.sin_lt hθ_pos
    have h1 : 1 < θ / Real.sin θ := (one_lt_div hsin_pos).mpr hsin_lt
    have h2 : 1 < Real.sqrt (1 + (Real.sin θ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    nlinarith
  · -- Jordan inequality sin θ ≥ (2/π) θ on [0, π/2], and sin θ ≤ sin(π/4) = √2/2 so √(1+sin²θ) ≤ √2!
    have hjordan : (2 / Real.pi) * θ ≤ Real.sin θ :=
      Real.mul_le_sin (le_of_lt hθ_pos) (le_of_lt hθ_lt_pi2)
    have hrat_le : θ / Real.sin θ ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hsin_pos]
      have := mul_le_mul_of_nonneg_left hjordan (le_of_lt Real.pi_pos)
      have h1 : Real.pi * (2 / Real.pi * θ) = 2 * θ := by
        field_simp [ne_of_gt Real.pi_pos]
      linarith
    have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hsqrt_le : Real.sqrt (1 + (Real.sin θ) ^ 2) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sin_le_one θ]
    calc (θ / Real.sin θ) * Real.sqrt (1 + (Real.sin θ) ^ 2)
        ≤ (Real.pi / 2) * Real.sqrt 2 :=
          mul_le_mul hrat_le hsqrt_le (le_of_lt hsq_pos) (by positivity)
      _ = Real.pi / Real.sqrt 2 := by
          have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hs2_ne]; nlinarith [hs2]
  · rw [Real.sin_pi_div_four]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hrad : (1 : ℝ) + (Real.sqrt 2 / 2) ^ 2 = 3 / 2 := by
      rw [div_pow, hs2]; norm_num
    rw [hrad, Real.sqrt_div (by norm_num)]
    field_simp [hs2_ne]
    nlinarith [hs2]
  · have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hs3_lt : Real.sqrt 3 < 17321 / 10000 := by
      have : (Real.sqrt 3) ^ 2 < (17321 / 10000 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith [Real.pi_pos, Real.sqrt_nonneg 3]

/-- **Theorem 29 (Route D Wave 7, Theorem W7-UV3A Exact 1-Loop RG Cancellation & Margin):**
    With `γ = 3 π² / 11` and `b_j = b - (11 / (3 π²)) log(2^j)`:
    (1) Exact cancellation `(2 : ℝ)^j * exp(γ b_j) = exp(γ b)` for all `b ∈ ℝ, j : ℕ`;
    (2) Uniform `19,755×` safety margin below `a(b)⁻¹ = exp(γ b)`;
    (3) Certified hierarchy `183 < 184 < 205 < 216` and `Δb = (11/(3π²)) log 2 ∈ (0.25, 0.26)`. -/
theorem routeD_thmW7_UV3A_rg_cancellation (b : ℝ) (j : ℕ) :
    let γ : ℝ := 3 * Real.pi ^ 2 / 11
    let bj : ℝ := b - (11 / (3 * Real.pi ^ 2)) * Real.log ((2 : ℝ) ^ j)
    ((2 : ℝ) ^ j * Real.exp (γ * bj) = Real.exp (γ * b)) ∧
    (∀ B_bad : ℝ, B_bad ≤ (5062 / 100000000 : ℝ) * Real.exp (γ * bj) →
      (2 : ℝ) ^ j * B_bad < (1 / 19755 : ℝ) * Real.exp (γ * b)) ∧
    ((183 : ℕ) < 184 ∧ 184 < 205 ∧ 205 < 216) ∧
    ((25 / 100 : ℝ) < (11 / (3 * Real.pi ^ 2)) * Real.log 2 ∧
     (11 / (3 * Real.pi ^ 2)) * Real.log 2 < 26 / 100) := by
  intro γ bj
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hcancel : (2 : ℝ) ^ j * Real.exp (γ * bj) = Real.exp (γ * b) := by
    have hexp : γ * bj = γ * b - Real.log ((2 : ℝ) ^ j) := by
      dsimp [γ, bj]
      field_simp [hpi_ne]
    rw [hexp, Real.exp_sub, Real.exp_log (by positivity)]
    field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity]
  refine ⟨hcancel, ?_, ⟨by omega, by omega, by omega⟩, ?_⟩
  · intro B_bad hB
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
    have hrew : (2 : ℝ) ^ j * ((5062 / 100000000 : ℝ) * Real.exp (γ * bj)) =
        (5062 / 100000000 : ℝ) * Real.exp (γ * b) := by
      linarith [hcancel]
    have hlt : (5062 / 100000000 : ℝ) < 1 / 19755 := by norm_num
    have hexp_pos : 0 < Real.exp (γ * b) := Real.exp_pos _
    nlinarith
  · have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlog2_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog2_lt : Real.log 2 < 6932 / 10000 := by
      have := Real.log_two_lt_d9; linarith
    have hden_pos : 0 < 3 * Real.pi ^ 2 := by positivity
    constructor
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith

end SwarmWave7

/-! ============================================================================
    AXIOM AUDIT FOR ALL 29 CERTIFIED WAVE 7 THEOREMS
    ============================================================================ -/
#print axioms SwarmWave7.routeB_thmW7_0_susy_trig_identity
#print axioms SwarmWave7.routeB_thmW7_0_susy_deriv_factorization
#print axioms SwarmWave7.routeB_thmW7_0_mixed_angle_constants
#print axioms SwarmWave7.routeB_thmW7_1_tilted_stationarity_bound
#print axioms SwarmWave7.routeB_thmW7_2A_plaquette_amgm_bound
#print axioms SwarmWave7.routeB_thmW7_2A_tetrahedron_hessian_and_threshold
#print axioms SwarmWave7.routeB_thmW7_2B_A7_exact_inversion
#print axioms SwarmWave7.routeB_thmW7_2B_threshold_and_hierarchy
#print axioms SwarmWave7.routeB_thmW7_2B_weighted_alpha_bounds
#print axioms SwarmWave7.routeB_thmW7_3A_maxwell_B1_exact
#print axioms SwarmWave7.routeA_thm7B_spatial_drop_identity
#print axioms SwarmWave7.routeA_thm7B_discrete_jensen_T_ge_rho
#print axioms SwarmWave7.routeA_thm7B_fsigma_derivs_and_convex
#print axioms SwarmWave7.routeA_thm7B_log_linearization
#print axioms SwarmWave7.routeA_thm7B_discrete_jensen_T_lt_rho
#print axioms SwarmWave7.routeA_thm7B_Slb_monotone_replacement
#print axioms SwarmWave7.routeA_thm7A_holder_step1_bound
#print axioms SwarmWave7.routeA_thm7A_holder_patched_monotonicity
#print axioms SwarmWave7.routeA_thm7A_holder_redteam_counterexample
#print axioms SwarmWave7.complex_trig_sym_identities
#print axioms SwarmWave7.routeD_lemW7_1_sym9_markov_factorization
#print axioms SwarmWave7.routeD_lemW7_1_sym9_corners_and_lower_triangular
#print axioms SwarmWave7.routeD_lemW7_1_sym27_markov_factorization
#print axioms SwarmWave7.routeD_lemW7_1_sym27_corners_and_sign_bug_witness
#print axioms SwarmWave7.routeD_lemW7_1_zero_aliasing_j0_exists
#print axioms SwarmWave7.routeD_lemW7_1_zero_aliasing_product_zero
#print axioms SwarmWave7.routeD_thmW7_UV2B_woodbury_eq15
#print axioms SwarmWave7.routeD_thmW7_UV2B_commutator_eq16
#print axioms SwarmWave7.routeD_thmW7_UV3A_rg_cancellation
