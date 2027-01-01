/-
Formal Lean 4.28.0 certification of Wave 3 unconditional & Red-Team-audited breakthroughs
across Route A, Route D (Wave 2), and Route B (Wave 2):

  PART I — Route A (`route_a_pressure/REPORT.md` + `route_e_redteam/AUDIT_ROUTE_A.md`):
    - Theorem 1B: Effective zero-compactness finite-lattice ratio-3/2 purity seed:
        * Exact Finite-Lattice Telescoping Lemma (upper & reverse lower bounds,
          exact cancellation of Y_{i-1}(t) for arbitrary positive a, t, s).
        * 1-side & 3-side spatial enlargement inequalities (Y_L(t_j) <= 64 u_j).
        * Exact 6-line J44 doubling constant ((exp(0.064) - 1)/0.001 < 70 and
          exp(64 u) - 1 <= 70 u for 0 <= u <= 1/1000) and all-L exponential decay
          4900 u_j <= (4900 u_0)^(2^j), z_L(L) - 1 <= (4900 u_0)^(L/m).
    - Theorem 2B.1: Unconditional 5-term Schatten-4 / Schatten-infty / Renyi-1/2 /
      Hellinger / Mutual Information / TV chain:
        C_2(q) <= C_infty(q) <= D_{1/2}(q || mu_1 x mu_2) = -2 log(1 - H^2)
               <= min(I_q(X;Y), -2 log(1 - TV))
      and TV openness/stability lemma:
        TV(q, mu_1 x mu_2) <= 3 TV(q, qt) + TV(qt, mut_1 x mut_2).
    - Theorems 2A.1 & 2A.3 (Red-Team patched to B = 9):
        * Exact F_2^3 character orthogonality and adjoint transfer projection identity
          Z^* = (1/8) sum_{omega_s, omega_t} Z_{omega_s, omega_t}
              = sum_{omega_s} Tr(P_{elec=0} T_{omega_s}^L).
        * Exact Z_{K,0} error prefactors (1152 and 72 k^4) and zero-log-8 error
          transfer bounds |Y^* - Y_K| <= 3096 n^4 E, |Theta^* - Theta_K| <= 6192 n^4 E.
        * Patched B = 9 threshold trigger (log 9 and log(1 + e^2 / 729)) with confining slack.
    - Lemma 1.1: Global Tangent-Entropy Lower Bound (with Red-Team concavity polish on
      [1, t_infl] and convexity on [t_infl, infty)) and finite-list Shannon entropy bound.

  PART II — Route D Wave 2 (`route_d_rg_bridge/WAVE2_ATTACK.md` + `WAVE2_REDTEAM.md`):
    - Theorem W2-1A: Exact finite jump-generator energy identity (diagonal -1 + 2 - 1 = 0
      cancellation) and zero-loss AM-GM Dirichlet symmetrization inequality.
    - Theorem W2-1B: Exact relativistic gap rationalization, monotonicity/sandwich properties,
      Amos-Segura exp(-arsinh(k/b)) = b / (k + sqrt(k^2 + b^2)) identity,
      u / sqrt(1 + u^2) <= arsinh u, and the global integral lower bound
      sqrt(b^2 + n^2) - sqrt(b^2 + 1) <= F_b(n).

  PART III — Route B Wave 2 (`route_b_affinity/WAVE2_ATTACK.md`):
    - Theorem W2-2B: Unified Legendre-Transform Spectral Envelope (pointwise, h-exponent,
      unconditional supremum over q >= q_0, exponential-decay gap extraction N = 0, and
      power-law specialization).

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Real

namespace MassGapSwarm.RouteF.SwarmWave3

/-! ============================================================================
    PART I: ROUTE A (`route_a_pressure/REPORT.md` + `AUDIT_ROUTE_A.md`)
    ============================================================================ -/

/-! ### Section 1.1: Theorem 1B — Effective Zero-Compactness Finite-Lattice Purity Seed -/

/-- **Route A, Theorem 1B (Exact Finite-Lattice Telescoping Lemma — Upper Bound):**
For arbitrary positive reals `a, t, s, V_tr > 0` (no divisibility or parity
constraints; `V_tr = s^{i-1} t^{3-i}` for `i ∈ {1, 2, 3}`) and any bulk shift `f`,
define the normalized log-traces:
- `Y_new_a = a * s * V_tr * (p_new_a - f)`
- `Y_new_t = t * s * V_tr * (p_new_t - f)`
- `Y_old_a = a * t * V_tr * (p_old_a - f)`
- `Y_old_t = t * t * V_tr * (p_old_t - f)`
- `Y_old_s = s * t * V_tr * (p_old_s - f)`

From pressure monotonicity `p_new_a ≤ p_old_a` and axis-permutation symmetry
`p_new_t = p_old_s`, the intermediate `Y_old_t` cancels identically, giving:
1. Exact telescoping identity:
   `(s/t)*(Y_old_a - (a/t)*Y_old_t) + (a*s/t^2)*(Y_old_t - (t/s)*Y_old_s)`
   `= (s/t)*Y_old_a - (a/t)*Y_old_s`;
2. `Y_new_a - (a/t)*Y_new_t ≤ (s/t)*Y_old_a - (a/t)*Y_old_s`;
3. If `0 ≤ Y_old_s`, then `Y_new_a - (a/t)*Y_new_t ≤ (s/t)*Y_old_a`. -/
theorem finite_lattice_telescoping
    {a t s V_tr f p_new_a p_new_t p_old_a p_old_t p_old_s : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hV : 0 < V_tr)
    (hmono : p_new_a ≤ p_old_a) (hperm : p_new_t = p_old_s) :
    let Y_new_a := a * s * V_tr * (p_new_a - f)
    let Y_new_t := t * s * V_tr * (p_new_t - f)
    let Y_old_a := a * t * V_tr * (p_old_a - f)
    let Y_old_t := t * t * V_tr * (p_old_t - f)
    let Y_old_s := s * t * V_tr * (p_old_s - f)
    ((s / t) * (Y_old_a - (a / t) * Y_old_t) +
        (a * s / t ^ 2) * (Y_old_t - (t / s) * Y_old_s) =
      (s / t) * Y_old_a - (a / t) * Y_old_s) ∧
    (Y_new_a - (a / t) * Y_new_t ≤ (s / t) * Y_old_a - (a / t) * Y_old_s) ∧
    (0 ≤ Y_old_s → Y_new_a - (a / t) * Y_new_t ≤ (s / t) * Y_old_a) := by
  intro Y_new_a Y_new_t Y_old_a Y_old_t Y_old_s
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hs0 : s ≠ 0 := ne_of_gt hs
  have htel :
      (s / t) * (Y_old_a - (a / t) * Y_old_t) +
        (a * s / t ^ 2) * (Y_old_t - (t / s) * Y_old_s) =
      (s / t) * Y_old_a - (a / t) * Y_old_s := by
    field_simp [ht0, hs0]
    ring
  have hlhs : Y_new_a - (a / t) * Y_new_t = a * s * V_tr * (p_new_a - p_new_t) := by
    dsimp only [Y_new_a, Y_new_t]
    field_simp [ht0]
    ring
  have hrhs : (s / t) * Y_old_a - (a / t) * Y_old_s = a * s * V_tr * (p_old_a - p_old_s) := by
    dsimp only [Y_old_a, Y_old_s]
    field_simp [ht0]
    ring
  have hmain : Y_new_a - (a / t) * Y_new_t ≤ (s / t) * Y_old_a - (a / t) * Y_old_s := by
    rw [hlhs, hrhs, hperm]
    have hcoeff : 0 ≤ a * s * V_tr := by positivity
    have hdiff : p_new_a - p_old_s ≤ p_old_a - p_old_s := by linarith only [hmono]
    exact mul_le_mul_of_nonneg_left hdiff hcoeff
  refine ⟨htel, hmain, ?_⟩
  intro hY_old_s
  have hdrop : 0 ≤ (a / t) * Y_old_s := by positivity
  linarith only [hmain, hdrop]

/-- **Route A, Theorem 1B (Reverse Lower Bound at `i = 3`):**
Reading the `i = 3` finite-lattice telescoping inequality in reverse yields:
`(t / s) * (Y_3(a) - (a / t) * Y_3(t)) ≤ Y_2(a) - (a / s) * Y_2(s) ≤ Y_2(a)`. -/
theorem finite_lattice_telescoping_lower
    {a t s V_tr f p3_a p3_t p2_a p2_s : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hV : 0 < V_tr)
    (hmono : p3_a ≤ p2_a) (hperm : p3_t = p2_s)
    (hY2_s : 0 ≤ s * t * V_tr * (p2_s - f)) :
    let Y3_a := a * s * V_tr * (p3_a - f)
    let Y3_t := t * s * V_tr * (p3_t - f)
    let Y2_a := a * t * V_tr * (p2_a - f)
    let Y2_s := s * t * V_tr * (p2_s - f)
    (t / s) * (Y3_a - (a / t) * Y3_t) ≤ Y2_a - (a / s) * Y2_s ∧
    Y2_a - (a / s) * Y2_s ≤ Y2_a := by
  intro Y3_a Y3_t Y2_a Y2_s
  have htel := finite_lattice_telescoping (f := f) (p_old_t := p2_a) ha ht hs hV hmono hperm
  have h1 : Y3_a - (a / t) * Y3_t ≤ (s / t) * Y2_a - (a / t) * Y2_s := htel.2.1
  have hts : 0 < t / s := div_pos ht hs
  have hmul : (t / s) * (Y3_a - (a / t) * Y3_t) ≤ (t / s) * ((s / t) * Y2_a - (a / t) * Y2_s) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hts)
  have hsimp : (t / s) * ((s / t) * Y2_a - (a / t) * Y2_s) = Y2_a - (a / s) * Y2_s := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp [ht0, hs0]
  have hdrop : 0 ≤ (a / s) * Y2_s := by
    have : 0 ≤ a / s := div_nonneg (le_of_lt ha) (le_of_lt hs)
    exact mul_nonneg this hY2_s
  constructor
  · linarith only [hmul, hsimp]
  · linarith only [hdrop]

/-- **Route A, Theorem 1B (Exact 1-Side Spatial Enlargement Bound):**
For `0 < m < s`, `r := s / m > 1`, and side `L > 0`, if clock monotonicity
`Y_new_s ≤ Y_new_m` and telescoping `Y_new_m - (m / s) * Y_new_s ≤ (L / s) * Y_old_m`
hold, then `s` cancels identically:
- `Y_new_m ≤ ((L / m) / (r - 1)) * Y_old_m`;
- if `L ≤ 2 * m` and `0 ≤ Y_old_m`, then `Y_new_m ≤ (2 / (r - 1)) * Y_old_m`;
- in the J44 doubling case (`s = 2 * m`, `L ≤ 4 * m`, `0 ≤ Y_old_m`), `Y_new_m ≤ 4 * Y_old_m`. -/
theorem one_side_enlargement_bound
    {m s L Y_new_m Y_new_s Y_old_m : ℝ}
    (hm : 0 < m) (hms : m < s)
    (hclock : Y_new_s ≤ Y_new_m)
    (htel : Y_new_m - (m / s) * Y_new_s ≤ (L / s) * Y_old_m) :
    let r := s / m
    Y_new_m ≤ ((L / m) / (r - 1)) * Y_old_m ∧
    (L ≤ 2 * m → 0 ≤ Y_old_m → Y_new_m ≤ (2 / (r - 1)) * Y_old_m) ∧
    (s = 2 * m → L ≤ 4 * m → 0 ≤ Y_old_m → Y_new_m ≤ 4 * Y_old_m) := by
  intro r
  have hs : 0 < s := lt_trans hm hms
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hr1 : 0 < r - 1 := by
    dsimp only [r]
    rw [sub_pos, one_lt_div hm]
    exact hms
  have h1 : (1 - m / s) * Y_new_m ≤ (L / s) * Y_old_m := by
    have hms_nn : 0 ≤ m / s := div_nonneg (le_of_lt hm) (le_of_lt hs)
    have hstep : (m / s) * Y_new_s ≤ (m / s) * Y_new_m :=
      mul_le_mul_of_nonneg_left hclock hms_nn
    linarith only [htel, hstep]
  have hpos : 0 < 1 - m / s := by
    rw [sub_pos, div_lt_one hs]
    exact hms
  have h2 : Y_new_m ≤ ((L / s) / (1 - m / s)) * Y_old_m := by
    have hdiv := (le_div_iff₀' hpos).mpr h1
    have heq : (L / s) * Y_old_m / (1 - m / s) = ((L / s) / (1 - m / s)) * Y_old_m := by ring
    linarith only [hdiv, heq]
  have hratio : (L / s) / (1 - m / s) = (L / m) / (r - 1) := by
    dsimp only [r]
    have hsm0 : s - m ≠ 0 := ne_of_gt (by linarith only [hms])
    field_simp [hm0, hs0, hsm0]
  have hmain : Y_new_m ≤ ((L / m) / (r - 1)) * Y_old_m := by
    rw [← hratio]
    exact h2
  refine ⟨hmain, ?_, ?_⟩
  · intro hL hYold
    have hLm : L / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith only [hL])
    have hcoeff : (L / m) / (r - 1) ≤ 2 / (r - 1) :=
      div_le_div_of_nonneg_right hLm (le_of_lt hr1)
    exact le_trans hmain (mul_le_mul_of_nonneg_right hcoeff hYold)
  · intro hs2 hL4 hYold
    have hr2 : r - 1 = 1 := by
      dsimp only [r]
      rw [hs2]
      field_simp [hm0]
      ring
    have hLm : L / m ≤ 4 := (div_le_iff₀ hm).mpr (by linarith only [hL4])
    rw [hr2, div_one] at hmain
    exact le_trans hmain (mul_le_mul_of_nonneg_right hLm hYold)

/-- **Route A, Theorem 1B (Three-Side Spatial Enlargement `Y_L(t_j) ≤ 64 u_j`):**
Iterating the J44 1-side enlargement (`≤ 4×` per side) across all 3 spatial sides
and using `log(1 + u) ≤ u` for `u ≥ 0` gives `Y_3 ≤ 64 * Y_0 ≤ 64 * u`. -/
theorem three_side_enlargement_64
    {Y0 Y1 Y2 Y3 u : ℝ}
    (hu : 0 ≤ u) (hY0 : Y0 ≤ Real.log (1 + u))
    (h1 : Y1 ≤ 4 * Y0) (h2 : Y2 ≤ 4 * Y1) (h3 : Y3 ≤ 4 * Y2) :
    Y3 ≤ 64 * Y0 ∧ Y3 ≤ 64 * u := by
  have h64 : Y3 ≤ 64 * Y0 := by linarith only [h1, h2, h3]
  have hlog : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith only [hu])
    linarith only [h]
  exact ⟨h64, by linarith only [h64, hY0, hlog]⟩

/-- **Route A, Theorem 1B (Exact 6-Line J44 Doubling Constant `< 70`):**
Certifies both:
1. `(exp(0.064) - 1) / 0.001 < 70` (matching `AUDIT_ROUTE_A.md` line 39: `66.0924 < 70`);
2. For every `u ∈ [0, 1/1000]`, `exp(64 * u) - 1 ≤ 70 * u`.
Proved purely from `Real.add_one_le_exp` (`1 - x ≤ exp(-x)`) with zero power series! -/
theorem j44_exp_64_constant :
    (Real.exp (64 / 1000 : ℝ) - 1) / (1 / 1000 : ℝ) < 70 ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 1000 → Real.exp (64 * u) - 1 ≤ 70 * u := by
  have hexp64 : Real.exp (64 / 1000 : ℝ) ≤ 125 / 117 := by
    have hneg := Real.add_one_le_exp (-(64 / 1000 : ℝ))
    have hpos : (0 : ℝ) < 1 - 64 / 1000 := by norm_num
    have heinv : Real.exp (-(64 / 1000 : ℝ)) = (Real.exp (64 / 1000 : ℝ))⁻¹ :=
      Real.exp_neg _
    rw [heinv] at hneg
    have h1 : (1 - 64 / 1000 : ℝ) ≤ (Real.exp (64 / 1000 : ℝ))⁻¹ := by
      linarith only [hneg]
    have h2 := inv_anti₀ hpos h1
    rw [inv_inv] at h2
    have hnum : (1 - 64 / 1000 : ℝ)⁻¹ = 125 / 117 := by norm_num
    linarith only [h2, hnum]
  constructor
  · linarith only [hexp64]
  · intro u hu0 hu1
    have h64u : 64 * u ≤ 64 / 1000 := by linarith only [hu1]
    have hexp_u : Real.exp (64 * u) ≤ 125 / 117 :=
      le_trans (Real.exp_le_exp.mpr h64u) hexp64
    -- Elementary inequality: exp(x) - 1 ≤ x * exp(x) (from 1 - x ≤ exp(-x) multiplied by exp(x))
    have hsub : Real.exp (64 * u) - 1 ≤ (64 * u) * Real.exp (64 * u) := by
      have hneg := Real.add_one_le_exp (-(64 * u))
      have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos (64 * u)))
      have hprod : Real.exp (-(64 * u)) * Real.exp (64 * u) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith only [hmul, hprod]
    have h64_nn : 0 ≤ 64 * u := by linarith only [hu0]
    have hbound : (64 * u) * Real.exp (64 * u) ≤ (64 * u) * (125 / 117) :=
      mul_le_mul_of_nonneg_left hexp_u h64_nn
    linarith only [hsub, hbound, hu0]

/-- **Route A, Theorem 1B (J44 Doubling Amplification & All-`L` Exponential Decay):**
Given nonnegative `u : ℕ → ℝ` with `4900 * u 0 ≤ 1` (hence `u 0 ≤ 1 / 4900 ≤ 1 / 1000`)
and doubling step `u j ≤ 1 / 1000 → u (j + 1) ≤ (exp(64 * u j) - 1)^2`:
1. For all `j : ℕ`, `u j ≤ 1 / 1000` and `4900 * u j ≤ (4900 * u 0) ^ (2 ^ j)`;
2. For every `j : ℕ`, `m > 0`, and `L > 0` with `zL_minus_1 ≤ (exp(64 * u j) - 1) ^ (L / (2 ^ j * m))`,
   we obtain the uniform-in-`L` decay `zL_minus_1 ≤ (4900 * u 0) ^ (L / m)`. -/
theorem j44_doubling_and_all_L_decay
    {u : ℕ → ℝ}
    (hu_nn : ∀ j, 0 ≤ u j)
    (hu0 : 4900 * u 0 ≤ 1)
    (hstep : ∀ j, u j ≤ 1 / 1000 → u (j + 1) ≤ (Real.exp (64 * u j) - 1) ^ 2) :
    (∀ j, u j ≤ 1 / 1000 ∧ 4900 * u j ≤ (4900 * u 0) ^ (2 ^ j)) ∧
    (∀ j : ℕ, ∀ m L zL_minus_1 : ℝ, 0 < m → 0 < L →
      zL_minus_1 ≤ (Real.exp (64 * u j) - 1) ^ (L / ((2 : ℝ) ^ j * m)) →
      zL_minus_1 ≤ (4900 * u 0) ^ (L / m)) := by
  have h70 := j44_exp_64_constant.2
  have hmain : ∀ j, u j ≤ 1 / 1000 ∧ 4900 * u j ≤ (4900 * u 0) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by linarith only [hu0], by simp⟩
    | succ k ih =>
      have hk_small : u k ≤ 1 / 1000 := ih.1
      have hk_rec : 4900 * u k ≤ (4900 * u 0) ^ (2 ^ k) := ih.2
      have hexp_le : Real.exp (64 * u k) - 1 ≤ 70 * u k := h70 (u k) (hu_nn k) hk_small
      have hexp_nn : 0 ≤ Real.exp (64 * u k) - 1 := by
        have hge : 1 ≤ Real.exp (64 * u k) := Real.one_le_exp (by linarith only [hu_nn k])
        linarith only [hge]
      have hsq : (Real.exp (64 * u k) - 1) ^ 2 ≤ (70 * u k) ^ 2 := by
        nlinarith only [hexp_le, hexp_nn, hu_nn k]
      have hnext : u (k + 1) ≤ 4900 * (u k) ^ 2 := by
        have hst := hstep k hk_small
        nlinarith only [hst, hsq]
      have h4900_next : 4900 * u (k + 1) ≤ (4900 * u k) ^ 2 := by
        nlinarith only [hnext]
      have hpow_le : (4900 * u k) ^ 2 ≤ ((4900 * u 0) ^ (2 ^ k)) ^ 2 := by
        have h49k_nn : 0 ≤ 4900 * u k := by linarith only [hu_nn k]
        nlinarith only [hk_rec, h49k_nn]
      have hpow_eq : ((4900 * u 0) ^ (2 ^ k)) ^ 2 = (4900 * u 0) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      have hrec_succ : 4900 * u (k + 1) ≤ (4900 * u 0) ^ (2 ^ (k + 1)) := by
        linarith only [h4900_next, hpow_le, hpow_eq]
      have hpow_le1 : (4900 * u 0) ^ (2 ^ (k + 1)) ≤ 1 :=
        pow_le_one₀ (by linarith only [hu_nn 0]) hu0
      exact ⟨by linarith only [hrec_succ, hpow_le1], hrec_succ⟩
  refine ⟨hmain, ?_⟩
  intro j m L zL_minus_1 hm hL hz
  have hj := hmain j
  have hexp_nn : 0 ≤ Real.exp (64 * u j) - 1 := by
    have hge : 1 ≤ Real.exp (64 * u j) := Real.one_le_exp (by linarith only [hu_nn j])
    linarith only [hge]
  have hbase : Real.exp (64 * u j) - 1 ≤ (4900 * u 0) ^ (2 ^ j) := by
    have h1 := h70 (u j) (hu_nn j) hj.1
    have h2 : 70 * u j ≤ 4900 * u j := by linarith only [hu_nn j]
    linarith only [h1, h2, hj.2]
  have hexp_pos : 0 ≤ L / ((2 : ℝ) ^ j * m) := by positivity
  have hrpow1 :
      (Real.exp (64 * u j) - 1) ^ (L / ((2 : ℝ) ^ j * m)) ≤
      ((4900 * u 0) ^ (2 ^ j)) ^ (L / ((2 : ℝ) ^ j * m)) :=
    Real.rpow_le_rpow hexp_nn hbase hexp_pos
  have hrpow2 :
      ((4900 * u 0) ^ (2 ^ j)) ^ (L / ((2 : ℝ) ^ j * m)) = (4900 * u 0) ^ (L / m) := by
    have h490_nn : 0 ≤ 4900 * u 0 := by linarith only [hu_nn 0]
    rw [← Real.rpow_natCast (4900 * u 0) (2 ^ j), ← Real.rpow_mul h490_nn]
    congr 1
    push_cast
    have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [h2j, hm0]
  linarith only [hz, hrpow1, hrpow2]

/-! ### Section 1.2: Theorem 2B.1 — Unconditional MI / Hellinger / TV / Schatten-4 Chain & TV Stability -/

/-- **Finite Discrete Hellinger-vs-TV Inequality (`H² ≤ TV`):**
For any finite probability vectors `p, q` on `s`,
`1 - ∑ √(p i * q i) ≤ (1/2) * ∑ |p i - q i|`. -/
theorem hellinger_le_tv_discrete
    {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsp : ∑ i ∈ s, p i = 1) (hsq : ∑ i ∈ s, q i = 1) :
    1 - ∑ i ∈ s, Real.sqrt (p i * q i) ≤ (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by
  have hpoint : ∀ i ∈ s, p i + q i - 2 * Real.sqrt (p i * q i) ≤ |p i - q i| := by
    intro i hi
    have hpi := hp i hi
    have hqi := hq i hi
    have hsq_id : p i + q i - 2 * Real.sqrt (p i * q i) =
        (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hpi, Real.sq_sqrt hqi, Real.sqrt_mul hpi]
      ring
    have habs_id : |p i - q i| =
        |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      have hdiff : p i - q i =
          (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
        nlinarith only [Real.sq_sqrt hpi, Real.sq_sqrt hqi]
      rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (q i)))]
    have hle : |Real.sqrt (p i) - Real.sqrt (q i)| ≤ Real.sqrt (p i) + Real.sqrt (q i) := by
      have h1 : 0 ≤ Real.sqrt (p i) := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.sqrt (q i) := Real.sqrt_nonneg _
      rw [abs_le]
      constructor <;> linarith only [h1, h2]
    rw [hsq_id, habs_id, ← sq_abs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hsum := Finset.sum_le_sum hpoint
  have hlhs :
      ∑ i ∈ s, (p i + q i - 2 * Real.sqrt (p i * q i)) =
      2 - 2 * ∑ i ∈ s, Real.sqrt (p i * q i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsp, hsq]
    ring
  linarith only [hsum, hlhs]

/-- **Finite Discrete Rényi-1/2 vs KL Divergence (`D_{1/2}(p ‖ q) ≤ D_KL(p ‖ q)`):**
For finite `p ≥ 0` (`∑ p = 1`) and `q > 0` on `s`, letting `B := ∑ √(p i * q i)`
and `KL := ∑ p i * log(p i / q i)`, unconditionally `-2 * log B ≤ KL` (with `0 < B`
certified directly from `exp(-KL/2) ≤ B`).
Proved in one pass via `Real.add_one_le_exp` without convexity imports (handling
zeros `p i = 0` seamlessly via `0 * log 0 = 0`). -/
theorem renyi_half_le_kl_discrete
    {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsp : ∑ i ∈ s, p i = 1) :
    -2 * Real.log (∑ i ∈ s, Real.sqrt (p i * q i)) ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  set B := ∑ i ∈ s, Real.sqrt (p i * q i)
  set KL := ∑ i ∈ s, p i * Real.log (p i / q i)
  set c := Real.exp (-KL / 2)
  have hc_pos : 0 < c := Real.exp_pos _
  have hterm : ∀ i ∈ s,
      p i * (1 - (1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2) ≤
        Real.sqrt (p i * q i) / c := by
    intro i hi
    rcases eq_or_lt_of_le (hp i hi) with hp0 | hp_pos
    · rw [← hp0]
      simp
    · have hqi := hq i hi
      have hdiv_pos : 0 < p i / q i := div_pos hp_pos hqi
      have hexp_id :
          Real.sqrt (p i * q i) / c =
            p i * Real.exp (-(1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2) := by
        have hsqrt : Real.sqrt (p i * q i) =
            p i * Real.exp (-(1 / 2 : ℝ) * Real.log (p i / q i)) := by
          have h1 : Real.exp (-(1 / 2 : ℝ) * Real.log (p i / q i)) =
              Real.sqrt (q i / p i) := by
            have hlog_inv : -(Real.log (p i / q i)) = Real.log (q i / p i) := by
              rw [← Real.log_inv, inv_div]
            rw [show -(1 / 2 : ℝ) * Real.log (p i / q i) =
                Real.log (q i / p i) * (1 / 2 : ℝ) by linarith only [hlog_inv]]
            rw [← Real.rpow_def_of_pos (div_pos hqi hp_pos), ← Real.sqrt_eq_rpow]
          rw [h1]
          have h2 : p i * Real.sqrt (q i / p i) = Real.sqrt (p i ^ 2 * (q i / p i)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hp_pos)]
          rw [h2]
          congr 1
          have hp0' : p i ≠ 0 := ne_of_gt hp_pos
          field_simp [hp0']
        rw [hsqrt, div_eq_mul_inv]
        dsimp only [c]
        rw [← Real.exp_neg, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hexp_id]
      have hlin := Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2)
      have hlin' : 1 - (1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2 ≤
          Real.exp (-(1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2) := by
        linarith only [hlin]
      exact mul_le_mul_of_nonneg_left hlin' (le_of_lt hp_pos)
  have hsum := Finset.sum_le_sum hterm
  have hlhs :
      ∑ i ∈ s, p i * (1 - (1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2) = 1 := by
    have hrew : ∀ i ∈ s,
        p i * (1 - (1 / 2 : ℝ) * Real.log (p i / q i) + KL / 2) =
          p i - (1 / 2 : ℝ) * (p i * Real.log (p i / q i)) + (KL / 2) * p i := by
      intro i _; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsp]
    dsimp only [KL]
    ring
  have hrhs : ∑ i ∈ s, Real.sqrt (p i * q i) / c = B / c := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [hlhs, hrhs] at hsum
  have hc_le_B : c ≤ B := (one_le_div hc_pos).mp hsum
  have hlog_le : -KL / 2 ≤ Real.log B := by
    have h := Real.log_le_log hc_pos hc_le_B
    rw [Real.log_exp] at h
    exact h
  linarith only [hlog_le]

/-- **Route A, Theorem 2B.1 (Unconditional 5-Term Schatten-4 / Schatten-∞ / Rényi-1/2 /
Hellinger / Mutual Information / TV Chain):**
On any finite product `sx × sy` with joint probability law `q(x, y) ≥ 0`, positive
marginals `μ₁(x) = ∑_y q(x, y) > 0`, `μ₂(y) = ∑_x q(x, y) > 0`, and singular values
`σ_k ≥ 0` (`k ∈ sg`) with top singular value `s₁ = σ k₁` satisfying the Rayleigh
variational lower bound `1 - H² = ⟨1_{μ₁}, M_q 1_{μ₂}⟩ ≤ s₁`:
`C_2 ≤ C_∞ ≤ D_{1/2} = -2 log(1 - H²) ≤ min(I_q, -2 log(1 - TV))`. -/
theorem schatten_mi_hellinger_tv_chain
    {ι κ γ : Type*} (sx : Finset ι) (sy : Finset κ) (sg : Finset γ)
    (q : ι → κ → ℝ) (σ : γ → ℝ) (k₁ : γ) (hk₁ : k₁ ∈ sg)
    (hq_nn : ∀ x ∈ sx, ∀ y ∈ sy, 0 ≤ q x y)
    (hq_sum : ∑ x ∈ sx, ∑ y ∈ sy, q x y = 1)
    (hμ₁_pos : ∀ x ∈ sx, 0 < ∑ y ∈ sy, q x y)
    (hμ₂_pos : ∀ y ∈ sy, 0 < ∑ x ∈ sx, q x y)
    (hσ_nn : ∀ k ∈ sg, 0 ≤ σ k)
    (hrayleigh : ∑ x ∈ sx, ∑ y ∈ sy,
        Real.sqrt (q x y * ((∑ y' ∈ sy, q x y') * (∑ x' ∈ sx, q x' y))) ≤ σ k₁)
    (hB_pos : 0 < ∑ x ∈ sx, ∑ y ∈ sy,
        Real.sqrt (q x y * ((∑ y' ∈ sy, q x y') * (∑ x' ∈ sx, q x' y)))) :
    let μ₁ := fun x => ∑ y ∈ sy, q x y
    let μ₂ := fun y => ∑ x ∈ sx, q x y
    let C_2 := -(1 / 2 : ℝ) * Real.log (∑ k ∈ sg, σ k ^ 4)
    let C_inf := -2 * Real.log (σ k₁)
    let H2 := 1 - ∑ x ∈ sx, ∑ y ∈ sy, Real.sqrt (q x y * (μ₁ x * μ₂ y))
    let D_half := -2 * Real.log (1 - H2)
    let I_q := ∑ x ∈ sx, ∑ y ∈ sy, q x y * Real.log (q x y / (μ₁ x * μ₂ y))
    let TV := (1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |q x y - μ₁ x * μ₂ y|
    C_2 ≤ C_inf ∧ C_inf ≤ D_half ∧ D_half ≤ I_q ∧
      (TV < 1 → D_half ≤ -2 * Real.log (1 - TV)) := by
  intro μ₁ μ₂ C_2 C_inf H2 D_half I_q TV
  set B := ∑ x ∈ sx, ∑ y ∈ sy, Real.sqrt (q x y * (μ₁ x * μ₂ y))
  have hs1_pos : 0 < σ k₁ := lt_of_lt_of_le hB_pos hrayleigh
  have h1mH2 : 1 - H2 = B := by dsimp only [H2, B]; ring
  -- Step 1: C_2 ≤ C_inf from s₁^4 ≤ ∑ σ_k^4
  have hC2_le_Cinf : C_2 ≤ C_inf := by
    have hsingle : σ k₁ ^ 4 ≤ ∑ k ∈ sg, σ k ^ 4 :=
      Finset.single_le_sum (fun k hk => pow_nonneg (hσ_nn k hk) 4) hk₁
    have hlog := Real.log_le_log (pow_pos hs1_pos 4) hsingle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    dsimp only [C_2, C_inf]
    linarith only [hlog]
  -- Step 2: C_inf ≤ D_half from B ≤ s₁
  have hCinf_le_Dhalf : C_inf ≤ D_half := by
    have hlog := Real.log_le_log hB_pos hrayleigh
    dsimp only [C_inf, D_half]
    rw [h1mH2]
    linarith only [hlog]
  -- Flatten sx ×ˢ sy to apply discrete Rényi-1/2 ≤ KL and H^2 ≤ TV
  let p_prod : ι × κ → ℝ := fun z => q z.1 z.2
  let m_prod : ι × κ → ℝ := fun z => μ₁ z.1 * μ₂ z.2
  have hp_nn : ∀ z ∈ sx ×ˢ sy, 0 ≤ p_prod z := by
    intro z hz
    rw [Finset.mem_product] at hz
    exact hq_nn z.1 hz.1 z.2 hz.2
  have hm_pos : ∀ z ∈ sx ×ˢ sy, 0 < m_prod z := by
    intro z hz
    rw [Finset.mem_product] at hz
    exact mul_pos (hμ₁_pos z.1 hz.1) (hμ₂_pos z.2 hz.2)
  have hp_sum : ∑ z ∈ sx ×ˢ sy, p_prod z = 1 := by
    rw [Finset.sum_product]
    exact hq_sum
  have hm_sum : ∑ z ∈ sx ×ˢ sy, m_prod z = 1 := by
    rw [Finset.sum_product]
    dsimp only [m_prod]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hμ₁_sum : ∑ x ∈ sx, μ₁ x = 1 := hq_sum
    have hμ₂_sum : ∑ y ∈ sy, μ₂ y = 1 := by
      dsimp only [μ₂]
      rw [Finset.sum_comm]
      exact hq_sum
    rw [hμ₁_sum, hμ₂_sum, mul_one]
  -- Step 3: D_half ≤ I_q
  have hDhalf_le_Iq : D_half ≤ I_q := by
    have hB_prod : ∑ z ∈ sx ×ˢ sy, Real.sqrt (p_prod z * m_prod z) = B := by
      rw [Finset.sum_product]
    have hKL_prod : ∑ z ∈ sx ×ˢ sy, p_prod z * Real.log (p_prod z / m_prod z) = I_q := by
      rw [Finset.sum_product]
    have hrenyi := renyi_half_le_kl_discrete (sx ×ˢ sy) p_prod m_prod hp_nn hm_pos hp_sum
    rw [hB_prod, hKL_prod] at hrenyi
    dsimp only [D_half]
    rw [h1mH2]
    exact hrenyi
  -- Step 4: TV < 1 → D_half ≤ -2 log(1 - TV)
  refine ⟨hC2_le_Cinf, hCinf_le_Dhalf, hDhalf_le_Iq, ?_⟩
  intro hTV_lt
  have hH2_le_TV : H2 ≤ TV := by
    have hhtv := hellinger_le_tv_discrete (sx ×ˢ sy) p_prod m_prod hp_nn
      (fun z hz => le_of_lt (hm_pos z hz)) hp_sum hm_sum
    rw [Finset.sum_product, Finset.sum_product] at hhtv
    exact hhtv
  have h1mTV_pos : 0 < 1 - TV := by linarith only [hTV_lt]
  have h1mTV_le : 1 - TV ≤ 1 - H2 := by linarith only [hH2_le_TV]
  have hlog := Real.log_le_log h1mTV_pos h1mTV_le
  dsimp only [D_half]
  linarith only [hlog]

/-- **Route A, Theorem 2B.1 (Marginal Projection TV Contraction):**
For any two finite joint arrays `q, qt` on `sx × sy`, both marginal TV distances are
bounded above by the joint TV distance `TV(q, qt)`. -/
theorem marginal_tv_contraction
    {ι κ : Type*} (sx : Finset ι) (sy : Finset κ) (q qt : ι → κ → ℝ) :
    (1 / 2 : ℝ) * ∑ x ∈ sx, |(∑ y ∈ sy, q x y) - (∑ y ∈ sy, qt x y)| ≤
      (1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |q x y - qt x y| ∧
    (1 / 2 : ℝ) * ∑ y ∈ sy, |(∑ x ∈ sx, q x y) - (∑ x ∈ sx, qt x y)| ≤
      (1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |q x y - qt x y| := by
  constructor
  · have h1 : ∀ x ∈ sx,
        |(∑ y ∈ sy, q x y) - (∑ y ∈ sy, qt x y)| ≤ ∑ y ∈ sy, |q x y - qt x y| := by
      intro x _
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum := Finset.sum_le_sum h1
    linarith only [hsum]
  · have h2 : ∀ y ∈ sy,
        |(∑ x ∈ sx, q x y) - (∑ x ∈ sx, qt x y)| ≤ ∑ x ∈ sx, |q x y - qt x y| := by
      intro y _
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum := Finset.sum_le_sum h2
    rw [Finset.sum_comm] at hsum
    linarith only [hsum]

/-- **Route A, Theorem 2B.1 (Product-Measure TV Subadditivity):**
For finite probability laws `μ₁, μ̃₁` on `sx` and `μ₂, μ̃₂` on `sy`,
`TV(μ₁ ⊗ μ₂, μ̃₁ ⊗ μ̃₂) ≤ TV(μ₁, μ̃₁) + TV(μ₂, μ̃₂)`. -/
theorem product_tv_le_sum_marginals
    {ι κ : Type*} (sx : Finset ι) (sy : Finset κ)
    (μ₁ μt₁ : ι → ℝ) (μ₂ μt₂ : κ → ℝ)
    (hμ₂_nn : ∀ y ∈ sy, 0 ≤ μ₂ y) (hμt₁_nn : ∀ x ∈ sx, 0 ≤ μt₁ x)
    (hμ₂_sum : ∑ y ∈ sy, μ₂ y = 1) (hμt₁_sum : ∑ x ∈ sx, μt₁ x = 1) :
    (1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |μ₁ x * μ₂ y - μt₁ x * μt₂ y| ≤
      (1 / 2 : ℝ) * ∑ x ∈ sx, |μ₁ x - μt₁ x| +
      (1 / 2 : ℝ) * ∑ y ∈ sy, |μ₂ y - μt₂ y| := by
  have hpoint : ∀ x ∈ sx, ∀ y ∈ sy,
      |μ₁ x * μ₂ y - μt₁ x * μt₂ y| ≤
        |μ₁ x - μt₁ x| * μ₂ y + μt₁ x * |μ₂ y - μt₂ y| := by
    intro x hx y hy
    have hid : μ₁ x * μ₂ y - μt₁ x * μt₂ y =
        (μ₁ x - μt₁ x) * μ₂ y + μt₁ x * (μ₂ y - μt₂ y) := by ring
    rw [hid]
    calc |(μ₁ x - μt₁ x) * μ₂ y + μt₁ x * (μ₂ y - μt₂ y)|
        ≤ |(μ₁ x - μt₁ x) * μ₂ y| + |μt₁ x * (μ₂ y - μt₂ y)| := abs_add_le _ _
      _ = |μ₁ x - μt₁ x| * |μ₂ y| + |μt₁ x| * |μ₂ y - μt₂ y| := by rw [abs_mul, abs_mul]
      _ = |μ₁ x - μt₁ x| * μ₂ y + μt₁ x * |μ₂ y - μt₂ y| := by
            rw [abs_of_nonneg (hμ₂_nn y hy), abs_of_nonneg (hμt₁_nn x hx)]
  have hsum :
      ∑ x ∈ sx, ∑ y ∈ sy, |μ₁ x * μ₂ y - μt₁ x * μt₂ y| ≤
      ∑ x ∈ sx, ∑ y ∈ sy, (|μ₁ x - μt₁ x| * μ₂ y + μt₁ x * |μ₂ y - μt₂ y|) :=
    Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hpoint x hx y hy))
  have hrhs :
      ∑ x ∈ sx, ∑ y ∈ sy, (|μ₁ x - μt₁ x| * μ₂ y + μt₁ x * |μ₂ y - μt₂ y|) =
      (∑ x ∈ sx, |μ₁ x - μt₁ x|) + (∑ y ∈ sy, |μ₂ y - μt₂ y|) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hμ₂_sum]
    simp_rw [mul_one]
    rw [← Finset.sum_mul, hμt₁_sum, one_mul]
  linarith only [hsum, hrhs]

/-- **Route A, Theorem 2B.1 (TV Openness / Stability of Coarse-Band Mixing):**
For any two finite joint probability laws `q, qt` on `sx × sy` with marginals
`(μ₁, μ₂)` and `(μ̃₁, μ̃₂)`:
`TV(q, μ₁ ⊗ μ₂) ≤ 3 * TV(q, qt) + TV(qt, μ̃₁ ⊗ μ̃₂)`. -/
theorem tv_mixing_stability
    {ι κ : Type*} (sx : Finset ι) (sy : Finset κ) (q qt : ι → κ → ℝ)
    (hq_nn : ∀ x ∈ sx, ∀ y ∈ sy, 0 ≤ q x y)
    (hqt_nn : ∀ x ∈ sx, ∀ y ∈ sy, 0 ≤ qt x y)
    (hq_sum : ∑ x ∈ sx, ∑ y ∈ sy, q x y = 1)
    (hqt_sum : ∑ x ∈ sx, ∑ y ∈ sy, qt x y = 1) :
    let μ₁ := fun x => ∑ y ∈ sy, q x y
    let μ₂ := fun y => ∑ x ∈ sx, q x y
    let μt₁ := fun x => ∑ y ∈ sy, qt x y
    let μt₂ := fun y => ∑ x ∈ sx, qt x y
    (1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |q x y - μ₁ x * μ₂ y| ≤
      3 * ((1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |q x y - qt x y|) +
      (1 / 2 : ℝ) * ∑ x ∈ sx, ∑ y ∈ sy, |qt x y - μt₁ x * μt₂ y| := by
  intro μ₁ μ₂ μt₁ μt₂
  have htri :
      ∑ x ∈ sx, ∑ y ∈ sy, |q x y - μ₁ x * μ₂ y| ≤
      ∑ x ∈ sx, ∑ y ∈ sy, |q x y - qt x y| +
      ∑ x ∈ sx, ∑ y ∈ sy, |qt x y - μt₁ x * μt₂ y| +
      ∑ x ∈ sx, ∑ y ∈ sy, |μ₁ x * μ₂ y - μt₁ x * μt₂ y| := by
    have hpt : ∀ x ∈ sx, ∀ y ∈ sy,
        |q x y - μ₁ x * μ₂ y| ≤
          |q x y - qt x y| + |qt x y - μt₁ x * μt₂ y| + |μ₁ x * μ₂ y - μt₁ x * μt₂ y| := by
      intro x _ y _
      have h1 := abs_sub_le (q x y) (qt x y) (μ₁ x * μ₂ y)
      have h2 := abs_sub_le (qt x y) (μt₁ x * μt₂ y) (μ₁ x * μ₂ y)
      rw [abs_sub_comm (μt₁ x * μt₂ y) (μ₁ x * μ₂ y)] at h2
      linarith only [h1, h2]
    have hs := Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hpt x hx y hy))
    simp_rw [Finset.sum_add_distrib] at hs
    exact hs
  have hμ₂_nn : ∀ y ∈ sy, 0 ≤ μ₂ y := fun y hy =>
    Finset.sum_nonneg (fun x hx => hq_nn x hx y hy)
  have hμt₁_nn : ∀ x ∈ sx, 0 ≤ μt₁ x := fun x hx =>
    Finset.sum_nonneg (fun y hy => hqt_nn x hx y hy)
  have hμ₂_sum : ∑ y ∈ sy, μ₂ y = 1 := by
    dsimp only [μ₂]; rw [Finset.sum_comm]; exact hq_sum
  have hμt₁_sum : ∑ x ∈ sx, μt₁ x = 1 := hqt_sum
  have hprod := product_tv_le_sum_marginals sx sy μ₁ μt₁ μ₂ μt₂ hμ₂_nn hμt₁_nn hμ₂_sum hμt₁_sum
  have hmarg := marginal_tv_contraction sx sy q qt
  linarith only [htri, hprod, hmarg.1, hmarg.2]

/-! ### Section 1.3: Theorems 2A.1 & 2A.3 (Patched `B = 9`) — $SO(3)$ Adjoint Bypass -/

/-- Exact character `(-1)^{⟨ω, e⟩}` on `𝔽₂³ ≅ (Fin 3 → Bool)`. -/
def z2Char (ω e : Fin 3 → Bool) : ℝ :=
  ∏ i : Fin 3, if (ω i && e i) then (-1 : ℝ) else 1

/-- **Route A, Theorem 2A.3 (Exact `𝔽₂³` Temporal-Twist Character Orthogonality):**
`∑_{ω ∈ 𝔽₂³} (-1)^{⟨ω, e⟩} = 8` if `e = 0`, and `0` otherwise. -/
theorem z2_cube_character_orthogonality (e : Fin 3 → Bool) :
    ∑ ω : Fin 3 → Bool, z2Char ω e =
      if e = (fun _ => false) then (8 : ℝ) else 0 := by
  have hfactor :
      ∑ ω : Fin 3 → Bool, z2Char ω e =
        ∏ i : Fin 3, ∑ b : Bool, (if (b && e i) then (-1 : ℝ) else 1) := by
    dsimp only [z2Char]
    symm
    exact Fintype.prod_sum (fun (i : Fin 3) (b : Bool) => if (b && e i) then (-1 : ℝ) else 1)
  rw [hfactor, Fin.prod_univ_three]
  simp only [Fintype.sum_bool, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : e 0 = false <;> by_cases h1 : e 1 = false <;> by_cases h2 : e 2 = false
  · have he : e = fun _ => false := by
      funext i; fin_cases i <;> assumption
    rw [if_pos he, h0, h1, h2]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h2 (congrFun h 2)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h2]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h1 (congrFun h 1)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h1]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h1 (congrFun h 1)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h1]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h0 (congrFun h 0)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h0]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h0 (congrFun h 0)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h0]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h0 (congrFun h 0)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h0]
    norm_num
  · have he : e ≠ fun _ => false := fun h => h0 (congrFun h 0)
    rw [if_neg he, Bool.eq_true_of_not_eq_false h0]
    norm_num

/-- **Route A, Theorem 2A.3 (Exact Adjoint Transfer Projection Identity):**
Averaging the 64 twisted-sector partition functions
`Z_{ω_s, ω_t} = ∑_e (-1)^{⟨ω_t, e⟩} Tr(P_e T_{ω_s}^L)` over `ω_t ∈ 𝔽₂³` projects
exactly onto the zero-electric-flux subspace `e = 0`:
`Z^* := (1/8) ∑_{ω_s, ω_t} Z_{ω_s, ω_t} = ∑_{ω_s} Tr(P_{elec=0} T_{ω_s}^L)`. -/
theorem adjoint_Zstar_projection_identity
    (T_elec : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ) :
    let Z_sector := fun ω_s ω_t => ∑ e : Fin 3 → Bool, z2Char ω_t e * T_elec ω_s e
    (1 / 8 : ℝ) * ∑ ω_s : Fin 3 → Bool, ∑ ω_t : Fin 3 → Bool, Z_sector ω_s ω_t =
      ∑ ω_s : Fin 3 → Bool, T_elec ω_s (fun _ => false) := by
  intro Z_sector
  have hinner : ∀ ω_s : Fin 3 → Bool,
      ∑ ω_t : Fin 3 → Bool, Z_sector ω_s ω_t = 8 * T_elec ω_s (fun _ => false) := by
    intro ω_s
    dsimp only [Z_sector]
    rw [Finset.sum_comm]
    have hrew : ∀ e : Fin 3 → Bool,
        ∑ ω_t : Fin 3 → Bool, z2Char ω_t e * T_elec ω_s e =
          (if e = (fun _ => false) then (8 : ℝ) else 0) * T_elec ω_s e := by
      intro e
      rw [← Finset.sum_mul, z2_cube_character_orthogonality]
    simp only [hrew, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum]
  ring

/-- **Route A, Theorem 2A.1 (Exact `Z_{K,0}` Single-Scale Error Prefactors `1152` and `72 k⁴`):**
Transfers the `WILSON_ADJOINT_PRESSURE.md` `36 ξ` log-error bound on `Z_{K,0}` directly
to `log P_n` (prefactor `36*(16 + 2*8) = 1152`) and `d_k(n)` (prefactor `36*(k^4 + k^4) = 72 k^4`). -/
theorem adjoint_ZK0_single_scale_errors
    {n k E lZ_2n lZK_2n lZ_n2n lZK_n2n lZ_n lZK_n lZ_kn lZK_kn : ℝ}
    (h2n : |lZ_2n - lZK_2n| ≤ 36 * (16 * n ^ 4 * E))
    (hn2n : |lZ_n2n - lZK_n2n| ≤ 36 * (8 * n ^ 4 * E))
    (hn : |lZ_n - lZK_n| ≤ 36 * (n ^ 4 * E))
    (hkn : |lZ_kn - lZK_kn| ≤ 36 * (k ^ 4 * n ^ 4 * E)) :
    |(lZ_2n - 2 * lZ_n2n) - (lZK_2n - 2 * lZK_n2n)| ≤ 1152 * n ^ 4 * E ∧
    |(k ^ 4 * lZ_n - lZ_kn) - (k ^ 4 * lZK_n - lZK_kn)| ≤ 72 * k ^ 4 * n ^ 4 * E := by
  constructor
  · have hid : (lZ_2n - 2 * lZ_n2n) - (lZK_2n - 2 * lZK_n2n) =
        (lZ_2n - lZK_2n) - 2 * (lZ_n2n - lZK_n2n) := by ring
    rw [hid]
    have htri := abs_sub (lZ_2n - lZK_2n) (2 * (lZ_n2n - lZK_n2n))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith only [htri, h2n, hn2n]
  · have hid : (k ^ 4 * lZ_n - lZ_kn) - (k ^ 4 * lZK_n - lZK_kn) =
        k ^ 4 * (lZ_n - lZK_n) - (lZ_kn - lZK_kn) := by ring
    rw [hid]
    have htri := abs_sub (k ^ 4 * (lZ_n - lZK_n)) (lZ_kn - lZK_kn)
    have hk4_nn : 0 ≤ k ^ 4 := by positivity
    rw [abs_mul, abs_of_nonneg hk4_nn] at htri
    have hmul := mul_le_mul_of_nonneg_left hn hk4_nn
    linarith only [htri, hmul, hkn]

/-- **Route A, Theorem 2A.3 (Zero-`log 8` Exact `Y_K` and `Θ_K` Error Bounds):**
On the three boxes `(t, n, n, n)`, `(2t, n, n, n)`, `(3t, n, n, n)` (`n = 2t`, volumes
`n⁴/2`, `n⁴`, `3n⁴/2`), exact volume accounting gives:
- `|Y^* - Y_K| ≤ 1548 * (2*(1/2) + 1) * n⁴ * E = 3096 * n⁴ * E`;
- `|Θ^* - Θ_K| ≤ 1548 * (1/2 + 3/2 + 2*1) * n⁴ * E = 6192 * n⁴ * E`
with **zero `log 8` error**. -/
theorem adjoint_YK_ThetaK_error_bounds
    {n E lZs1 lZs2 lZs3 lZK1 lZK2 lZK3 : ℝ}
    (h1 : |lZs1 - lZK1| ≤ 1548 * ((1 / 2 : ℝ) * n ^ 4 * E))
    (h2 : |lZs2 - lZK2| ≤ 1548 * (n ^ 4 * E))
    (h3 : |lZs3 - lZK3| ≤ 1548 * ((3 / 2 : ℝ) * n ^ 4 * E)) :
    let Y_star := 2 * lZs1 - lZs2
    let Y_K := 2 * lZK1 - lZK2
    let Theta_star := lZs1 + lZs3 - 2 * lZs2
    let Theta_K := lZK1 + lZK3 - 2 * lZK2
    |Y_star - Y_K| ≤ 3096 * n ^ 4 * E ∧
    |Theta_star - Theta_K| ≤ 6192 * n ^ 4 * E := by
  intro Y_star Y_K Theta_star Theta_K
  constructor
  · have hid : Y_star - Y_K = 2 * (lZs1 - lZK1) - (lZs2 - lZK2) := by
      dsimp only [Y_star, Y_K]; ring
    rw [hid]
    have htri := abs_sub (2 * (lZs1 - lZK1)) (lZs2 - lZK2)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith only [htri, h1, h2]
  · have hid : Theta_star - Theta_K =
        ((lZs1 - lZK1) + (lZs3 - lZK3)) - 2 * (lZs2 - lZK2) := by
      dsimp only [Theta_star, Theta_K]; ring
    rw [hid]
    have htri1 := abs_sub ((lZs1 - lZK1) + (lZs3 - lZK3)) (2 * (lZs2 - lZK2))
    have htri2 := abs_add_le (lZs1 - lZK1) (lZs3 - lZK3)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
    linarith only [htri1, htri2, h1, h2, h3]

/-- **Route A, Theorem 2A.3 (Red-Team Patched `B = 9` Trigger Implication & Confining Slack):**
Incorporates `AUDIT_ROUTE_A.md` Critical Patch 1 (`B = 8 → B = 9`, `B³ = 729`):
1. `Y_K + 3096 n⁴ E ≤ log 9 → Y^* ≤ log 9`;
2. `Θ_K + 6192 n⁴ E ≤ log(1 + e² / 729) → Θ^* ≤ log(1 + e² / 729)`;
3. Any confining spectrum with `Y^* = log 8 + δ` (`0 < δ ≤ log(9/8)`) strictly violates
   `Y^* ≤ log 8` yet satisfies the patched `B = 9` threshold `Y^* ≤ log 9`. -/
theorem adjoint_B9_trigger_implication
    {n E e Y_star Y_K Theta_star Theta_K : ℝ}
    (hYerr : |Y_star - Y_K| ≤ 3096 * n ^ 4 * E)
    (hTerr : |Theta_star - Theta_K| ≤ 6192 * n ^ 4 * E) :
    (Y_K + 3096 * n ^ 4 * E ≤ Real.log 9 → Y_star ≤ Real.log 9) ∧
    (Theta_K + 6192 * n ^ 4 * E ≤ Real.log (1 + e ^ 2 / 729) →
      Theta_star ≤ Real.log (1 + e ^ 2 / 729)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ Real.log (9 / 8 : ℝ) →
      Real.log 8 < Real.log 8 + δ ∧ Real.log 8 + δ ≤ Real.log 9) := by
  have hYub : Y_star - Y_K ≤ 3096 * n ^ 4 * E := (abs_le.mp hYerr).2
  have hTub : Theta_star - Theta_K ≤ 6192 * n ^ 4 * E := (abs_le.mp hTerr).2
  refine ⟨fun h => by linarith only [hYub, h], fun h => by linarith only [hTub, h], ?_⟩
  intro δ hδ0 hδ1
  have hlog_div : Real.log (9 / 8 : ℝ) = Real.log 9 - Real.log 8 :=
    Real.log_div (by norm_num) (by norm_num)
  exact ⟨by linarith only [hδ0], by linarith only [hδ1, hlog_div]⟩

/-! ### Section 1.4: Lemma 1.1 — Global Tangent-Entropy Lower Bound -/

/-- Elementary inequality `E / (1 + E) ≤ log(1 + E)` for all `E ≥ 0`. -/
theorem log_one_add_ge_div {E : ℝ} (hE : 0 ≤ E) :
    E / (1 + E) ≤ Real.log (1 + E) := by
  have h1E : 0 < 1 + E := by linarith only [hE]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1E)
  rw [Real.log_inv] at h
  have hid : 1 - (1 + E)⁻¹ = E / (1 + E) := by
    have hne : 1 + E ≠ 0 := ne_of_gt h1E
    field_simp [hne]
    ring
  linarith only [h, hid]

/-- Entropy-tangent function `φ(t) := t^{-γ} (1 + c log t)`. -/
def phi (γ c t : ℝ) : ℝ :=
  t ^ (-γ) * (1 + c * Real.log t)

/-- Exact first derivative `φ'(t) = t^{-γ - 1} (c - γ - c γ log t)`. -/
def phiDeriv (γ c t : ℝ) : ℝ :=
  t ^ (-γ - 1) * (c - γ - c * γ * Real.log t)

/-- Exact second derivative `φ''(t) = t^{-γ - 2} (c γ (γ + 1) log t + γ (γ + 1) - c (2 γ + 1))`. -/
def phiDeriv2 (γ c t : ℝ) : ℝ :=
  t ^ (-γ - 2) * (c * γ * (γ + 1) * Real.log t + γ * (γ + 1) - c * (2 * γ + 1))

private lemma hasDerivAt_phi {γ c t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi γ c) (phiDeriv γ c t) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-γ)) ((-γ) * t ^ (-γ - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have h2 : HasDerivAt (fun x : ℝ => 1 + c * Real.log x) (c * t⁻¹) t := by
    simpa using ((Real.hasDerivAt_log ht0).const_mul c).const_add 1
  have hprod := h1.mul h2
  convert hprod using 1
  dsimp only [phiDeriv]
  have hrpow : t ^ (-γ) * t⁻¹ = t ^ (-γ - 1) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
  calc t ^ (-γ - 1) * (c - γ - c * γ * Real.log t)
      = (-γ) * t ^ (-γ - 1) * (1 + c * Real.log t) + (t ^ (-γ - 1)) * c := by ring
    _ = (-γ) * t ^ (-γ - 1) * (1 + c * Real.log t) + t ^ (-γ) * (c * t⁻¹) := by
          rw [← hrpow]; ring

private lemma hasDerivAt_phiDeriv {γ c t : ℝ} (ht : 0 < t) :
    HasDerivAt (phiDeriv γ c) (phiDeriv2 γ c t) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-γ - 1)) ((-γ - 1) * t ^ (-γ - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have h2 : HasDerivAt (fun x : ℝ => c - γ - c * γ * Real.log x) (-(c * γ * t⁻¹)) t := by
    have hlog := (Real.hasDerivAt_log ht0).const_mul (c * γ)
    simpa [sub_eq_add_neg] using hlog.neg.const_add (c - γ)
  have hprod := h1.mul h2
  convert hprod using 1
  dsimp only [phiDeriv2]
  have hrpow1 : t ^ (-γ - 1 - 1) = t ^ (-γ - 2) := by congr 1; ring
  have hrpow2 : t ^ (-γ - 1) * t⁻¹ = t ^ (-γ - 2) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; ring
  rw [hrpow1]
  calc t ^ (-γ - 2) * (c * γ * (γ + 1) * Real.log t + γ * (γ + 1) - c * (2 * γ + 1))
      = (-γ - 1) * t ^ (-γ - 2) * (c - γ - c * γ * Real.log t) -
          (t ^ (-γ - 2)) * (c * γ) := by ring
    _ = (-γ - 1) * t ^ (-γ - 2) * (c - γ - c * γ * Real.log t) +
          t ^ (-γ - 1) * -(c * γ * t⁻¹) := by
          rw [← hrpow2]; ring

/-- **Route A, Lemma 1.1 (Global Tangent Dominance for `φ`, with Red-Team Concavity Polish):**
For `γ > 0`, `c > 0`, `T > 1`, if `T` lies in the convex region (`φ''(T) ≥ 0`, i.e.,
`c γ (γ + 1) log T + γ (γ + 1) - c (2 γ + 1) ≥ 0`) and the tangent line at `T` lies below
`φ(1) = 1` at `t = 1` (`φ(T) + φ'(T) * (1 - T) ≤ 1`), then the tangent line globally
minorizes `φ` on all of `[1, ∞)`:
`∀ t ≥ 1, φ(T) + φ'(T) * (t - T) ≤ φ(t)`.

Uses Red-Team's 1-line concave proof polish (`AUDIT_ROUTE_A.md` line 73): `g = φ - ℓ_T` is
convex on `[t_infl, ∞)` with `g(T) = g'(T) = 0` (so `g ≥ 0` on `[t_infl, ∞)`), and concave
on `[1, t_infl]` with `g(1) ≥ 0` and `g(t_infl) ≥ 0` (so `g ≥ 0` on `[1, t_infl]`). -/
theorem tangent_entropy_phi_global_lower
    {γ c T : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hT1 : 1 < T)
    (hT_infl : 0 ≤ c * γ * (γ + 1) * Real.log T + γ * (γ + 1) - c * (2 * γ + 1))
    (h1 : phi γ c T + phiDeriv γ c T * (1 - T) ≤ 1) :
    ∀ t : ℝ, 1 ≤ t → phi γ c T + phiDeriv γ c T * (t - T) ≤ phi γ c t := by
  set g : ℝ → ℝ := fun x => phi γ c x - (phi γ c T + phiDeriv γ c T * (x - T))
  set g' : ℝ → ℝ := fun x => phiDeriv γ c x - phiDeriv γ c T
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := by
    intro x hx
    have hphi := hasDerivAt_phi (γ := γ) (c := c) hx
    have hlin : HasDerivAt (fun y : ℝ => phi γ c T + phiDeriv γ c T * (y - T))
        (phiDeriv γ c T) x := by
      simpa using (((hasDerivAt_id x).sub_const T).const_mul (phiDeriv γ c T)).const_add
        (phi γ c T)
    exact hphi.sub hlin
  have hg'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g' (phiDeriv2 γ c x) x := by
    intro x hx
    exact (hasDerivAt_phiDeriv (γ := γ) (c := c) hx).sub_const (phiDeriv γ c T)
  have hgT : g T = 0 := by dsimp only [g]; ring
  have hg'T : g' T = 0 := by dsimp only [g']; ring
  have hg1 : 0 ≤ g 1 := by
    have hphi1 : phi γ c 1 = 1 := by
      dsimp only [phi]
      rw [Real.one_rpow, Real.log_one]
      ring
    dsimp only [g]
    rw [hphi1]
    linarith only [h1]
  -- Define inflection point t_infl = exp((c*(2*γ+1) - γ*(γ+1)) / (c*γ*(γ+1))) > 0
  set denom := c * γ * (γ + 1)
  have hdenom_pos : 0 < denom := by positivity
  set t_infl := Real.exp ((c * (2 * γ + 1) - γ * (γ + 1)) / denom)
  have ht_infl_pos : 0 < t_infl := Real.exp_pos _
  have hlog_infl : Real.log t_infl = (c * (2 * γ + 1) - γ * (γ + 1)) / denom :=
    Real.log_exp _
  have ht_infl_le_T : t_infl ≤ T := by
    have hlog_le : Real.log t_infl ≤ Real.log T := by
      rw [hlog_infl, div_le_iff₀ hdenom_pos]
      dsimp only [denom]
      linarith only [hT_infl]
    have h := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log ht_infl_pos, Real.exp_log (by linarith only [hT1])] at h
    exact h
  -- Helper: g(x) ≥ 0 for all x ≥ t_infl (convexity via monotone g' with g'(T) = 0)
  have hconvex_region : ∀ x : ℝ, t_infl ≤ x → 0 ≤ g x := by
    have hg'_mono : MonotoneOn g' (Set.Ici t_infl) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici t_infl)
      · intro x hx
        exact (hg'_deriv x (lt_of_lt_of_le ht_infl_pos hx)).continuousAt.continuousWithinAt
      · intro x hx
        have hxi : t_infl ≤ x := interior_subset hx
        exact (hg'_deriv x (lt_of_lt_of_le ht_infl_pos hxi)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi : t_infl ≤ x := interior_subset hx
        have hx_pos : 0 < x := lt_of_lt_of_le ht_infl_pos hxi
        rw [(hg'_deriv x hx_pos).deriv]
        dsimp only [phiDeriv2]
        have hpow_pos : 0 < x ^ (-γ - 2) := Real.rpow_pos_of_pos hx_pos _
        have hlog_ge : Real.log t_infl ≤ Real.log x := Real.log_le_log ht_infl_pos hxi
        have hlin_ge : 0 ≤ denom * Real.log x + γ * (γ + 1) - c * (2 * γ + 1) := by
          have hm := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hdenom_pos)
          have heq : denom * Real.log t_infl = c * (2 * γ + 1) - γ * (γ + 1) := by
            rw [hlog_infl]
            exact mul_div_cancel₀ _ (ne_of_gt hdenom_pos)
          linarith only [hm, heq]
        exact mul_nonneg (le_of_lt hpow_pos) hlin_ge
    intro x hx
    rcases le_total x T with hxT | hTx
    · -- On [t_infl, T], g' ≤ g'(T) = 0, so g is antitone, hence g(x) ≥ g(T) = 0
      have hanti : AntitoneOn g (Set.Icc t_infl T) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t_infl T)
        · intro y hy
          exact (hg_deriv y (lt_of_lt_of_le ht_infl_pos hy.1)).continuousAt.continuousWithinAt
        · intro y hy
          have hyi := interior_subset hy
          exact (hg_deriv y (lt_of_lt_of_le ht_infl_pos hyi.1)).differentiableAt.differentiableWithinAt
        · intro y hy
          have hyi := interior_subset hy
          have hy_pos : 0 < y := lt_of_lt_of_le ht_infl_pos hyi.1
          rw [(hg_deriv y hy_pos).deriv]
          have hle := hg'_mono hyi.1 ht_infl_le_T hyi.2
          linarith only [hle, hg'T]
      have hge := hanti ⟨hx, hxT⟩ ⟨ht_infl_le_T, le_rfl⟩ hxT
      linarith only [hge, hgT]
    · -- On [T, ∞), g' ≥ g'(T) = 0, so g is monotone, hence g(x) ≥ g(T) = 0
      have hmono : MonotoneOn g (Set.Ici T) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici T)
        · intro y hy
          exact (hg_deriv y (by linarith only [hT1, Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
        · intro y hy
          have hyi := interior_subset hy
          exact (hg_deriv y (by linarith only [hT1, Set.mem_Ici.mp hyi])).differentiableAt.differentiableWithinAt
        · intro y hy
          have hyi := interior_subset hy
          have hy_pos : 0 < y := by linarith only [hT1, Set.mem_Ici.mp hyi]
          rw [(hg_deriv y hy_pos).deriv]
          have hge := hg'_mono ht_infl_le_T (le_trans ht_infl_le_T hyi) hyi
          linarith only [hge, hg'T]
      have hge := hmono Set.self_mem_Ici hTx hTx
      linarith only [hge, hgT]
  -- Now prove g(t) ≥ 0 for every t ≥ 1
  intro t ht1
  suffices hgt : 0 ≤ g t by
    dsimp only [g] at hgt
    linarith only [hgt]
  rcases le_or_gt t_infl t with hge_infl | hlt_infl
  · exact hconvex_region t hge_infl
  · -- Here 1 ≤ t < t_infl, so g is concave on [1, t_infl] with g(1) ≥ 0 and g(t_infl) ≥ 0
    have h1_lt_infl : 1 < t_infl := lt_of_le_of_lt ht1 hlt_infl
    have hg_infl : 0 ≤ g t_infl := hconvex_region t_infl le_rfl
    have hconc : ConcaveOn ℝ (Set.Icc 1 t_infl) g := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc 1 t_infl)
      · intro x hx
        exact (hg_deriv x (by linarith only [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        have hxi := interior_subset hx
        exact (hg_deriv x (by linarith only [hxi.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        have hx_pos : 0 < x := by linarith only [hxi.1]
        have heq : deriv g =ᶠ[nhds x] g' := by
          filter_upwards [Ioi_mem_nhds hx_pos] with y hy
          exact (hg_deriv y hy).deriv
        have hd2 : HasDerivAt (deriv g) (phiDeriv2 γ c x) x :=
          (hg'_deriv x hx_pos).congr_of_eventuallyEq heq
        exact hd2.differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        have hx_pos : 0 < x := by linarith only [hxi.1]
        have heq : deriv g =ᶠ[nhds x] g' := by
          filter_upwards [Ioi_mem_nhds hx_pos] with y hy
          exact (hg_deriv y hy).deriv
        have hd2 : HasDerivAt (deriv g) (phiDeriv2 γ c x) x :=
          (hg'_deriv x hx_pos).congr_of_eventuallyEq heq
        change deriv (deriv g) x ≤ 0
        rw [hd2.deriv]
        dsimp only [phiDeriv2]
        have hpow_pos : 0 < x ^ (-γ - 2) := Real.rpow_pos_of_pos hx_pos _
        have hlog_le : Real.log x ≤ Real.log t_infl := Real.log_le_log hx_pos hxi.2
        have hlin_le : denom * Real.log x + γ * (γ + 1) - c * (2 * γ + 1) ≤ 0 := by
          have hm := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hdenom_pos)
          have heq' : denom * Real.log t_infl = c * (2 * γ + 1) - γ * (γ + 1) := by
            rw [hlog_infl]
            exact mul_div_cancel₀ _ (ne_of_gt hdenom_pos)
          linarith only [hm, heq']
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpow_pos) hlin_le
    set s := (t - 1) / (t_infl - 1)
    have hs_nn : 0 ≤ s := div_nonneg (by linarith only [ht1]) (by linarith only [h1_lt_infl])
    have hs_le1 : s ≤ 1 := (div_le_one (by linarith only [h1_lt_infl])).mpr (by linarith only [hlt_infl])
    have hcomb : (1 - s) • (1 : ℝ) + s • t_infl = t := by
      simp only [smul_eq_mul]
      dsimp only [s]
      have hne : t_infl - 1 ≠ 0 := ne_of_gt (by linarith only [h1_lt_infl])
      field_simp [hne]
      ring
    have hmem1 : (1 : ℝ) ∈ Set.Icc 1 t_infl := ⟨le_rfl, le_of_lt h1_lt_infl⟩
    have hmem2 : t_infl ∈ Set.Icc 1 t_infl := ⟨le_of_lt h1_lt_infl, le_rfl⟩
    have h1ms_nn : 0 ≤ 1 - s := by linarith only [hs_le1]
    have hcc := hconc.2 hmem1 hmem2 h1ms_nn hs_nn (by ring)
    rw [hcomb] at hcc
    simp only [smul_eq_mul] at hcc
    have hnonneg : 0 ≤ (1 - s) * g 1 + s * g t_infl := by
      have h1' : 0 ≤ (1 - s) * g 1 := mul_nonneg (by linarith only [hs_le1]) hg1
      have h2' : 0 ≤ s * g t_infl := mul_nonneg hs_nn hg_infl
      linarith only [h1', h2']
    linarith only [hnonneg, hcc]

/-- **Route A, Lemma 1.1 (Complete Finite-List Tangent-Entropy Lower Bound):**
Let `0 < a < u < r`, `γ = (r - u) / (u - a)`, `c = r / (u - a)`, `0 < ρ`. For any finite
spectral list `{w_j}_{j ∈ s} ⊂ (0, 1]` satisfying `∑ w_j^{a/r} ≤ B`, `0 < L ≤ ∑ w_j^{u/r}`,
`E := ∑ w_j < ρ`, and `T := B / L > 1` with `T ≥ t_infl`, `φ'(T) ≤ 0`, and
`φ(T) + φ'(T)(1 - T) ≤ 1`, the thermal Shannon entropy obeys:
`L * φ(T) / (1 + ρ) ≤ log(1 + E) + (1 / (1 + E)) * ∑ w_j log(1 / w_j)`. -/
theorem routeA_lem1_1_tangent_entropy_lower
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {a u r B L ρ : ℝ}
    (ha : 0 < a) (hau : a < u) (hur : u < r)
    (hL : 0 < L) (hρ : 0 < ρ)
    (hw_pos : ∀ j ∈ s, 0 < w j) (hw_le1 : ∀ j ∈ s, w j ≤ 1)
    (hB : ∑ j ∈ s, (w j) ^ (a / r) ≤ B)
    (hSu : L ≤ ∑ j ∈ s, (w j) ^ (u / r))
    (hE : ∑ j ∈ s, w j < ρ)
    (hT1 : 1 < B / L)
    (hT_infl : 0 ≤ (r / (u - a)) * ((r - u) / (u - a)) * (((r - u) / (u - a)) + 1) *
        Real.log (B / L) + ((r - u) / (u - a)) * (((r - u) / (u - a)) + 1) -
        (r / (u - a)) * (2 * ((r - u) / (u - a)) + 1))
    (hT_dec : phiDeriv ((r - u) / (u - a)) (r / (u - a)) (B / L) ≤ 0)
    (hT_at1 : phi ((r - u) / (u - a)) (r / (u - a)) (B / L) +
        phiDeriv ((r - u) / (u - a)) (r / (u - a)) (B / L) * (1 - B / L) ≤ 1) :
    let γ := (r - u) / (u - a)
    let c := r / (u - a)
    let E := ∑ j ∈ s, w j
    L * phi γ c (B / L) / (1 + ρ) ≤
      Real.log (1 + E) + (1 / (1 + E)) * ∑ j ∈ s, w j * Real.log (1 / w j) := by
  intro γ c E
  have hr : 0 < r := lt_trans (lt_trans ha hau) hur
  have hua : 0 < u - a := by linarith only [hau]
  have hru : 0 < r - u := by linarith only [hur]
  have hγ : 0 < γ := div_pos hru hua
  have hc : 0 < c := div_pos hr hua
  set T := B / L
  set S_u := ∑ j ∈ s, (w j) ^ (u / r)
  have hSu_pos : 0 < S_u := lt_of_lt_of_le hL hSu
  set t : ι → ℝ := fun j => (w j) ^ (-(u - a) / r)
  -- Key per-term identities for j ∈ s
  have ht_ge1 : ∀ j ∈ s, 1 ≤ t j := by
    intro j hj
    dsimp only [t]
    have hexp_neg : -(u - a) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hua]) (le_of_lt hr)
    have hle := Real.rpow_le_rpow_of_nonpos (hw_pos j hj) (hw_le1 j hj) hexp_neg
    rw [Real.one_rpow] at hle
    exact hle
  have ht_mul : ∀ j ∈ s, (w j) ^ (u / r) * t j = (w j) ^ (a / r) := by
    intro j hj
    dsimp only [t]
    rw [← Real.rpow_add (hw_pos j hj)]
    congr 1
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp [hr0]
    ring
  have ht_phi : ∀ j ∈ s,
      (w j) ^ (u / r) * phi γ c (t j) = w j + w j * Real.log (1 / w j) := by
    intro j hj
    have hwj := hw_pos j hj
    dsimp only [phi, t]
    rw [← Real.rpow_mul (le_of_lt hwj), Real.log_rpow hwj]
    have hexp : -(u - a) / r * -γ = (r - u) / r := by
      dsimp only [γ]
      have hua0 : u - a ≠ 0 := ne_of_gt hua
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp [hua0, hr0]
    have hc_log : c * (-(u - a) / r * Real.log (w j)) = Real.log (1 / w j) := by
      dsimp only [c]
      rw [one_div, Real.log_inv]
      have hua0 : u - a ≠ 0 := ne_of_gt hua
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp [hua0, hr0]
    rw [hexp, hc_log, ← mul_assoc, ← Real.rpow_add hwj]
    have hsum1 : u / r + (r - u) / r = 1 := by
      have hr0 : r ≠ 0 := ne_of_gt hr
      field_simp [hr0]; ring
    rw [hsum1, Real.rpow_one]
    ring
  -- Global tangent lower bound at each t j
  have htan := tangent_entropy_phi_global_lower hγ hc hT1 hT_infl hT_at1
  have hpoint : ∀ j ∈ s,
      (w j) ^ (u / r) * (phi γ c T + phiDeriv γ c T * (t j - T)) ≤
        w j + w j * Real.log (1 / w j) := by
    intro j hj
    rw [← ht_phi j hj]
    exact mul_le_mul_of_nonneg_left (htan (t j) (ht_ge1 j hj))
      (le_of_lt (Real.rpow_pos_of_pos (hw_pos j hj) _))
  have hsum := Finset.sum_le_sum hpoint
  have hlhs_sum :
      ∑ j ∈ s, (w j) ^ (u / r) * (phi γ c T + phiDeriv γ c T * (t j - T)) =
        S_u * phi γ c T + phiDeriv γ c T * ((∑ j ∈ s, (w j) ^ (a / r)) - T * S_u) := by
    have hrew : ∀ j ∈ s,
        (w j) ^ (u / r) * (phi γ c T + phiDeriv γ c T * (t j - T)) =
          (w j) ^ (u / r) * phi γ c T +
            phiDeriv γ c T * ((w j) ^ (a / r) - T * (w j) ^ (u / r)) := by
      intro j hj
      have hm := ht_mul j hj
      rw [← hm]
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlhs_sum, Finset.sum_add_distrib] at hsum
  -- Since ∑ w_j^{a/r} ≤ B = T * L ≤ T * S_u and φ'(T) ≤ 0, the derivative term is ≥ 0!
  have hB_le_TSu : ∑ j ∈ s, (w j) ^ (a / r) ≤ T * S_u := by
    have hTL : T * L = B := div_mul_cancel₀ B (ne_of_gt hL)
    have hT_pos : 0 < T := lt_trans zero_lt_one hT1
    have h1 : T * L ≤ T * S_u := mul_le_mul_of_nonneg_left hSu (le_of_lt hT_pos)
    linarith only [hB, hTL, h1]
  have hderiv_nn : 0 ≤ phiDeriv γ c T * ((∑ j ∈ s, (w j) ^ (a / r)) - T * S_u) :=
    mul_nonneg_of_nonpos_of_nonpos hT_dec (by linarith only [hB_le_TSu])
  have hphi_nn : 0 ≤ phi γ c T := by
    dsimp only [phi]
    have hT_pos : 0 < T := lt_trans zero_lt_one hT1
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (le_of_lt hT1)
    have hpow : 0 ≤ T ^ (-γ) := le_of_lt (Real.rpow_pos_of_pos hT_pos _)
    have hpar : 0 ≤ 1 + c * Real.log T := by nlinarith only [hc, hlogT]
    exact mul_nonneg hpow hpar
  have hLphi_le : L * phi γ c T ≤ E + ∑ j ∈ s, w j * Real.log (1 / w j) := by
    have hLS := mul_le_mul_of_nonneg_right hSu hphi_nn
    linarith only [hsum, hderiv_nn, hLS]
  -- Divide by (1 + E) < (1 + ρ) and use E / (1 + E) ≤ log(1 + E)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg (fun j hj => le_of_lt (hw_pos j hj))
  have h1E_pos : 0 < 1 + E := by linarith only [hE_nn]
  have h1ρ_pos : 0 < 1 + ρ := by linarith only [hρ]
  have hdiv1 : L * phi γ c T / (1 + ρ) ≤ L * phi γ c T / (1 + E) :=
    div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hL) hphi_nn) h1E_pos (by linarith only [hE])
  have hdiv2 :
      L * phi γ c T / (1 + E) ≤
        (E + ∑ j ∈ s, w j * Real.log (1 / w j)) / (1 + E) :=
    div_le_div_of_nonneg_right hLphi_le (le_of_lt h1E_pos)
  have hsplit :
      (E + ∑ j ∈ s, w j * Real.log (1 / w j)) / (1 + E) =
        E / (1 + E) + (1 / (1 + E)) * ∑ j ∈ s, w j * Real.log (1 / w j) := by
    ring
  have hlogE := log_one_add_ge_div hE_nn
  linarith only [hdiv1, hdiv2, hsplit, hlogE]

/-! ============================================================================
    PART II: ROUTE D WAVE 2 (`route_d_rg_bridge/WAVE2_ATTACK.md` + `WAVE2_REDTEAM.md`)
    ============================================================================ -/

/-! ### Section 2.1: Theorem W2-1A — Zero-Loss AM–GM Dirichlet Symmetrization -/

/-- **Route D Wave 2, Theorem W2-1A (Exact Finite Jump-Generator Energy Identity):**
For any finite state space `s`, symmetric jump kernel `J(X, Y) = J(Y, X)`, and functions
`a, b, F : α → ℝ`, defining `(L_J ϕ)(X) := ∑_{Y ∈ s} (ϕ(Y) - ϕ(X)) J(X, Y)`, the diagonal
terms cancel identically (`-1 + 2 - 1 = 0`) and yield the exact quadratic form:
`∑_X [(L_J a)(X) b(X) F(X)² - 2 a(X) F(X) L_J(b F)(X) + a(X) F(X)² (L_J b)(X)]`
`= ∑_{X, Y} a(X) b(Y) (F(X) - F(Y))² J(X, Y)`. -/
theorem finite_jump_generator_energy_identity
    {α : Type*} (s : Finset α) (J : α → α → ℝ) (a b F : α → ℝ)
    (hJ_sym : ∀ X ∈ s, ∀ Y ∈ s, J X Y = J Y X) :
    let L := fun (ϕ : α → ℝ) (X : α) => ∑ Y ∈ s, (ϕ Y - ϕ X) * J X Y
    ∑ X ∈ s, ((L a X) * b X * F X ^ 2 - 2 * a X * F X * (L (fun Y => b Y * F Y) X) +
        a X * F X ^ 2 * (L b X)) =
      ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * (F X - F Y) ^ 2 * J X Y := by
  intro L
  -- Expand each of the three sums into double sums over (X, Y) ∈ s × s
  have h1 :
      ∑ X ∈ s, (L a X) * b X * F X ^ 2 =
        ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * F Y ^ 2 * J X Y -
        ∑ X ∈ s, ∑ Y ∈ s, a X * b X * F X ^ 2 * J X Y := by
    have hr : ∀ X ∈ s, (L a X) * b X * F X ^ 2 =
        ∑ Y ∈ s, a Y * b X * F X ^ 2 * J X Y -
        ∑ Y ∈ s, a X * b X * F X ^ 2 * J X Y := by
      intro X _
      dsimp only [L]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun Y _ => ?_)
      ring
    rw [Finset.sum_congr rfl hr, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X hX => Finset.sum_congr rfl (fun Y hY => ?_))
    rw [hJ_sym Y hY X hX]
  have h2 :
      ∑ X ∈ s, 2 * a X * F X * (L (fun Y => b Y * F Y) X) =
        ∑ X ∈ s, ∑ Y ∈ s, 2 * a X * b Y * F X * F Y * J X Y -
        ∑ X ∈ s, ∑ Y ∈ s, 2 * a X * b X * F X ^ 2 * J X Y := by
    have hr : ∀ X ∈ s, 2 * a X * F X * (L (fun Y => b Y * F Y) X) =
        ∑ Y ∈ s, 2 * a X * b Y * F X * F Y * J X Y -
        ∑ Y ∈ s, 2 * a X * b X * F X ^ 2 * J X Y := by
      intro X _
      dsimp only [L]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun Y _ => ?_)
      ring
    rw [Finset.sum_congr rfl hr, Finset.sum_sub_distrib]
  have h3 :
      ∑ X ∈ s, a X * F X ^ 2 * (L b X) =
        ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * F X ^ 2 * J X Y -
        ∑ X ∈ s, ∑ Y ∈ s, a X * b X * F X ^ 2 * J X Y := by
    have hr : ∀ X ∈ s, a X * F X ^ 2 * (L b X) =
        ∑ Y ∈ s, a X * b Y * F X ^ 2 * J X Y -
        ∑ Y ∈ s, a X * b X * F X ^ 2 * J X Y := by
      intro X _
      dsimp only [L]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun Y _ => ?_)
      ring
    rw [Finset.sum_congr rfl hr, Finset.sum_sub_distrib]
  -- Combine: diagonal terms cancel (-1 + 2 - 1 = 0)!
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
  have hdiag :
      ∑ X ∈ s, ∑ Y ∈ s, 2 * a X * b X * F X ^ 2 * J X Y =
        2 * ∑ X ∈ s, ∑ Y ∈ s, a X * b X * F X ^ 2 * J X Y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    ring
  have hoff :
      ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * (F X - F Y) ^ 2 * J X Y =
        ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * F Y ^ 2 * J X Y -
        ∑ X ∈ s, ∑ Y ∈ s, 2 * a X * b Y * F X * F Y * J X Y +
        ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * F X ^ 2 * J X Y := by
    have hr : ∀ X ∈ s, ∀ Y ∈ s,
        a X * b Y * (F X - F Y) ^ 2 * J X Y =
          a X * b Y * F Y ^ 2 * J X Y - 2 * a X * b Y * F X * F Y * J X Y +
          a X * b Y * F X ^ 2 * J X Y := by
      intro X _ Y _; ring
    rw [Finset.sum_congr rfl (fun X hX => Finset.sum_congr rfl (fun Y hY => hr X hX Y hY))]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hdiag, hoff]

/-- **Route D Wave 2, Theorem W2-1A (Exact Symmetrization Identity):**
For symmetric `J(X, Y) = J(Y, X)`,
`(1 / lam) ∑_{X,Y} a(X) b(Y) (F(X) - F(Y))² J(X, Y)`
`= (1 / (2 lam)) ∑_{X,Y} (a(X) b(Y) + a(Y) b(X)) (F(X) - F(Y))² J(X, Y)`. -/
theorem amgm_dirichlet_symmetrization_identity
    {α : Type*} (s : Finset α) (J : α → α → ℝ) (a b F : α → ℝ) (lam : ℝ)
    (hJ_sym : ∀ X ∈ s, ∀ Y ∈ s, J X Y = J Y X) :
    (1 / lam) * ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * (F X - F Y) ^ 2 * J X Y =
      (1 / (2 * lam)) * ∑ X ∈ s, ∑ Y ∈ s,
        (a X * b Y + a Y * b X) * (F X - F Y) ^ 2 * J X Y := by
  have hswap :
      ∑ X ∈ s, ∑ Y ∈ s, a Y * b X * (F X - F Y) ^ 2 * J X Y =
        ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * (F X - F Y) ^ 2 * J X Y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X hX => Finset.sum_congr rfl (fun Y hY => ?_))
    rw [hJ_sym Y hY X hX]
    ring
  have hsplit :
      ∑ X ∈ s, ∑ Y ∈ s, (a X * b Y + a Y * b X) * (F X - F Y) ^ 2 * J X Y =
        ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * (F X - F Y) ^ 2 * J X Y +
        ∑ X ∈ s, ∑ Y ∈ s, a Y * b X * (F X - F Y) ^ 2 * J X Y := by
    have hr : ∀ X ∈ s, ∀ Y ∈ s,
        (a X * b Y + a Y * b X) * (F X - F Y) ^ 2 * J X Y =
          a X * b Y * (F X - F Y) ^ 2 * J X Y + a Y * b X * (F X - F Y) ^ 2 * J X Y := by
      intro _ _ _ _; ring
    rw [Finset.sum_congr rfl (fun X hX => Finset.sum_congr rfl (fun Y hY => hr X hX Y hY))]
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit, hswap]
  ring

/-- **Route D Wave 2, Theorem W2-1A (Zero-Loss AM–GM Dirichlet Symmetrization Inequality):**
For nonnegative symmetric jump kernel `J(X, Y) = J(Y, X) ≥ 0`, nonnegative weights
`a(X), b(X) ≥ 0`, `lam > 0`, and `π(X) := (a(X) * b(X)) / lam`:
`∑_{X,Y} √(π(X) π(Y)) (F(X) - F(Y))² J(X, Y) ≤ (1 / lam) ∑_{X,Y} a(X) b(Y) (F(X) - F(Y))² J(X, Y)`
with exact constant `1` (zero `e^{-5}` loss, matching Red-Team's `WAVE2_REDTEAM.md` patch!). -/
theorem amgm_dirichlet_symmetrization
    {α : Type*} (s : Finset α) (J : α → α → ℝ) (a b F : α → ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ X ∈ s, 0 ≤ a X) (hb : ∀ X ∈ s, 0 ≤ b X)
    (hJ_nn : ∀ X ∈ s, ∀ Y ∈ s, 0 ≤ J X Y)
    (hJ_sym : ∀ X ∈ s, ∀ Y ∈ s, J X Y = J Y X) :
    let pi_w := fun X => (a X * b X) / lam
    ∑ X ∈ s, ∑ Y ∈ s, Real.sqrt (pi_w X * pi_w Y) * (F X - F Y) ^ 2 * J X Y ≤
      (1 / lam) * ∑ X ∈ s, ∑ Y ∈ s, a X * b Y * (F X - F Y) ^ 2 * J X Y := by
  intro pi_w
  rw [amgm_dirichlet_symmetrization_identity s J a b F lam hJ_sym]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun X hX => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun Y hY => ?_)
  have haX := ha X hX
  have hbX := hb X hX
  have haY := ha Y hY
  have hbY := hb Y hY
  have h1 : 0 ≤ a X * b Y := mul_nonneg haX hbY
  have h2 : 0 ≤ a Y * b X := mul_nonneg haY hbX
  -- Pointwise AM-GM: √(pi_w X * pi_w Y) ≤ (a X * b Y + a Y * b X) / (2 * lam)
  have hamgm : Real.sqrt (pi_w X * pi_w Y) ≤ (a X * b Y + a Y * b X) / (2 * lam) := by
    have hprod : pi_w X * pi_w Y = ((a X * b Y) * (a Y * b X)) / lam ^ 2 := by
      dsimp only [pi_w]; ring
    rw [hprod, Real.sqrt_div (mul_nonneg h1 h2), Real.sqrt_sq (le_of_lt hlam)]
    have hsq_nn : 0 ≤ (Real.sqrt (a X * b Y) - Real.sqrt (a Y * b X)) ^ 2 := sq_nonneg _
    have h2ab : 2 * Real.sqrt ((a X * b Y) * (a Y * b X)) ≤ a X * b Y + a Y * b X := by
      rw [Real.sqrt_mul h1]
      nlinarith only [hsq_nn, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hdiv := div_le_div_of_nonneg_right h2ab (by positivity : (0 : ℝ) ≤ 2 * lam)
    have hlhs_eq :
        2 * Real.sqrt (a X * b Y * (a Y * b X)) / (2 * lam) =
          Real.sqrt (a X * b Y * (a Y * b X)) / lam := by
      have hlam0 : lam ≠ 0 := ne_of_gt hlam
      field_simp [hlam0]
    linarith only [hdiv, hlhs_eq]
  have hfac_nn : 0 ≤ (F X - F Y) ^ 2 * J X Y :=
    mul_nonneg (sq_nonneg _) (hJ_nn X hX Y hY)
  have hstep := mul_le_mul_of_nonneg_right hamgm hfac_nn
  have heq_l :
      Real.sqrt (pi_w X * pi_w Y) * (F X - F Y) ^ 2 * J X Y =
        Real.sqrt (pi_w X * pi_w Y) * ((F X - F Y) ^ 2 * J X Y) := by ring
  have heq_r :
      1 / (2 * lam) * ((a X * b Y + a Y * b X) * (F X - F Y) ^ 2 * J X Y) =
        (a X * b Y + a Y * b X) / (2 * lam) * ((F X - F Y) ^ 2 * J X Y) := by ring
  linarith only [hstep, heq_l, heq_r]

/-! ### Section 2.2: Theorem W2-1B — Global Amos–Segura / Relativistic Operator Bound Algebra -/

/-- **Route D Wave 2, Theorem W2-1B (Exact Relativistic Gap Rationalization):**
For all `b : ℝ` and `lam ≥ 0`:
`√(b² + 1 + lam) - √(b² + 1) = lam / (√(b² + 1 + lam) + √(b² + 1))`. -/
theorem relativistic_gap_rationalization {b lam : ℝ} (hlam : 0 ≤ lam) :
    Real.sqrt (b ^ 2 + 1 + lam) - Real.sqrt (b ^ 2 + 1) =
      lam / (Real.sqrt (b ^ 2 + 1 + lam) + Real.sqrt (b ^ 2 + 1)) := by
  have h1 : 0 < b ^ 2 + 1 := by positivity
  have h2 : 0 < b ^ 2 + 1 + lam := by linarith only [h1, hlam]
  have hden_pos : 0 < Real.sqrt (b ^ 2 + 1 + lam) + Real.sqrt (b ^ 2 + 1) := by positivity
  rw [eq_div_iff (ne_of_gt hden_pos)]
  nlinarith only [Real.sq_sqrt (le_of_lt h2), Real.sq_sqrt (le_of_lt h1)]

/-- **Route D Wave 2, Theorem W2-1B (Monotonicity, Antitonicity & Two-Sided Sandwich):**
For `b > 0`, `0 ≤ lam₁`, `0 < b₁ ≤ b₂`:
1. Nonnegativity: `0 ≤ √(b² + 1 + lam₁) - √(b² + 1)`;
2. Strict monotonicity in `λ`: `lam₁ < lam₂ → √(b² + 1 + lam₁) - √(b² + 1) < √(b² + 1 + lam₂) - √(b² + 1)`;
3. Antitonicity in `b`: `√(b₂² + 1 + lam₁) - √(b₂² + 1) ≤ √(b₁² + 1 + lam₁) - √(b₁² + 1)`;
4. Two-sided relativistic-to-Laplacian sandwich:
   `lam₁ / (2 √(b² + 1 + lam₁)) ≤ √(b² + 1 + lam₁) - √(b² + 1) ≤ lam₁ / (2 √(b² + 1))`. -/
theorem relativistic_gap_properties
    {b b₁ b₂ lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    (0 ≤ Real.sqrt (b ^ 2 + 1 + lam₁) - Real.sqrt (b ^ 2 + 1)) ∧
    (lam₁ < lam₂ →
      Real.sqrt (b ^ 2 + 1 + lam₁) - Real.sqrt (b ^ 2 + 1) <
        Real.sqrt (b ^ 2 + 1 + lam₂) - Real.sqrt (b ^ 2 + 1)) ∧
    (Real.sqrt (b₂ ^ 2 + 1 + lam₁) - Real.sqrt (b₂ ^ 2 + 1) ≤
      Real.sqrt (b₁ ^ 2 + 1 + lam₁) - Real.sqrt (b₁ ^ 2 + 1)) ∧
    (lam₁ / (2 * Real.sqrt (b ^ 2 + 1 + lam₁)) ≤
        Real.sqrt (b ^ 2 + 1 + lam₁) - Real.sqrt (b ^ 2 + 1) ∧
      Real.sqrt (b ^ 2 + 1 + lam₁) - Real.sqrt (b ^ 2 + 1) ≤
        lam₁ / (2 * Real.sqrt (b ^ 2 + 1))) := by
  have hsq_le : Real.sqrt (b ^ 2 + 1) ≤ Real.sqrt (b ^ 2 + 1 + lam₁) :=
    Real.sqrt_le_sqrt (by linarith only [hlam₁])
  refine ⟨by linarith only [hsq_le], ?_, ?_, ?_⟩
  · intro hlt
    have hpos : 0 < b ^ 2 + 1 + lam₂ := by nlinarith only [sq_nonneg b, hlam₁, hlt]
    have hs : Real.sqrt (b ^ 2 + 1 + lam₁) < Real.sqrt (b ^ 2 + 1 + lam₂) :=
      Real.sqrt_lt_sqrt (by nlinarith only [sq_nonneg b, hlam₁]) (by linarith only [hlt])
    linarith only [hs]
  · rw [relativistic_gap_rationalization hlam₁, relativistic_gap_rationalization hlam₁]
    have hsq12 : b₁ ^ 2 ≤ b₂ ^ 2 := by nlinarith only [hb₁, hb₁₂]
    have hden1 : 0 < Real.sqrt (b₁ ^ 2 + 1 + lam₁) + Real.sqrt (b₁ ^ 2 + 1) := by
      have ha : 0 < b₁ ^ 2 + 1 := by positivity
      have hb : 0 < b₁ ^ 2 + 1 + lam₁ := by linarith only [ha, hlam₁]
      positivity
    have hden_le :
        Real.sqrt (b₁ ^ 2 + 1 + lam₁) + Real.sqrt (b₁ ^ 2 + 1) ≤
          Real.sqrt (b₂ ^ 2 + 1 + lam₁) + Real.sqrt (b₂ ^ 2 + 1) := by
      have s1 := Real.sqrt_le_sqrt (by linarith only [hsq12] : b₁ ^ 2 + 1 + lam₁ ≤ b₂ ^ 2 + 1 + lam₁)
      have s2 := Real.sqrt_le_sqrt (by linarith only [hsq12] : b₁ ^ 2 + 1 ≤ b₂ ^ 2 + 1)
      linarith only [s1, s2]
    exact div_le_div_of_nonneg_left hlam₁ hden1 hden_le
  · rw [relativistic_gap_rationalization hlam₁]
    have ha : 0 < Real.sqrt (b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < Real.sqrt (b ^ 2 + 1 + lam₁) := Real.sqrt_pos.mpr (by
      have : 0 < b ^ 2 + 1 := by positivity
      linarith only [this, hlam₁])
    constructor
    · exact div_le_div_of_nonneg_left hlam₁ (by linarith only [ha, hb]) (by linarith only [hsq_le])
    · exact div_le_div_of_nonneg_left hlam₁ (by linarith only [ha]) (by linarith only [hsq_le])

/-- **Route D Wave 2, Theorem W2-1B (Amos–Segura `exp(-arsinh(k/b))` Identity):**
For all `b > 0` and `k : ℝ`:
`exp(-arsinh(k / b)) = b / (k + √(k² + b²))`. -/
theorem exp_neg_arsinh_eq {b k : ℝ} (hb : 0 < b) :
    Real.exp (-Real.arsinh (k / b)) = b / (k + Real.sqrt (k ^ 2 + b ^ 2)) := by
  have hsqrt_id : k / b + Real.sqrt (1 + (k / b) ^ 2) = (k + Real.sqrt (k ^ 2 + b ^ 2)) / b := by
    have h1 : 1 + (k / b) ^ 2 = (k ^ 2 + b ^ 2) / b ^ 2 := by
      have hb0 : b ≠ 0 := ne_of_gt hb
      field_simp [hb0]
      ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hb)]
    ring
  have hsum_pos : 0 < k + Real.sqrt (k ^ 2 + b ^ 2) := by
    have hlt : |k| < Real.sqrt (k ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg k) (by nlinarith only [hb])
    have hneg : -k ≤ |k| := neg_le_abs k
    linarith only [hlt, hneg]
  have harg_pos : 0 < k / b + Real.sqrt (1 + (k / b) ^ 2) := by
    rw [hsqrt_id]
    exact div_pos hsum_pos hb
  rw [Real.exp_neg, Real.arsinh, Real.exp_log harg_pos, hsqrt_id, inv_div]

/-- **Route D Wave 2, Theorem W2-1B (`u / √(1 + u²) ≤ arsinh u` for `u ≥ 0`):**
The elementary hyperbolic lower bound used in Theorem W2-1B (`WAVE2_ATTACK.md` line 80). -/
theorem div_sqrt_le_arsinh {u : ℝ} (hu : 0 ≤ u) :
    u / Real.sqrt (1 + u ^ 2) ≤ Real.arsinh u := by
  set f : ℝ → ℝ := fun x => Real.arsinh x - x / Real.sqrt (1 + x ^ 2)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x ^ 2 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
    intro x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hne : 1 + x ^ 2 ≠ 0 := ne_of_gt hpos
    have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt hsq_pos
    have h1 : HasDerivAt Real.arsinh (Real.sqrt (1 + x ^ 2))⁻¹ x := Real.hasDerivAt_arsinh x
    have hinner : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 + y ^ 2))
        (x / Real.sqrt (1 + x ^ 2)) x := by
      have hr := hinner.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hne)
      have heq : (fun y : ℝ => Real.sqrt (1 + y ^ 2)) = (fun y : ℝ => (1 + y ^ 2) ^ (1 / 2 : ℝ)) := by
        funext y; exact Real.sqrt_eq_rpow _
      rw [heq]
      convert hr using 1
      have hpow : (1 + x ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpos),
            ← Real.sqrt_eq_rpow]
      rw [hpow]
      ring
    have hquot := (hasDerivAt_id x).div hsqrt hsq_ne
    have hsub := h1.sub hquot
    convert hsub using 1
    simp only [id_eq]
    have hsq2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    field_simp [hne, hsq_ne]
    nlinarith only [hsq2]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x _
      exact (hf_deriv x).continuousAt.continuousWithinAt
    · intro x _
      exact (hf_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hf_deriv x).deriv]
      positivity
  have h0 : f 0 = 0 := by
    dsimp only [f]
    simp [Real.arsinh_zero]
  have hge := hmono Set.self_mem_Ici hu hu
  rw [h0] at hge
  dsimp only [f] at hge
  linarith only [hge]

/-- **Route D Wave 2, Theorem W2-1B (Global Integral Lower Bound `√(b²+n²) - √(b²+1) ≤ F_b(n)`):**
Defining `F_b(b, n) := [x arsinh(x/b) - √(x² + b²)]_{x=1}^{x=n}`, proves for EVERY
`b > 0` and EVERY `n ≥ 1`:
`√(b² + n²) - √(b² + 1) ≤ F_b(b, n)`.
This certifies the full analytic lower bound of Theorem W2-1B (`WAVE2_ATTACK.md` Eq. (6)–(7))
via direct differentiation (zero integration imports needed!). -/
theorem amos_segura_Fb_ge_relativistic {b n : ℝ} (hb : 0 < b) (hn : 1 ≤ n) :
    let F_b := (n * Real.arsinh (n / b) - Real.sqrt (n ^ 2 + b ^ 2)) -
      (1 * Real.arsinh (1 / b) - Real.sqrt (1 ^ 2 + b ^ 2))
    Real.sqrt (b ^ 2 + n ^ 2) - Real.sqrt (b ^ 2 + 1) ≤ F_b := by
  intro F_b
  set h : ℝ → ℝ := fun x =>
    ((x * Real.arsinh (x / b) - Real.sqrt (x ^ 2 + b ^ 2)) -
      (1 * Real.arsinh (1 / b) - Real.sqrt (1 ^ 2 + b ^ 2))) -
    (Real.sqrt (b ^ 2 + x ^ 2) - Real.sqrt (b ^ 2 + 1))
  have hh_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt h (Real.arsinh (x / b) - (x / b) / Real.sqrt (1 + (x / b) ^ 2)) x := by
    intro x _
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hxb_pos : 0 < x ^ 2 + b ^ 2 := by positivity
    have hbx_pos : 0 < b ^ 2 + x ^ 2 := by positivity
    have hsq1_pos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hxb_pos
    have hsq2_pos : 0 < Real.sqrt (b ^ 2 + x ^ 2) := Real.sqrt_pos.mpr hbx_pos
    -- Derivative of x * arsinh(x/b)
    have hdiv_x : HasDerivAt (fun y : ℝ => y / b) (1 / b) x :=
      (hasDerivAt_id x).div_const b
    have hars : HasDerivAt (Real.arsinh ∘ fun y : ℝ => y / b)
        ((Real.sqrt (1 + (x / b) ^ 2))⁻¹ * (1 / b)) x :=
      (Real.hasDerivAt_arsinh (x / b)).comp x hdiv_x
    have hxars := (hasDerivAt_id x).mul hars
    -- Derivative of √(x^2 + b^2)
    have hsq1 : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + b ^ 2))
        (x / Real.sqrt (x ^ 2 + b ^ 2)) x := by
      have hin : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
      have hr := hin.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hxb_pos))
      have heq : (fun y : ℝ => Real.sqrt (y ^ 2 + b ^ 2)) =
          (fun y : ℝ => (y ^ 2 + b ^ 2) ^ (1 / 2 : ℝ)) := by
        funext y; exact Real.sqrt_eq_rpow _
      rw [heq]
      convert hr using 1
      have hpow : (x ^ 2 + b ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (x ^ 2 + b ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hxb_pos),
            ← Real.sqrt_eq_rpow]
      rw [hpow]; ring
    -- Derivative of √(b^2 + x^2)
    have hsq2 : HasDerivAt (fun y : ℝ => Real.sqrt (b ^ 2 + y ^ 2))
        (x / Real.sqrt (b ^ 2 + x ^ 2)) x := by
      have hin : HasDerivAt (fun y : ℝ => b ^ 2 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add (b ^ 2)
      have hr := hin.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hbx_pos))
      have heq : (fun y : ℝ => Real.sqrt (b ^ 2 + y ^ 2)) =
          (fun y : ℝ => (b ^ 2 + y ^ 2) ^ (1 / 2 : ℝ)) := by
        funext y; exact Real.sqrt_eq_rpow _
      rw [heq]
      convert hr using 1
      have hpow : (b ^ 2 + x ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (b ^ 2 + x ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hbx_pos),
            ← Real.sqrt_eq_rpow]
      rw [hpow]; ring
    have hcomb :=
      ((hxars.sub hsq1).sub_const (1 * Real.arsinh (1 / b) - Real.sqrt (1 ^ 2 + b ^ 2))).sub
        (hsq2.sub_const (Real.sqrt (b ^ 2 + 1)))
    convert hcomb using 1
    simp only [Function.comp_apply, id_eq]
    -- Key algebraic cancellation: x * (1/b) / √(1 + (x/b)^2) = x / √(x^2 + b^2)
    have hsqrt_scale : Real.sqrt (1 + (x / b) ^ 2) = Real.sqrt (x ^ 2 + b ^ 2) / b := by
      have h1 : 1 + (x / b) ^ 2 = (x ^ 2 + b ^ 2) / b ^ 2 := by
        field_simp [hb0]; ring
      rw [h1, Real.sqrt_div (le_of_lt hxb_pos), Real.sqrt_sq (le_of_lt hb)]
    have hcomm : Real.sqrt (b ^ 2 + x ^ 2) = Real.sqrt (x ^ 2 + b ^ 2) := by
      congr 1; ring
    rw [hsqrt_scale, hcomm]
    have hsq1_ne : Real.sqrt (x ^ 2 + b ^ 2) ≠ 0 := ne_of_gt hsq1_pos
    field_simp [hb0, hsq1_ne]
    ring
  have hmono : MonotoneOn h (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (hh_deriv x (by linarith only [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := interior_subset hx
      exact (hh_deriv x (by linarith only [hx1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := interior_subset hx
      have hx0 : 0 ≤ x := by linarith only [hx1]
      rw [(hh_deriv x hx0).deriv]
      have hdiv_le := div_sqrt_le_arsinh (div_nonneg hx0 (le_of_lt hb))
      linarith only [hdiv_le]
  have h1 : h 1 = 0 := by
    dsimp only [h]
    have : Real.sqrt (b ^ 2 + 1 ^ 2) = Real.sqrt (b ^ 2 + 1) := by congr 1; ring
    linarith only [this]
  have hge := hmono Set.self_mem_Ici hn hn
  rw [h1] at hge
  dsimp only [h] at hge
  dsimp only [F_b]
  linarith only [hge]

/-! ============================================================================
    PART III: ROUTE B WAVE 2 (`route_b_affinity/WAVE2_ATTACK.md`)
    ============================================================================ -/

/-! ### Section 3.1: Theorem W2-2B — Unified Legendre-Transform Spectral Envelope -/

/-- **Route B Wave 2, Theorem W2-2B (Finite Scalar Legendre Implication):**
If `c(q) ≤ C₀ exp(-b(q)/2)` and `exp(-q v) N ≤ c(q)`, then
`N ≤ C₀ exp(-(b(q) - 2 q v) / 2)`. -/
theorem legendre_envelope_pointwise
    {C₀ N v c_q b_q : ℝ} {q : ℕ}
    (hc_ub : c_q ≤ C₀ * Real.exp (-b_q / 2))
    (hc_lb : Real.exp (-(q : ℝ) * v) * N ≤ c_q) :
    N ≤ C₀ * Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2) := by
  have htrans : Real.exp (-(q : ℝ) * v) * N ≤ C₀ * Real.exp (-b_q / 2) :=
    le_trans hc_lb hc_ub
  have hmul := mul_le_mul_of_nonneg_left htrans (le_of_lt (Real.exp_pos ((q : ℝ) * v)))
  have hlhs : Real.exp ((q : ℝ) * v) * (Real.exp (-(q : ℝ) * v) * N) = N := by
    rw [← mul_assoc, ← Real.exp_add]
    have : (q : ℝ) * v + -(q : ℝ) * v = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hrhs :
      Real.exp ((q : ℝ) * v) * (C₀ * Real.exp (-b_q / 2)) =
        C₀ * Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  linarith only [hmul, hlhs, hrhs]

/-- **Route B Wave 2, Theorem W2-2B (Squared Integral Form with `v^{(h+1)/2}` Prefactor):**
Matches the exact proof of Theorem W2-2B (`WAVE2_ATTACK.md` line 151) for both general
readings (`h = 0`, prefactor `√v`) and symmetry-cancelled readings `S F = 0` (`h = 4`,
prefactor `v^{5/2}`):
from `c_h v^{-(h+1)} exp(-2 q v) N² ≤ C_a C₀ exp(-b(q))`, deduces
`N ≤ √(C_a C₀ / c_h) * v^{(h+1)/2} * exp(-(b(q) - 2 q v) / 2)`. -/
theorem legendre_envelope_with_power
    {c_h C_a C₀ v h N b_q : ℝ} {q : ℕ}
    (hch : 0 < c_h) (hCa : 0 ≤ C_a) (hC₀ : 0 ≤ C₀) (hv : 0 < v)
    (hineq : c_h * v ^ (-(h + 1)) * Real.exp (-2 * (q : ℝ) * v) * N ^ 2 ≤
      C_a * C₀ * Real.exp (-b_q)) :
    N ≤ Real.sqrt (C_a * C₀ / c_h) * v ^ ((h + 1) / 2) *
      Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2) := by
  have hfac_pos : 0 < c_h * v ^ (-(h + 1)) * Real.exp (-2 * (q : ℝ) * v) := by
    have h1 : 0 < v ^ (-(h + 1)) := Real.rpow_pos_of_pos hv _
    have h2 : 0 < Real.exp (-2 * (q : ℝ) * v) := Real.exp_pos _
    positivity
  have hN2 : N ^ 2 ≤ (C_a * C₀ * Real.exp (-b_q)) /
      (c_h * v ^ (-(h + 1)) * Real.exp (-2 * (q : ℝ) * v)) :=
    (le_div_iff₀' hfac_pos).mpr hineq
  have hrhs_sq :
      (C_a * C₀ * Real.exp (-b_q)) / (c_h * v ^ (-(h + 1)) * Real.exp (-2 * (q : ℝ) * v)) =
        (Real.sqrt (C_a * C₀ / c_h) * v ^ ((h + 1) / 2) *
          Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hCa hC₀) (le_of_lt hch))]
    have hv_pow : (v ^ ((h + 1) / 2)) ^ 2 = v ^ (h + 1) := by
      rw [← Real.rpow_natCast (v ^ ((h + 1) / 2)) 2, ← Real.rpow_mul (le_of_lt hv)]
      congr 1; push_cast; ring
    have hexp_pow : (Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2)) ^ 2 =
        Real.exp (-b_q) / Real.exp (-2 * (q : ℝ) * v) := by
      rw [sq, ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    rw [hv_pow, hexp_pow, Real.rpow_neg (le_of_lt hv)]
    have hch0 : c_h ≠ 0 := ne_of_gt hch
    have hv0 : v ^ (h + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv _)
    have he0 : Real.exp (-2 * (q : ℝ) * v) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hch0, hv0, he0]
  rw [hrhs_sq] at hN2
  have hrhs_nn : 0 ≤ Real.sqrt (C_a * C₀ / c_h) * v ^ ((h + 1) / 2) *
      Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2) := by
    have h1 : 0 ≤ Real.sqrt (C_a * C₀ / c_h) := Real.sqrt_nonneg _
    have h2 : 0 ≤ v ^ ((h + 1) / 2) := le_of_lt (Real.rpow_pos_of_pos hv _)
    have h3 : 0 ≤ Real.exp (-(b_q - 2 * (q : ℝ) * v) / 2) := le_of_lt (Real.exp_pos _)
    positivity
  nlinarith only [hN2, hrhs_nn]

/-- **Route B Wave 2, Theorem W2-2B (Unconditional Legendre-Transform Supremum Envelope):**
Given `C₀ > 0`, `0 ≤ N ≤ C₀`, `v > 0`, and for all `q ≥ q₀`,
`c q ≤ C₀ exp(-b q / 2)` and `exp(-q v) N ≤ c q`, taking the supremum over all `q ≥ q₀`
gives unconditionally (with NO extra `BddAbove` hypothesis!):
`N ≤ C₀ * exp(-sSup { r | ∃ q ≥ q₀, r = max (b q - 2 q v) 0 } / 2)`. -/
theorem legendre_envelope_supremum
    {C₀ N v : ℝ} {q₀ : ℕ} {c b : ℕ → ℝ}
    (hC₀ : 0 < C₀) (hN_nn : 0 ≤ N) (hN_le : N ≤ C₀)
    (hbound : ∀ q : ℕ, q₀ ≤ q →
      c q ≤ C₀ * Real.exp (-b q / 2) ∧ Real.exp (-(q : ℝ) * v) * N ≤ c q) :
    let S := { r : ℝ | ∃ q : ℕ, q₀ ≤ q ∧ r = max (b q - 2 * (q : ℝ) * v) 0 }
    N ≤ C₀ * Real.exp (-sSup S / 2) := by
  intro S
  rcases eq_or_lt_of_le hN_nn with rfl | hN_pos
  · positivity
  · have hS_ne : S.Nonempty := ⟨max (b q₀ - 2 * (q₀ : ℝ) * v) 0, q₀, le_rfl, rfl⟩
    have hS_ub : ∀ r ∈ S, r ≤ 2 * Real.log (C₀ / N) := by
      rintro r ⟨q, hq, rfl⟩
      apply max_le
      · have hpt := legendre_envelope_pointwise (hbound q hq).1 (hbound q hq).2
        have hdiv : N / C₀ ≤ Real.exp (-(b q - 2 * (q : ℝ) * v) / 2) :=
          (div_le_iff₀' hC₀).mpr hpt
        have hlog := Real.log_le_log (div_pos hN_pos hC₀) hdiv
        rw [Real.log_exp] at hlog
        have hinv : Real.log (N / C₀) = -Real.log (C₀ / N) := by
          rw [← Real.log_inv, inv_div]
        linarith only [hlog, hinv]
      · have h1 : 1 ≤ C₀ / N := (one_le_div hN_pos).mpr hN_le
        have hlog : 0 ≤ Real.log (C₀ / N) := Real.log_nonneg h1
        linarith only [hlog]
    have hsup : sSup S ≤ 2 * Real.log (C₀ / N) := csSup_le hS_ne hS_ub
    have hexp : Real.exp (-Real.log (C₀ / N)) ≤ Real.exp (-sSup S / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hsup])
    have hinv : Real.exp (-Real.log (C₀ / N)) = N / C₀ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hC₀ hN_pos), inv_div]
    rw [hinv] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hC₀)
    have hcancel : C₀ * (N / C₀) = N := mul_div_cancel₀ N (ne_of_gt hC₀)
    linarith only [hmul, hcancel]

/-- **Route B Wave 2, Theorem W2-2B (Exponential Decay Forces Exact Spectral Gap `N = 0`):**
When `b(q) = 2 m_* q` and `0 < v < m_*`, the Legendre envelope forces `N = 0` on `(0, m_*)`. -/
theorem legendre_exponential_implies_gap
    {C₀ N v m_star : ℝ} {q₀ : ℕ}
    (hC₀ : 0 < C₀) (hN_nn : 0 ≤ N) (hvm : v < m_star)
    (hbound : ∀ q : ℕ, q₀ ≤ q →
      N ≤ C₀ * Real.exp (-(2 * m_star * (q : ℝ) - 2 * (q : ℝ) * v) / 2)) :
    N = 0 := by
  by_contra hN0
  have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
  have hgap : 0 < m_star - v := by linarith only [hvm]
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (C₀ / N) / (m_star - v))
  set q := max q₀ k
  have hq0 : q₀ ≤ q := le_max_left _ _
  have hkq : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_right q₀ k
  have hq_gt : Real.log (C₀ / N) / (m_star - v) < (q : ℝ) := lt_of_lt_of_le hk hkq
  have hlog_lt : Real.log (C₀ / N) < (m_star - v) * (q : ℝ) := by
    have h := (div_lt_iff₀ hgap).mp hq_gt
    linarith only [h]
  have hexp_lt : Real.exp (-((m_star - v) * (q : ℝ))) < N / C₀ := by
    have h := Real.exp_lt_exp.mpr (by linarith only [hlog_lt] :
      -((m_star - v) * (q : ℝ)) < -Real.log (C₀ / N))
    have hinv : Real.exp (-Real.log (C₀ / N)) = N / C₀ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hC₀ hN_pos), inv_div]
    rw [hinv] at h
    exact h
  have hmul : C₀ * Real.exp (-((m_star - v) * (q : ℝ))) < N := by
    have h := mul_lt_mul_of_pos_left hexp_lt hC₀
    rw [mul_div_cancel₀ N (ne_of_gt hC₀)] at h
    exact h
  have hbq := hbound q hq0
  have heq : -(2 * m_star * (q : ℝ) - 2 * (q : ℝ) * v) / 2 = -((m_star - v) * (q : ℝ)) := by
    ring
  rw [heq] at hbq
  linarith only [hbq, hmul]

/-- **Route B Wave 2, Theorem W2-2B (Power-Law Specialization `b(q) = α log q`):**
When `b(q) = α log q` (`α > 0`), choosing any scale `q` with `c₁ / v ≤ q ≤ c₂ / v`
(`c₁ > 0`, `v > 0`) turns the Legendre envelope into explicit power-law decay:
`N ≤ C₀ * exp(c₂) * c₁^{-α/2} * v^{α/2}`. -/
theorem legendre_power_law_specialization
    {C₀ N v α c₁ c₂ : ℝ} {q : ℕ}
    (hC₀ : 0 ≤ C₀) (hv : 0 < v) (hα : 0 < α) (hc₁ : 0 < c₁)
    (hq_lb : c₁ / v ≤ (q : ℝ)) (hq_ub : (q : ℝ) * v ≤ c₂)
    (hpt : N ≤ C₀ * Real.exp (-(α * Real.log (q : ℝ) - 2 * (q : ℝ) * v) / 2)) :
    N ≤ C₀ * Real.exp c₂ * c₁ ^ (-α / 2) * v ^ (α / 2) := by
  have hq_pos : 0 < (q : ℝ) := lt_of_lt_of_le (div_pos hc₁ hv) hq_lb
  have hexp_eq :
      Real.exp (-(α * Real.log (q : ℝ) - 2 * (q : ℝ) * v) / 2) =
        Real.exp ((q : ℝ) * v) * (q : ℝ) ^ (-α / 2) := by
    rw [show -(α * Real.log (q : ℝ) - 2 * (q : ℝ) * v) / 2 =
        (q : ℝ) * v + Real.log (q : ℝ) * (-α / 2) by ring]
    rw [Real.exp_add, ← Real.rpow_def_of_pos hq_pos]
  have hpow_le : (q : ℝ) ^ (-α / 2) ≤ (c₁ / v) ^ (-α / 2) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hc₁ hv) hq_lb (by linarith only [hα])
  have hpow_split : (c₁ / v) ^ (-α / 2) = c₁ ^ (-α / 2) * v ^ (α / 2) := by
    rw [Real.div_rpow (le_of_lt hc₁) (le_of_lt hv), div_eq_mul_inv,
        ← Real.rpow_neg (le_of_lt hv)]
    congr 2; ring
  have hexp_le : Real.exp ((q : ℝ) * v) ≤ Real.exp c₂ := Real.exp_le_exp.mpr hq_ub
  have hprod :
      Real.exp ((q : ℝ) * v) * (q : ℝ) ^ (-α / 2) ≤
        Real.exp c₂ * (c₁ ^ (-α / 2) * v ^ (α / 2)) := by
    rw [← hpow_split]
    exact mul_le_mul hexp_le hpow_le
      (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) (le_of_lt (Real.exp_pos c₂))
  have hstep := mul_le_mul_of_nonneg_left hprod hC₀
  rw [hexp_eq] at hpt
  linarith only [hpt, hstep, show C₀ * (Real.exp c₂ * (c₁ ^ (-α / 2) * v ^ (α / 2))) =
    C₀ * Real.exp c₂ * c₁ ^ (-α / 2) * v ^ (α / 2) by ring]

end MassGapSwarm.RouteF.SwarmWave3

/-! ============================================================================
    AXIOM AUDIT FOR EVERY CERTIFIED THEOREM (33 / 33)
    ============================================================================ -/
#print axioms MassGapSwarm.RouteF.SwarmWave3.finite_lattice_telescoping
#print axioms MassGapSwarm.RouteF.SwarmWave3.finite_lattice_telescoping_lower
#print axioms MassGapSwarm.RouteF.SwarmWave3.one_side_enlargement_bound
#print axioms MassGapSwarm.RouteF.SwarmWave3.three_side_enlargement_64
#print axioms MassGapSwarm.RouteF.SwarmWave3.j44_exp_64_constant
#print axioms MassGapSwarm.RouteF.SwarmWave3.j44_doubling_and_all_L_decay
#print axioms MassGapSwarm.RouteF.SwarmWave3.hellinger_le_tv_discrete
#print axioms MassGapSwarm.RouteF.SwarmWave3.renyi_half_le_kl_discrete
#print axioms MassGapSwarm.RouteF.SwarmWave3.schatten_mi_hellinger_tv_chain
#print axioms MassGapSwarm.RouteF.SwarmWave3.marginal_tv_contraction
#print axioms MassGapSwarm.RouteF.SwarmWave3.product_tv_le_sum_marginals
#print axioms MassGapSwarm.RouteF.SwarmWave3.tv_mixing_stability
#print axioms MassGapSwarm.RouteF.SwarmWave3.z2_cube_character_orthogonality
#print axioms MassGapSwarm.RouteF.SwarmWave3.adjoint_Zstar_projection_identity
#print axioms MassGapSwarm.RouteF.SwarmWave3.adjoint_ZK0_single_scale_errors
#print axioms MassGapSwarm.RouteF.SwarmWave3.adjoint_YK_ThetaK_error_bounds
#print axioms MassGapSwarm.RouteF.SwarmWave3.adjoint_B9_trigger_implication
#print axioms MassGapSwarm.RouteF.SwarmWave3.log_one_add_ge_div
#print axioms MassGapSwarm.RouteF.SwarmWave3.tangent_entropy_phi_global_lower
#print axioms MassGapSwarm.RouteF.SwarmWave3.routeA_lem1_1_tangent_entropy_lower
#print axioms MassGapSwarm.RouteF.SwarmWave3.finite_jump_generator_energy_identity
#print axioms MassGapSwarm.RouteF.SwarmWave3.amgm_dirichlet_symmetrization_identity
#print axioms MassGapSwarm.RouteF.SwarmWave3.amgm_dirichlet_symmetrization
#print axioms MassGapSwarm.RouteF.SwarmWave3.relativistic_gap_rationalization
#print axioms MassGapSwarm.RouteF.SwarmWave3.relativistic_gap_properties
#print axioms MassGapSwarm.RouteF.SwarmWave3.exp_neg_arsinh_eq
#print axioms MassGapSwarm.RouteF.SwarmWave3.div_sqrt_le_arsinh
#print axioms MassGapSwarm.RouteF.SwarmWave3.amos_segura_Fb_ge_relativistic
#print axioms MassGapSwarm.RouteF.SwarmWave3.legendre_envelope_pointwise
#print axioms MassGapSwarm.RouteF.SwarmWave3.legendre_envelope_with_power
#print axioms MassGapSwarm.RouteF.SwarmWave3.legendre_envelope_supremum
#print axioms MassGapSwarm.RouteF.SwarmWave3.legendre_exponential_implies_gap
#print axioms MassGapSwarm.RouteF.SwarmWave3.legendre_power_law_specialization
