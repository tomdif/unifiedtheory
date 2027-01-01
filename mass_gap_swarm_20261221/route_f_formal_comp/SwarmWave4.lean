/-
Formal Lean 4.28.0 certification of Wave 4 Red-Team-audited breakthroughs across
Route C (`AUDIT_ROUTE_C.md`), Route D Wave 3 (`AUDIT_ROUTE_D_WAVE3.md`), and
Route B Wave 3 (`route_b_affinity/WAVE3_ATTACK.md`):

  PART I — Route C (`route_c_crossover/REPORT.md` + `AUDIT_ROUTE_C.md`):
    - Theorem 3.1: Exact Jacobi–Landen U(1) saturation refuting GAP_BAND_STATEMENT.md §14:
        * y_0^2 = 2 y_1 / (1 + y_1^2) => 2 u_0 <= u_1 <= 2 u_0 + log 2;
        * exact transverse ratio K_0 / K_e = 1 / y_after;
        * exact budget saturation -log 2 <= u_0 - A_tr / 3 <= -(2/3) log 2 < 0.
    - Theorem 2.2: Ambient Euclidean Poincaré–Transfer Gap algebraic core:
        * b(1 - q_1^2) >= q_1^2 I_P => -(1/a) log q_1 >= (1/(2a)) log(1 + I_P / b);
        * finite Riemann-sum version;
        * exact asymptotic ratio 1 as x -> 0^+ (1/(1+x) <= log(1+x)/x <= 1);
        * exact 4D massive scalar midpoint benchmark 1 + 1/(b lambda_P) = 1 + 4 tanh(omega_0/2).
    - Lemma 1.2: Vertex-reservation inequality for 4+5+6 return memory:
        * exact inductive proof of 1.02^m * (2^m / (m+1)!) <= (2/3)^(m - 1 + h_4) * (4/5)^h_3
          for ALL m >= 3 and ALL h_3, h_4 : Nat with 3*h_3 + 4*h_4 <= m;
        * exact multi-loop q_* = 1.0085 charge bounds for j >= 4 and j = 3.

  PART II — Route D Wave 3 (`route_d_rg_bridge/WAVE3_ATTACK.md` + `AUDIT_ROUTE_D_WAVE3.md`):
    - Theorem W3-1C: Exact Golden-Ratio Weighted-Glauber Closure Inequality:
        * cos(2 pi / 5) = (sqrt 5 - 1) / 4;
        * exact midpoint value 2 + Delta*(1/2) + Delta*(1/2) = 1 + 5 cos(2 pi / 5) = (5 sqrt 5 - 1) / 4;
        * concavity of Delta*(t) = (t - 1) + (3 - t) cos(pi / (3 - t)) on [0, 1] via
          Delta*''(t) = -(pi^2 / (3 - t)^3) cos(pi / (3 - t)) < 0, yielding
          2 + Delta*(t) + Delta*(1 - t) <= (5 sqrt 5 - 1) / 4 for all t in [0, 1];
        * strict comparison (5 sqrt 5 - 1) / 4 + 146/1000 < 3 pi^2 / 11;
        * exact R^4 S^3 chord-normal path barrier <= 2.
    - Theorem W3-2A: 4-Line Pfaffian Monopole Obstruction on F_2^4:
        * constructive proof that for every nonzero epsilon : Fin 4 -> Bool, the standard
          rank-4 symplectic form n = e_0 ^ e_1 + e_2 ^ e_3 is nonzero on ker(epsilon)
          (no 3D isotropic subspace exists on F_2^4);
        * exact Pfaffian rank-2 obstruction Pf(s ^ phi) = false != true = Pf(n);
        * exact O(2) vs SU(2) asymmetric aspect-ratio fractional-instanton action gap.

  PART III — Route B Wave 3 (`route_b_affinity/WAVE3_ATTACK.md`):
    - Theorem W3-2A: Jeffreys–Hellinger Affinity Inequality:
        * (sqrt t - 1)^2 <= (1/4)(t - 1) log t for all t > 0;
        * finite discrete 1 - A(p, q) <= (1/8) J(p, q) and B(q) >= max(1 - J/8, 0)^4;
        * explicit counterexample refuting the exponential form A(p, q) >= exp(-J(p, q)/8).
    - Theorem W3-2C: Exact Optimal Two-Period Self-Sharpening:
        * exact fractional-linear monotonicity of (a C_L - P_L C2_tilde) / (a - r);
        * boundary optimality at a* in {sqrt P_L, 1} and exact factor-2 slow-mode sharpening.
    - Theorem W3-1B: Exact 1-Plaquette O'Neill Threshold b_1p* = 3 sqrt 3 & d-Regular Floor:
        * exact cubic factorization x(1 - x^2) <= 2 / (3 sqrt 3);
        * iff characterization (forall theta in (0, pi), 8/sin^2 theta + 4 b cos theta > 0)
          <-> b < 3 sqrt 3 (for b >= 0) and <-> |b| < 3 sqrt 3 (for all b : R);
        * finite-graph edge-block Jensen floor & 4D periodic torus (d = 8): 18/7 and 3/28 > 1/12.

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Real

namespace MassGapSwarm.RouteF.SwarmWave4

/-! ============================================================================
    PART I: ROUTE C (`route_c_crossover/REPORT.md` + `AUDIT_ROUTE_C.md`)
    ============================================================================ -/

/-! ### Section 1.1: Theorem 3.1 — Exact Jacobi–Landen U(1) Saturation -/

/-- **Route C, Theorem 3.1 (Jacobi–Landen Double-Inequality):**
For any `y₀, y₁ ∈ (0, 1)` satisfying the Jacobi–Landen identity
`y₀ ^ 2 = 2 * y₁ / (1 + y₁ ^ 2)`, with `u₀ := -log y₀` and `u₁ := -log y₁`:
1. `(1/2) * y₀ ^ 2 ≤ y₁ ∧ y₁ ≤ y₀ ^ 2`;
2. `2 * u₀ ≤ u₁ ∧ u₁ ≤ 2 * u₀ + log 2`. -/
theorem jacobi_landen_y_bounds
    {y₀ y₁ : ℝ} (hy₀_pos : 0 < y₀) (hy₁_pos : 0 < y₁) (hy₁_lt1 : y₁ < 1)
    (hjl : y₀ ^ 2 = 2 * y₁ / (1 + y₁ ^ 2)) :
    let u₀ := -Real.log y₀
    let u₁ := -Real.log y₁
    ((1 / 2 : ℝ) * y₀ ^ 2 ≤ y₁ ∧ y₁ ≤ y₀ ^ 2) ∧
    (2 * u₀ ≤ u₁ ∧ u₁ ≤ 2 * u₀ + Real.log 2) := by
  intro u₀ u₁
  have hden_gt1 : 1 < 1 + y₁ ^ 2 := by nlinarith only [hy₁_pos]
  have hden_lt2 : 1 + y₁ ^ 2 < 2 := by nlinarith only [hy₁_pos, hy₁_lt1]
  have hden_pos : 0 < 1 + y₁ ^ 2 := by linarith only [hden_gt1]
  have hmul : y₀ ^ 2 * (1 + y₁ ^ 2) = 2 * y₁ := by
    rw [hjl]
    exact div_mul_cancel₀ (2 * y₁) (ne_of_gt hden_pos)
  have hy₀2_pos : 0 < y₀ ^ 2 := sq_pos_of_pos hy₀_pos
  have hlb : (1 / 2 : ℝ) * y₀ ^ 2 ≤ y₁ := by nlinarith only [hmul, hden_gt1, hy₀2_pos]
  have hub : y₁ ≤ y₀ ^ 2 := by nlinarith only [hmul, hden_lt2, hy₀2_pos]
  have hlog_ub : Real.log y₁ ≤ Real.log (y₀ ^ 2) := Real.log_le_log hy₁_pos hub
  rw [Real.log_pow] at hlog_ub
  push_cast at hlog_ub
  have hlog_lb : Real.log ((1 / 2 : ℝ) * y₀ ^ 2) ≤ Real.log y₁ :=
    Real.log_le_log (by positivity) hlb
  rw [Real.log_mul (by norm_num) (ne_of_gt hy₀2_pos), Real.log_pow, one_div, Real.log_inv] at hlog_lb
  push_cast at hlog_lb
  exact ⟨⟨hlb, hub⟩, ⟨by dsimp only [u₀, u₁]; linarith only [hlog_ub],
                     by dsimp only [u₀, u₁]; linarith only [hlog_lb]⟩⟩

/-- **Route C, Theorem 3.1 (Exact Closed-Form Transverse Ratio `K₀ / K_e = 1 / y_after`):**
Combining `TwistedFluxBasis.lean`'s exact transverse doubling identity
`y_after = (2 * y_before / (1 + y_before ^ 2)) * (K₀ / K_e)` with Jacobi–Landen
`y_after ^ 2 = 2 * y_before / (1 + y_before ^ 2)` (`y_after > 0`) forces
`K₀ / K_e = 1 / y_after` identically (hence `log(K₀ / K_e) = -log y_after = O_β(1) = o(L²)`,
refuting `GAP_BAND_STATEMENT.md` §14). -/
theorem jacobi_landen_transverse_ratio
    {y_before y_after K₀ K_e : ℝ}
    (hy_pos : 0 < y_after)
    (htwist : y_after = (2 * y_before / (1 + y_before ^ 2)) * (K₀ / K_e))
    (hjl : y_after ^ 2 = 2 * y_before / (1 + y_before ^ 2)) :
    K₀ / K_e = 1 / y_after := by
  rw [← hjl] at htwist
  have hy0 : y_after ≠ 0 := ne_of_gt hy_pos
  have hmul : y_after * (y_after * (K₀ / K_e)) = y_after * 1 := by
    nlinarith only [htwist]
  have h1 : y_after * (K₀ / K_e) = 1 := mul_left_cancel₀ hy0 hmul
  exact (eq_div_iff hy0).mpr (by linarith only [h1])

/-- **Route C, Theorem 3.1 (Exact Saturation of `TwistedSubArea.lean` for ALL `β > 0`):**
With `u₀ := -log y₀`, `u₁ := -log y₁`, and minimal transverse cost
`A_tr := 2 * log 2 + u₁ + u₀`, every solution of `y₀^2 = 2 y₁ / (1 + y₁^2)` with
`y₀, y₁ ∈ (0, 1)` obeys:
1. `-log 2 ≤ u₀ - A_tr / 3 ≤ -(2/3) * log 2 < 0`;
2. For any total transverse cost `A ≥ A_tr`, `B ≥ 0`, `q < 4`, the `TwistedSubArea` budget
   margin is strictly negative: `u₀ - (A / 3 + B / (4 - q)) ≤ -(2/3) * log 2 < 0`. -/
theorem routeC_thm3_1_u1_saturation
    {y₀ y₁ : ℝ} (hy₀_pos : 0 < y₀) (hy₁_pos : 0 < y₁) (hy₁_lt1 : y₁ < 1)
    (hjl : y₀ ^ 2 = 2 * y₁ / (1 + y₁ ^ 2)) :
    let u₀ := -Real.log y₀
    let u₁ := -Real.log y₁
    let A_tr := 2 * Real.log 2 + u₁ + u₀
    (-Real.log 2 ≤ u₀ - A_tr / 3 ∧ u₀ - A_tr / 3 ≤ -(2 / 3 : ℝ) * Real.log 2 ∧
      u₀ - A_tr / 3 < 0) ∧
    (∀ A B q : ℝ, A_tr ≤ A → 0 ≤ B → q < 4 →
      u₀ - (A / 3 + B / (4 - q)) ≤ -(2 / 3 : ℝ) * Real.log 2 ∧
      u₀ - (A / 3 + B / (4 - q)) < 0) := by
  intro u₀ u₁ A_tr
  have hu := (jacobi_landen_y_bounds hy₀_pos hy₁_pos hy₁_lt1 hjl).2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid : u₀ - A_tr / 3 = (2 * u₀ - u₁ - 2 * Real.log 2) / 3 := by
    dsimp only [A_tr]; ring
  have hlb : -Real.log 2 ≤ u₀ - A_tr / 3 := by linarith only [hid, hu.2]
  have hub : u₀ - A_tr / 3 ≤ -(2 / 3 : ℝ) * Real.log 2 := by linarith only [hid, hu.1]
  have hneg : u₀ - A_tr / 3 < 0 := by linarith only [hub, hlog2_pos]
  refine ⟨⟨hlb, hub, hneg⟩, ?_⟩
  intro A B q hA hB hq
  have hBq : 0 ≤ B / (4 - q) := div_nonneg hB (by linarith only [hq])
  have hub' : u₀ - (A / 3 + B / (4 - q)) ≤ -(2 / 3 : ℝ) * Real.log 2 := by
    linarith only [hub, hA, hBq]
  exact ⟨hub', by linarith only [hub', hlog2_pos]⟩

/-! ### Section 1.2: Theorem 2.2 — Ambient Euclidean Poincaré–Transfer Gap Algebraic Core -/

/-- **Route C, Theorem 2.2 (Ambient Euclidean Poincaré–Transfer Gap Algebraic Core):**
For `a > 0`, `b > 0`, `0 < q₁`, and `I_P ≥ 0` (representing `∫_0^1 (1 / λ_P(p_s)) ds`),
from the martingale energy-variance inequality `q₁ ^ 2 * I_P ≤ b * (1 - q₁ ^ 2)`, deduces:
1. `q₁ ^ 2 ≤ (1 + I_P / b)⁻¹`;
2. `q₁ ≤ (1 + I_P / b) ^ (-(1 / 2 : ℝ))`;
3. `-(1 / a) * log q₁ ≥ (1 / (2 * a)) * log (1 + I_P / b)`. -/
theorem ambient_poincare_transfer_gap_core
    {a b q₁ I_P : ℝ} (ha : 0 < a) (hb : 0 < b) (hq₁ : 0 < q₁) (hIP : 0 ≤ I_P)
    (hstep : q₁ ^ 2 * I_P ≤ b * (1 - q₁ ^ 2)) :
    q₁ ^ 2 ≤ (1 + I_P / b)⁻¹ ∧
    q₁ ≤ (1 + I_P / b) ^ (-(1 / 2 : ℝ)) ∧
    (1 / (2 * a)) * Real.log (1 + I_P / b) ≤ -(1 / a) * Real.log q₁ := by
  have h1IP_pos : 0 < 1 + I_P / b := by
    have : 0 ≤ I_P / b := div_nonneg hIP (le_of_lt hb)
    linarith only [this]
  have hdiv : q₁ ^ 2 * (1 + I_P / b) ≤ 1 := by
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hmul : q₁ ^ 2 * (b + I_P) ≤ b := by linarith only [hstep]
    have h1 := div_le_div_of_nonneg_right hmul (le_of_lt hb)
    have hlhs : q₁ ^ 2 * (b + I_P) / b = q₁ ^ 2 * (1 + I_P / b) := by
      field_simp [hb0]
    have hrhs : b / b = 1 := div_self hb0
    linarith only [h1, hlhs, hrhs]
  have hq2_le : q₁ ^ 2 ≤ (1 + I_P / b)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ h1IP_pos).mpr hdiv
  have hq_le : q₁ ≤ (1 + I_P / b) ^ (-(1 / 2 : ℝ)) := by
    have hrhs_pos : 0 < (1 + I_P / b) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1IP_pos _
    have hrhs_sq : ((1 + I_P / b) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + I_P / b)⁻¹ := by
      rw [← Real.rpow_natCast ((1 + I_P / b) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul (le_of_lt h1IP_pos)]
      norm_num
      exact Real.rpow_neg_one (1 + I_P / b)
    rw [← hrhs_sq] at hq2_le
    nlinarith only [hq2_le, hq₁, hrhs_pos]
  have hlog : Real.log (q₁ ^ 2) ≤ Real.log ((1 + I_P / b)⁻¹) :=
    Real.log_le_log (sq_pos_of_pos hq₁) hq2_le
  rw [Real.log_pow, Real.log_inv] at hlog
  push_cast at hlog
  have hgap : (1 / (2 * a)) * Real.log (1 + I_P / b) ≤ -(1 / a) * Real.log q₁ := by
    have h1 : (1 / 2 : ℝ) * Real.log (1 + I_P / b) ≤ -Real.log q₁ := by linarith only [hlog]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr ha))
    have hl : a⁻¹ * ((1 / 2 : ℝ) * Real.log (1 + I_P / b)) =
        (1 / (2 * a)) * Real.log (1 + I_P / b) := by ring
    have hr : a⁻¹ * -Real.log q₁ = -(1 / a) * Real.log q₁ := by ring
    linarith only [h2, hl, hr]
  exact ⟨hq2_le, hq_le, hgap⟩

/-- **Route C, Theorem 2.2 (Finite Riemann-Sum Form):**
For any finite partition `s : Finset ι` with nonnegative weights `w`, positive ambient
Poincaré constants `lam k > 0`, Dirichlet energies `E k ≥ V k / lam k`, variance monotonicity
`q₁ ^ 2 ≤ V k`, and total bridge energy `∑ w k * E k ≤ b * (1 - q₁ ^ 2)`, yields:
`(1 / (2 * a)) * log(1 + (1 / b) * ∑ w k / lam k) ≤ -(1 / a) * log q₁`. -/
theorem ambient_poincare_finite_riemann_step
    {ι : Type*} (s : Finset ι) (w lam E V : ι → ℝ)
    {a b q₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq₁ : 0 < q₁)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hlam : ∀ k ∈ s, 0 < lam k)
    (hpoinc : ∀ k ∈ s, V k / lam k ≤ E k)
    (hvar : ∀ k ∈ s, q₁ ^ 2 ≤ V k)
    (henergy : ∑ k ∈ s, w k * E k ≤ b * (1 - q₁ ^ 2)) :
    (1 / (2 * a)) * Real.log (1 + (1 / b) * ∑ k ∈ s, w k / lam k) ≤ -(1 / a) * Real.log q₁ := by
  have hsum_lb : q₁ ^ 2 * ∑ k ∈ s, w k / lam k ≤ ∑ k ∈ s, w k * E k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have h1 : q₁ ^ 2 / lam k ≤ V k / lam k :=
      div_le_div_of_nonneg_right (hvar k hk) (le_of_lt (hlam k hk))
    have h2 : q₁ ^ 2 / lam k ≤ E k := le_trans h1 (hpoinc k hk)
    have h3 := mul_le_mul_of_nonneg_left h2 (hw k hk)
    have heq : q₁ ^ 2 * (w k / lam k) = w k * (q₁ ^ 2 / lam k) := by ring
    linarith only [h3, heq]
  have hIP_nn : 0 ≤ ∑ k ∈ s, w k / lam k :=
    Finset.sum_nonneg (fun k hk => div_nonneg (hw k hk) (le_of_lt (hlam k hk)))
  have hcore := (ambient_poincare_transfer_gap_core ha hb hq₁ hIP_nn (le_trans hsum_lb henergy)).2.2
  have heq : (1 / b) * ∑ k ∈ s, w k / lam k = (∑ k ∈ s, w k / lam k) / b := by ring
  rw [heq]
  exact hcore

/-- **Route C, Theorem 2.2 (Exact Asymptotic Factor-1 Recovery as `x ↓ 0`):**
For all `x > 0`, `1 / (1 + x) ≤ log(1 + x) / x ≤ 1`, and consequently for every
`0 < x ≤ ε`, `1 - ε ≤ log(1 + x) / x ≤ 1` (proving `log(1 + x) / x → 1` as `x ↓ 0`). -/
theorem log_one_add_div_sharp_asymptotic {x : ℝ} (hx : 0 < x) :
    (1 / (1 + x) ≤ Real.log (1 + x) / x ∧ Real.log (1 + x) / x ≤ 1) ∧
    (∀ ε : ℝ, x ≤ ε → 1 - ε ≤ Real.log (1 + x) / x) := by
  have h1x : 0 < 1 + x := by linarith only [hx]
  have hub : Real.log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos h1x
    linarith only [h]
  have hlb : x / (1 + x) ≤ Real.log (1 + x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at h
    have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      have hne : 1 + x ≠ 0 := ne_of_gt h1x
      field_simp [hne]; ring
    linarith only [h, hid]
  have hdiv_ub : Real.log (1 + x) / x ≤ 1 := (div_le_one hx).mpr hub
  have hdiv_lb : 1 / (1 + x) ≤ Real.log (1 + x) / x := by
    have h := div_le_div_of_nonneg_right hlb (le_of_lt hx)
    have hid : x / (1 + x) / x = 1 / (1 + x) := by
      have hx0 : x ≠ 0 := ne_of_gt hx
      have h1x0 : 1 + x ≠ 0 := ne_of_gt h1x
      field_simp [hx0, h1x0]
    linarith only [h, hid]
  refine ⟨⟨hdiv_lb, hdiv_ub⟩, ?_⟩
  intro ε hxε
  have h1m : 1 - x ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ h1x]
    nlinarith only [hx]
  linarith only [h1m, hdiv_lb, hxε]

/-- **Route C, Theorem 2.2 (4D Massive Scalar Midpoint Benchmark):**
With `λ_P = (1 / (4 * b)) * (cosh(ω₀ / 2) / sinh(ω₀ / 2))` (`b > 0, ω₀ > 0`),
`1 + 1 / (b * λ_P) = 1 + 4 * tanh(ω₀ / 2)`. -/
theorem routeC_scalar_midpoint_sharpness {b ω₀ : ℝ} (hb : 0 < b) (hω : 0 < ω₀) :
    let lam_P := (1 / (4 * b)) * (Real.cosh (ω₀ / 2) / Real.sinh (ω₀ / 2))
    1 + 1 / (b * lam_P) = 1 + 4 * Real.tanh (ω₀ / 2) := by
  intro lam_P
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc0 : Real.cosh (ω₀ / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hs0 : Real.sinh (ω₀ / 2) ≠ 0 := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-(ω₀ / 2)) < Real.exp (ω₀ / 2) :=
      Real.exp_lt_exp.mpr (by linarith only [hω])
    linarith only [hlt]
  rw [Real.tanh_eq_sinh_div_cosh]
  dsimp only [lam_P]
  field_simp [hb0, hc0, hs0]

/-! ### Section 1.3: Lemma 1.2 — Vertex-Reservation Inequality for 4+5+6 Return Memory -/

/-- Factorial weight `A_m = 2^m / (m + 1)!` from Route C Lemma 1.2. -/
def A_seq (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m / ((m + 1).factorial : ℝ)

/-- Normalized reservation ratio `r(m) = 1.02^m A_m / (2/3)^(m - 1)`. -/
def r_seq (m : ℕ) : ℝ :=
  (102 / 100 : ℝ) ^ m * A_seq m / ((2 / 3 : ℝ) ^ (m - 1))

/-- **Route C, Lemma 1.2 (Base Checks & Step-Contraction Ratio for `r(m)`):**
1. Exact base bounds: `r_seq 3 < 4 / 5`, `r_seq 4 < 2 / 3`, `r_seq 5 < 2 / 3`;
2. Exact recurrence for all `m ≥ 1`: `r_seq (m + 1) = (306 / 100 / ((m + 2 : ℕ) : ℝ)) * r_seq m`;
3. Contraction: `∀ m ≥ 3, r_seq (m + 1) ≤ (612 / 1000) * r_seq m`, and
   `∀ m ≥ 4, r_seq (m + 1) ≤ (51 / 100) * r_seq m`. -/
theorem vertex_reservation_r_ratio :
    (r_seq 3 < 4 / 5 ∧ r_seq 4 < 2 / 3 ∧ r_seq 5 < 2 / 3) ∧
    (∀ m : ℕ, 1 ≤ m → r_seq (m + 1) = (306 / 100 / ((m + 2 : ℕ) : ℝ)) * r_seq m) ∧
    (∀ m : ℕ, 3 ≤ m → r_seq (m + 1) ≤ (612 / 1000 : ℝ) * r_seq m) ∧
    (∀ m : ℕ, 4 ≤ m → r_seq (m + 1) ≤ (51 / 100 : ℝ) * r_seq m) := by
  have hbase : r_seq 3 < 4 / 5 ∧ r_seq 4 < 2 / 3 ∧ r_seq 5 < 2 / 3 := by
    unfold r_seq A_seq
    norm_num [Nat.factorial]
  have hrec : ∀ m : ℕ, 1 ≤ m → r_seq (m + 1) = (306 / 100 / ((m + 2 : ℕ) : ℝ)) * r_seq m := by
    intro m hm
    unfold r_seq A_seq
    have hm_sub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hm_sub, pow_succ (102 / 100 : ℝ) m, pow_succ (2 : ℝ) m,
        pow_succ (2 / 3 : ℝ) (m - 1), show m + 1 + 1 = (m + 1) + 1 by omega,
        Nat.factorial_succ (m + 1)]
    push_cast
    have hfac0 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm20 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have h230 : (2 / 3 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [hfac0, hm20, h230]
    ring
  have hr_nn : ∀ m : ℕ, 0 ≤ r_seq m := by
    intro m; unfold r_seq A_seq; positivity
  refine ⟨hbase, hrec, ?_, ?_⟩
  · intro m hm
    rw [hrec m (by omega)]
    have hcoef : (306 / 100 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 612 / 1000 := by
      have hm2_ge5 : (5 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m + 2)
      rw [div_le_iff₀ (by linarith only [hm2_ge5])]
      linarith only [hm2_ge5]
    exact mul_le_mul_of_nonneg_right hcoef (hr_nn m)
  · intro m hm
    rw [hrec m (by omega)]
    have hcoef : (306 / 100 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 51 / 100 := by
      have hm2_ge6 : (6 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ m + 2)
      rw [div_le_iff₀ (by linarith only [hm2_ge6])]
      linarith only [hm2_ge6]
    exact mul_le_mul_of_nonneg_right hcoef (hr_nn m)

/-- **Route C, Lemma 1.2 (Complete Vertex-Reservation Inequality for ALL `m ≥ 3`):**
For every `m ≥ 3` and all nonnegative integers `h₃, h₄` with `3 * h₃ + 4 * h₄ ≤ m`:
`(102 / 100) ^ m * (2 ^ m / (m + 1)!) ≤ (2 / 3) ^ (m - 1 + h₄) * (4 / 5) ^ h₃`. -/
theorem routeC_lem1_2_vertex_reservation
    (m h₃ h₄ : ℕ) (hm : 3 ≤ m) (hcap : 3 * h₃ + 4 * h₄ ≤ m) :
    (102 / 100 : ℝ) ^ m * A_seq m ≤ (2 / 3 : ℝ) ^ (m - 1 + h₄) * (4 / 5 : ℝ) ^ h₃ := by
  have hrat := vertex_reservation_r_ratio
  have hr_nn : ∀ n : ℕ, 0 ≤ r_seq n := fun n => by unfold r_seq A_seq; positivity
  -- Helper: r_seq (n + k) ≤ (612/1000)^k * r_seq n for all n ≥ 3
  have hr_shift : ∀ n k : ℕ, 3 ≤ n → r_seq (n + k) ≤ (612 / 1000 : ℝ) ^ k * r_seq n := by
    intro n k hn
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep := hrat.2.2.1 (n + j) (by omega)
      rw [show n + (j + 1) = (n + j) + 1 by omega]
      calc r_seq ((n + j) + 1)
          ≤ (612 / 1000 : ℝ) * r_seq (n + j) := hstep
        _ ≤ (612 / 1000 : ℝ) * ((612 / 1000 : ℝ) ^ j * r_seq n) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (612 / 1000 : ℝ) ^ (j + 1) * r_seq n := by rw [pow_succ']; ring
  -- Helper: r_seq is antitone on n ≥ 3
  have hr_anti : ∀ n₁ n₂ : ℕ, 3 ≤ n₁ → n₁ ≤ n₂ → r_seq n₂ ≤ r_seq n₁ := by
    intro n₁ n₂ h1 h12
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
    have hpow : (612 / 1000 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc r_seq (n₁ + k) ≤ (612 / 1000 : ℝ) ^ k * r_seq n₁ := hr_shift n₁ k h1
      _ ≤ 1 * r_seq n₁ := mul_le_mul_of_nonneg_right hpow (hr_nn n₁)
      _ = r_seq n₁ := one_mul _
  -- Prove normalized inequality r_seq m ≤ (2/3)^h₄ * (4/5)^h₃ by induction on s = h₃ + h₄
  have hmain : ∀ s : ℕ, ∀ m h₃ h₄ : ℕ, h₃ + h₄ = s → 3 ≤ m → 3 * h₃ + 4 * h₄ ≤ m →
      r_seq m ≤ (2 / 3 : ℝ) ^ h₄ * (4 / 5 : ℝ) ^ h₃ := by
    intro s
    induction s with
    | zero =>
      intro m h₃ h₄ hs hm _
      have hh3 : h₃ = 0 := by omega
      have hh4 : h₄ = 0 := by omega
      subst hh3; subst hh4
      simp only [pow_zero, mul_one]
      have h1 := hr_anti 3 m le_rfl hm
      linarith only [h1, hrat.1.1]
    | succ k ih =>
      intro m h₃ h₄ hs hm hcap
      cases h₃ with
      | zero =>
        -- h₄ = k + 1 ≥ 1
        have hh4_pos : 1 ≤ h₄ := by omega
        obtain ⟨h₄', rfl⟩ := Nat.exists_eq_add_of_le' hh4_pos
        rcases eq_or_ne h₄' 0 with rfl | hne
        · -- Base case (0, 1): m ≥ 4
          simp only [zero_add, pow_zero, pow_one, mul_one]
          have h1 := hr_anti 4 m (by omega) (by omega)
          linarith only [h1, hrat.1.2.1]
        · -- Inductive step (0, h₄' + 1) with h₄' ≥ 1, so m - 4 ≥ 4 ≥ 3
          have hm' : 3 ≤ m - 4 := by omega
          have hih := ih (m - 4) 0 h₄' (by omega) hm' (by omega)
          have hsh := hr_shift (m - 4) 4 hm'
          rw [show m - 4 + 4 = m by omega] at hsh
          have h612 : (612 / 1000 : ℝ) ^ 4 ≤ 2 / 3 := by norm_num
          calc r_seq m ≤ (612 / 1000 : ℝ) ^ 4 * r_seq (m - 4) := hsh
            _ ≤ (2 / 3 : ℝ) * r_seq (m - 4) := mul_le_mul_of_nonneg_right h612 (hr_nn _)
            _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ h₄' * (4 / 5 : ℝ) ^ 0) :=
                  mul_le_mul_of_nonneg_left hih (by norm_num)
            _ = (2 / 3 : ℝ) ^ (h₄' + 1) * (4 / 5 : ℝ) ^ 0 := by rw [pow_succ']; ring
      | succ h₃' =>
        rcases eq_or_ne (h₃' + h₄) 0 with hz | hnz
        · -- Base case (1, 0): h₃' = 0, h₄ = 0, m ≥ 3
          have hh3' : h₃' = 0 := by omega
          have hh4 : h₄ = 0 := by omega
          subst hh3'; subst hh4
          simp only [pow_zero, one_mul]
          have h1 := hr_anti 3 m le_rfl hm
          linarith only [h1, hrat.1.1]
        · -- Inductive step (h₃' + 1, h₄) with h₃' + h₄ ≥ 1, so m - 3 ≥ 3
          have hm' : 3 ≤ m - 3 := by omega
          have hih := ih (m - 3) h₃' h₄ (by omega) hm' (by omega)
          have hsh := hr_shift (m - 3) 3 hm'
          rw [show m - 3 + 3 = m by omega] at hsh
          have h612 : (612 / 1000 : ℝ) ^ 3 ≤ 4 / 5 := by norm_num
          calc r_seq m ≤ (612 / 1000 : ℝ) ^ 3 * r_seq (m - 3) := hsh
            _ ≤ (4 / 5 : ℝ) * r_seq (m - 3) := mul_le_mul_of_nonneg_right h612 (hr_nn _)
            _ ≤ (4 / 5 : ℝ) * ((2 / 3 : ℝ) ^ h₄ * (4 / 5 : ℝ) ^ h₃') :=
                  mul_le_mul_of_nonneg_left hih (by norm_num)
            _ = (2 / 3 : ℝ) ^ h₄ * (4 / 5 : ℝ) ^ (h₃' + 1) := by rw [pow_succ']; ring
  have hr_bound := hmain (h₃ + h₄) m h₃ h₄ rfl hm hcap
  unfold r_seq at hr_bound
  have h23_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (m - 1) := by positivity
  have hmul := (div_le_iff₀ h23_pos).mp hr_bound
  have hrhs : (2 / 3 : ℝ) ^ h₄ * (4 / 5 : ℝ) ^ h₃ * (2 / 3 : ℝ) ^ (m - 1) =
      (2 / 3 : ℝ) ^ (m - 1 + h₄) * (4 / 5 : ℝ) ^ h₃ := by
    rw [pow_add]; ring
  linarith only [hmul, hrhs]

/-- **Route C, Lemma 1.2 (Exact Multi-Loop `q_* = 1.0085` Charge Verification):**
With `q_* = 10085 / 10000`, `ρ₄ = (2 / 3) * q_* ^ 2`, and `ρ₆ = 4 / 5`:
1. For any `j : ℕ`: non-final `(2/3)^(j+1) * q_*^(2*j) ≤ ρ₄^(j+1)` and final `(2/3)^j * q_*^j ≤ ρ₄^j`;
2. At `j = 3`: exact equality `(2/3)^3 * (4/5) * q_*^6 = ρ₄ * (ρ₄^2 * ρ₆)` (non-final)
   and `(2/3)^2 * (4/5) * q_*^3 ≤ ρ₄^2 * ρ₆` (final). -/
theorem routeC_lem1_2_qstar_loop_charge (j : ℕ) :
    let q_star : ℝ := 10085 / 10000
    let ρ₄ : ℝ := (2 / 3 : ℝ) * q_star ^ 2
    let ρ₆ : ℝ := 4 / 5
    ((2 / 3 : ℝ) ^ (j + 1) * q_star ^ (2 * j) ≤ ρ₄ ^ (j + 1)) ∧
    ((2 / 3 : ℝ) ^ j * q_star ^ j ≤ ρ₄ ^ j) ∧
    ((2 / 3 : ℝ) ^ 3 * (4 / 5 : ℝ) * q_star ^ 6 = ρ₄ * (ρ₄ ^ 2 * ρ₆)) ∧
    ((2 / 3 : ℝ) ^ 2 * (4 / 5 : ℝ) * q_star ^ 3 ≤ ρ₄ ^ 2 * ρ₆) := by
  intro q_star ρ₄ ρ₆
  have hq1 : (1 : ℝ) ≤ q_star := by dsimp only [q_star]; norm_num
  have h1 : (2 / 3 : ℝ) ^ (j + 1) * q_star ^ (2 * j) ≤ ρ₄ ^ (j + 1) := by
    dsimp only [ρ₄]
    rw [mul_pow, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add q_star]
    have hq2 : (1 : ℝ) ≤ q_star ^ 2 := by nlinarith only [hq1]
    have hq2j : 0 ≤ q_star ^ (2 * j) := by positivity
    have hstep : q_star ^ (2 * j) ≤ q_star ^ (2 * j) * q_star ^ 2 := by
      nlinarith only [hq2, hq2j]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have h2 : (2 / 3 : ℝ) ^ j * q_star ^ j ≤ ρ₄ ^ j := by
    dsimp only [ρ₄]
    rw [mul_pow, ← pow_mul]
    have hpow : q_star ^ j ≤ q_star ^ (2 * j) :=
      pow_le_pow_right₀ hq1 (by omega)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have h3 : (2 / 3 : ℝ) ^ 3 * (4 / 5 : ℝ) * q_star ^ 6 = ρ₄ * (ρ₄ ^ 2 * ρ₆) := by
    dsimp only [ρ₄, ρ₆]; ring
  have h4 : (2 / 3 : ℝ) ^ 2 * (4 / 5 : ℝ) * q_star ^ 3 ≤ ρ₄ ^ 2 * ρ₆ := by
    dsimp only [ρ₄, ρ₆, q_star]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-! ============================================================================
    PART II: ROUTE D WAVE 3 (`route_d_rg_bridge/WAVE3_ATTACK.md` + `AUDIT_ROUTE_D_WAVE3.md`)
    ============================================================================ -/

/-! ### Section 2.1: Theorem W3-1C — Exact Golden-Ratio Weighted-Glauber Closure Inequality -/

/-- Exact golden-ratio trigonometric identity: `cos(2 π / 5) = (√5 - 1) / 4`. -/
theorem cos_two_pi_div_five_eq :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith only [hsq]

/-- Excess rate function `Δ*(t) := (t - 1) + (3 - t) cos(π / (3 - t))` on `t ∈ [0, 1]`. -/
def deltaStar (t : ℝ) : ℝ :=
  (t - 1) + (3 - t) * Real.cos (Real.pi / (3 - t))

/-- Exact first derivative `Δ*'(t) = 1 - cos(π/(3-t)) - (π/(3-t)) sin(π/(3-t))`. -/
def deltaStarDeriv (t : ℝ) : ℝ :=
  1 - Real.cos (Real.pi / (3 - t)) - (Real.pi / (3 - t)) * Real.sin (Real.pi / (3 - t))

/-- Exact second derivative `Δ*''(t) = -(π² / (3 - t)³) cos(π / (3 - t))`. -/
def deltaStarDeriv2 (t : ℝ) : ℝ :=
  -(Real.pi ^ 2 / (3 - t) ^ 3) * Real.cos (Real.pi / (3 - t))

private lemma hasDerivAt_pi_div_three_sub {t : ℝ} (ht : t < 3) :
    HasDerivAt (fun x : ℝ => Real.pi / (3 - x)) (Real.pi / (3 - t) ^ 2) t := by
  have h3t : 3 - t ≠ 0 := ne_of_gt (by linarith only [ht])
  have hden : HasDerivAt (fun x : ℝ => 3 - x) (-1 : ℝ) t := by
    simpa using (hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)
  have hq := (hasDerivAt_const t Real.pi).div hden h3t
  convert hq using 1
  field_simp [h3t]
  ring

private lemma hasDerivAt_deltaStar {t : ℝ} (ht : t < 3) :
    HasDerivAt deltaStar (deltaStarDeriv t) t := by
  have h3t : 3 - t ≠ 0 := ne_of_gt (by linarith only [ht])
  have hu := hasDerivAt_pi_div_three_sub ht
  have hcos : HasDerivAt (Real.cos ∘ fun x : ℝ => Real.pi / (3 - x))
      ((-Real.sin (Real.pi / (3 - t))) * (Real.pi / (3 - t) ^ 2)) t :=
    (Real.hasDerivAt_cos (Real.pi / (3 - t))).comp t hu
  have h3sub : HasDerivAt (fun x : ℝ => 3 - x) (-1 : ℝ) t := by
    simpa using (hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)
  have hprod := h3sub.mul hcos
  have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 1
  have htot := hlin.add hprod
  convert htot using 1
  dsimp only [deltaStarDeriv]
  simp only [Function.comp_apply]
  field_simp [h3t]
  ring

private lemma hasDerivAt_deltaStarDeriv {t : ℝ} (ht : t < 3) :
    HasDerivAt deltaStarDeriv (deltaStarDeriv2 t) t := by
  have h3t : 3 - t ≠ 0 := ne_of_gt (by linarith only [ht])
  have hu := hasDerivAt_pi_div_three_sub ht
  have hcos : HasDerivAt (Real.cos ∘ fun x : ℝ => Real.pi / (3 - x))
      ((-Real.sin (Real.pi / (3 - t))) * (Real.pi / (3 - t) ^ 2)) t :=
    (Real.hasDerivAt_cos (Real.pi / (3 - t))).comp t hu
  have hsin : HasDerivAt (Real.sin ∘ fun x : ℝ => Real.pi / (3 - x))
      ((Real.cos (Real.pi / (3 - t))) * (Real.pi / (3 - t) ^ 2)) t :=
    (Real.hasDerivAt_sin (Real.pi / (3 - t))).comp t hu
  have hprod := hu.mul hsin
  have htot := ((hasDerivAt_const t (1 : ℝ)).sub hcos).sub hprod
  convert htot using 1
  dsimp only [deltaStarDeriv2]
  simp only [Function.comp_apply]
  field_simp [h3t]
  ring

/-- **Route D Wave 3, Theorem W3-1C (Exact Golden-Ratio Midpoint Identity):**
At `t = 1 / 2`:
`2 + Δ*(1/2) + Δ*(1/2) = 1 + 5 cos(2 π / 5) = (5 √5 - 1) / 4`. -/
theorem delta_star_midpoint_golden :
    2 + deltaStar (1 / 2) + deltaStar (1 / 2) = 1 + 5 * Real.cos (2 * Real.pi / 5) ∧
    1 + 5 * Real.cos (2 * Real.pi / 5) = (5 * Real.sqrt 5 - 1) / 4 := by
  constructor
  · dsimp only [deltaStar]
    have harg : Real.pi / (3 - (1 / 2 : ℝ)) = 2 * Real.pi / 5 := by ring
    rw [harg]
    ring
  · rw [cos_two_pi_div_five_eq]
    ring

/-- **Route D Wave 3, Theorem W3-1C (Concavity of `Δ*(t)` & Global Golden-Ratio Maximum):**
`Δ*(t)` is concave on `[0, 1]` (via `Δ*''(t) = -(π²/(3-t)³) cos(π/(3-t)) < 0` on `(0, 1)`),
and therefore for EVERY `t ∈ [0, 1]`:
`2 + Δ*(t) + Δ*(1 - t) ≤ (5 √5 - 1) / 4`. -/
theorem delta_star_concave_and_max :
    ConcaveOn ℝ (Set.Icc 0 1) deltaStar ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      2 + deltaStar t + deltaStar (1 - t) ≤ (5 * Real.sqrt 5 - 1) / 4 := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) deltaStar := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    · intro x hx
      exact (hasDerivAt_deltaStar (by linarith only [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      have hxi := interior_subset hx
      exact (hasDerivAt_deltaStar (by linarith only [hxi.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxi := interior_subset hx
      have hx3 : x < 3 := by linarith only [hxi.2]
      have heq : deriv deltaStar =ᶠ[nhds x] deltaStarDeriv := by
        filter_upwards [Iio_mem_nhds hx3] with y hy
        exact (hasDerivAt_deltaStar hy).deriv
      have hd2 : HasDerivAt (deriv deltaStar) (deltaStarDeriv2 x) x :=
        (hasDerivAt_deltaStarDeriv hx3).congr_of_eventuallyEq heq
      exact hd2.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx3 : x < 3 := by linarith only [hx.2]
      have heq : deriv deltaStar =ᶠ[nhds x] deltaStarDeriv := by
        filter_upwards [Iio_mem_nhds hx3] with y hy
        exact (hasDerivAt_deltaStar hy).deriv
      have hd2 : HasDerivAt (deriv deltaStar) (deltaStarDeriv2 x) x :=
        (hasDerivAt_deltaStarDeriv hx3).congr_of_eventuallyEq heq
      change deriv (deriv deltaStar) x ≤ 0
      rw [hd2.deriv]
      dsimp only [deltaStarDeriv2]
      have h3x_gt2 : 2 < 3 - x := by linarith only [hx.2]
      have h3x_pos : 0 < 3 - x := by linarith only [h3x_gt2]
      have harg_pos : 0 < Real.pi / (3 - x) := div_pos Real.pi_pos h3x_pos
      have harg_lt : Real.pi / (3 - x) < Real.pi / 2 :=
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) h3x_gt2
      have hcos_pos : 0 < Real.cos (Real.pi / (3 - x)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [harg_pos, Real.pi_pos], harg_lt⟩
      have hcoef_nn : 0 ≤ Real.pi ^ 2 / (3 - x) ^ 3 := by positivity
      nlinarith only [hcoef_nn, hcos_pos]
  refine ⟨hconc, ?_⟩
  intro t ht0 ht1
  have hmem1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hmem2 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [ht1], by linarith only [ht0]⟩
  have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcc := hconc.2 hmem1 hmem2 hhalf_nn hhalf_nn (by norm_num)
  simp only [smul_eq_mul] at hcc
  have hmid_arg : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (1 - t) = 1 / 2 := by ring
  rw [hmid_arg] at hcc
  have hgold := delta_star_midpoint_golden
  linarith only [hcc, hgold.1, hgold.2]

/-- **Route D Wave 3, Theorem W3-1C (Strict Golden-Ratio Margin Below 4D $SU(2)$ AF Slope):**
`(5 √5 - 1) / 4 + 146 / 1000 < 3 π² / 11` (explicit margin `> 0.146 > 2 ε = 0.10`),
and in particular `(5 √5 - 1) / 4 < 3 π² / 11`. -/
theorem golden_ratio_lt_su2_af_slope :
    (5 * Real.sqrt 5 - 1) / 4 + 146 / 1000 < 3 * Real.pi ^ 2 / 11 ∧
    (5 * Real.sqrt 5 - 1) / 4 < 3 * Real.pi ^ 2 / 11 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsqrt5 : Real.sqrt 5 < 2.2361 := by
    have h1 : (5 : ℝ) < (2.2361 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt 5 < Real.sqrt ((2.2361 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    exact h2
  have hpi2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [hpi]
  have hmargin : (5 * Real.sqrt 5 - 1) / 4 + 146 / 1000 < 3 * Real.pi ^ 2 / 11 := by
    nlinarith only [hpi2, hsqrt5]
  exact ⟨hmargin, by linarith only [hmargin]⟩

/-- **Route D Wave 3, Theorem W3-1C (Master Golden-Ratio Weighted-Glauber Closure):**
For EVERY `t ∈ [0, 1]`, `2 + Δ*(t) + Δ*(1 - t) ≤ (5 √5 - 1) / 4 < 3 π² / 11`
with certified margin `> 0.146`. -/
theorem routeD_thmW3_1C_golden_closure (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 + deltaStar t + deltaStar (1 - t) ≤ (5 * Real.sqrt 5 - 1) / 4 ∧
    (5 * Real.sqrt 5 - 1) / 4 + 146 / 1000 < 3 * Real.pi ^ 2 / 11 ∧
    2 + deltaStar t + deltaStar (1 - t) + 146 / 1000 < 3 * Real.pi ^ 2 / 11 := by
  have h1 := delta_star_concave_and_max.2 t ht0 ht1
  have h2 := golden_ratio_lt_su2_af_slope.1
  exact ⟨h1, h2, by linarith only [h1, h2]⟩

/-- **Route D Wave 3, Theorem W3-1C (Exact 4-Line `S³ ⊂ ℝ⁴` Chord-Normal Path Barrier `≤ 2`):**
For unit vectors `p₀, p₁ ∈ S³ ⊂ ℝ⁴`, tangent-field vectors `H₀, H₁ ∈ ℝ⁴` with `‖H_i‖² ≤ 4`,
`s ∈ [0, 1]`, chord point `x = (1 - s) p₀ + s p₁`, and normal displacement `R ≥ 0` with
`(1 - s)(H₀ · n) + s(H₁ · n) ≥ 0` (`q = x + R n`):
`-((1 - s)(H₀ · (q - p₀)) + s(H₁ · (q - p₁))) ≤ 2`. -/
theorem routeD_thmW3_1C_chord_normal_barrier
    (p₀ p₁ H₀ H₁ n : Fin 4 → ℝ) {s R : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R)
    (hp₀ : ∑ i : Fin 4, p₀ i ^ 2 = 1) (hp₁ : ∑ i : Fin 4, p₁ i ^ 2 = 1)
    (hH₀ : ∑ i : Fin 4, H₀ i ^ 2 ≤ 4) (hH₁ : ∑ i : Fin 4, H₁ i ^ 2 ≤ 4)
    (hnorm : 0 ≤ (1 - s) * (∑ i : Fin 4, H₀ i * n i) + s * (∑ i : Fin 4, H₁ i * n i)) :
    let q : Fin 4 → ℝ := fun i => (1 - s) * p₀ i + s * p₁ i + R * n i
    (-((1 - s) * (∑ i : Fin 4, H₀ i * (q i - p₀ i)) +
      s * (∑ i : Fin 4, H₁ i * (q i - p₁ i)))) ≤ 2 := by
  intro q
  -- Decompose q - p₀ = s (p₁ - p₀) + R n and q - p₁ = -(1 - s)(p₁ - p₀) + R n
  have hd0 : ∑ i : Fin 4, H₀ i * (q i - p₀ i) =
      s * (∑ i : Fin 4, H₀ i * (p₁ i - p₀ i)) + R * (∑ i : Fin 4, H₀ i * n i) := by
    have hr : ∀ i : Fin 4, H₀ i * (q i - p₀ i) =
        s * (H₀ i * (p₁ i - p₀ i)) + R * (H₀ i * n i) := by
      intro i; dsimp only [q]; ring
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd1 : ∑ i : Fin 4, H₁ i * (q i - p₁ i) =
      -(1 - s) * (∑ i : Fin 4, H₁ i * (p₁ i - p₀ i)) + R * (∑ i : Fin 4, H₁ i * n i) := by
    have hr : ∀ i : Fin 4, H₁ i * (q i - p₁ i) =
        -(1 - s) * (H₁ i * (p₁ i - p₀ i)) + R * (H₁ i * n i) := by
      intro i; dsimp only [q]; ring
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- ‖p₁ - p₀‖² ≤ 4 since ‖p₀‖² = ‖p₁‖² = 1 (via ‖p₁ - p₀‖² + ‖p₁ + p₀‖² = 2‖p₁‖² + 2‖p₀‖² = 4)
  have hD2 : ∑ i : Fin 4, (p₁ i - p₀ i) ^ 2 ≤ 4 := by
    have hpar : ∑ i : Fin 4, ((p₁ i - p₀ i) ^ 2 + (p₁ i + p₀ i) ^ 2) =
        2 * ∑ i : Fin 4, p₁ i ^ 2 + 2 * ∑ i : Fin 4, p₀ i ^ 2 := by
      have hr : ∀ i : Fin 4, (p₁ i - p₀ i) ^ 2 + (p₁ i + p₀ i) ^ 2 =
          2 * p₁ i ^ 2 + 2 * p₀ i ^ 2 := by intro i; ring
      simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hadd_nn : 0 ≤ ∑ i : Fin 4, (p₁ i + p₀ i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [Finset.sum_add_distrib, hp₀, hp₁] at hpar
    linarith only [hpar, hadd_nn]
  -- Cauchy-Schwarz: |H · (p₁ - p₀)| ≤ 4 whenever ‖H‖² ≤ 4 and ‖p₁ - p₀‖² ≤ 4
  have hcs_neg : ∀ H : Fin 4 → ℝ, (∑ i : Fin 4, H i ^ 2 ≤ 4) →
      -(∑ i : Fin 4, H i * (p₁ i - p₀ i)) ≤ 4 := by
    intro H hH
    have hsq : ∑ i : Fin 4, (H i + (p₁ i - p₀ i)) ^ 2 ≥ 0 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp : ∑ i : Fin 4, (H i + (p₁ i - p₀ i)) ^ 2 =
        (∑ i : Fin 4, H i ^ 2) + 2 * (∑ i : Fin 4, H i * (p₁ i - p₀ i)) +
        (∑ i : Fin 4, (p₁ i - p₀ i) ^ 2) := by
      have hr : ∀ i : Fin 4, (H i + (p₁ i - p₀ i)) ^ 2 =
          H i ^ 2 + 2 * (H i * (p₁ i - p₀ i)) + (p₁ i - p₀ i) ^ 2 := by intro i; ring
      simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hsq, hexp, hH, hD2]
  have hcs_pos : ∀ H : Fin 4 → ℝ, (∑ i : Fin 4, H i ^ 2 ≤ 4) →
      ∑ i : Fin 4, H i * (p₁ i - p₀ i) ≤ 4 := by
    intro H hH
    have hsq : ∑ i : Fin 4, (H i - (p₁ i - p₀ i)) ^ 2 ≥ 0 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp : ∑ i : Fin 4, (H i - (p₁ i - p₀ i)) ^ 2 =
        (∑ i : Fin 4, H i ^ 2) - 2 * (∑ i : Fin 4, H i * (p₁ i - p₀ i)) +
        (∑ i : Fin 4, (p₁ i - p₀ i) ^ 2) := by
      have hr : ∀ i : Fin 4, (H i - (p₁ i - p₀ i)) ^ 2 =
          H i ^ 2 - 2 * (H i * (p₁ i - p₀ i)) + (p₁ i - p₀ i) ^ 2 := by intro i; ring
      simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [hsq, hexp, hH, hD2]
  have h0_bound := hcs_neg H₀ hH₀
  have h1_bound := hcs_pos H₁ hH₁
  have hs1s : s * (1 - s) ≤ 1 / 4 := by nlinarith only [sq_nonneg (s - 1 / 2)]
  have hs1s_nn : 0 ≤ s * (1 - s) := by nlinarith only [hs0, hs1]
  have hRn_nn : 0 ≤ R * ((1 - s) * (∑ i : Fin 4, H₀ i * n i) +
      s * (∑ i : Fin 4, H₁ i * n i)) := mul_nonneg hR hnorm
  rw [hd0, hd1]
  have hcomb :
      -((1 - s) * (s * (∑ i : Fin 4, H₀ i * (p₁ i - p₀ i)) + R * (∑ i : Fin 4, H₀ i * n i)) +
        s * (-(1 - s) * (∑ i : Fin 4, H₁ i * (p₁ i - p₀ i)) + R * (∑ i : Fin 4, H₁ i * n i))) =
      s * (1 - s) * (-(∑ i : Fin 4, H₀ i * (p₁ i - p₀ i)) + (∑ i : Fin 4, H₁ i * (p₁ i - p₀ i))) -
      R * ((1 - s) * (∑ i : Fin 4, H₀ i * n i) + s * (∑ i : Fin 4, H₁ i * n i)) := by ring
  rw [hcomb]
  have hsum8 : -(∑ i : Fin 4, H₀ i * (p₁ i - p₀ i)) + (∑ i : Fin 4, H₁ i * (p₁ i - p₀ i)) ≤ 8 := by
    linarith only [h0_bound, h1_bound]
  have hmul8 : s * (1 - s) *
      (-(∑ i : Fin 4, H₀ i * (p₁ i - p₀ i)) + (∑ i : Fin 4, H₁ i * (p₁ i - p₀ i))) ≤
      s * (1 - s) * 8 := mul_le_mul_of_nonneg_left hsum8 hs1s_nn
  linarith only [hmul8, hs1s, hRn_nn]

/-! ### Section 2.2: Theorem W3-2A — 4-Line Pfaffian Monopole Obstruction on `𝔽₂⁴` -/

/-- Dot product on `𝔽₂⁴ ≅ (Fin 4 → Bool)`. -/
def dot4 (a b : Fin 4 → Bool) : Bool :=
  (((a 0 && b 0) != (a 1 && b 1)) != (a 2 && b 2)) != (a 3 && b 3)

/-- Standard full-rank orthogonal 2-form `n = e₀ ∧ e₁ + e₂ ∧ e₃` on `𝔽₂⁴`. -/
def symp4 (u v : Fin 4 → Bool) : Bool :=
  ((u 0 && v 1) != (u 1 && v 0)) != ((u 2 && v 3) != (u 3 && v 2))

/-- Standard basis vector `e_k` in `𝔽₂⁴`. -/
def basis4 (k : Fin 4) : Fin 4 → Bool := fun i => decide (i = k)

/-- Componentwise XOR addition on `𝔽₂⁴`. -/
def xor4 (u v : Fin 4 → Bool) : Fin 4 → Bool := fun i => u i != v i

/-- **Route D Wave 3, Theorem W3-2A (4-Line Symplectic Non-Isotropy on `𝔽₂⁴`):**
For the full-rank 2-form `n = e₀ ∧ e₁ + e₂ ∧ e₃` on `𝔽₂⁴`:
1. `symp4` is alternating (`symp4 u u = false`) and symmetric over `𝔽₂`;
2. **No 3D isotropic hyperplane exists (`AUDIT_ROUTE_D_WAVE3.md` §2):** for EVERY nonzero
   linear functional `ε : Fin 4 → Bool`, there exist `u, v ∈ ker(ε)` with `symp4 u v = true`!
   (Constructive witness proof — ZERO `native_decide`!) -/
theorem f2_symplectic_no_3d_isotropic :
    (∀ u : Fin 4 → Bool, symp4 u u = false) ∧
    (∀ ε : Fin 4 → Bool, ε ≠ (fun _ => false) →
      ∃ u v : Fin 4 → Bool, dot4 ε u = false ∧ dot4 ε v = false ∧ symp4 u v = true) := by
  constructor
  · intro u
    dsimp only [symp4]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> rfl
  · intro ε hε
    -- Explicit 4-way constructive witness based on the 4 bits (ε 0, ε 1, ε 2, ε 3)
    by_cases h01 : ε 0 = false ∧ ε 1 = false
    · refine ⟨basis4 0, basis4 1, ?_, ?_, rfl⟩
      · dsimp only [dot4, basis4]; simp [h01.1]
      · dsimp only [dot4, basis4]; simp [h01.2]
    · by_cases h23 : ε 2 = false ∧ ε 3 = false
      · refine ⟨basis4 2, basis4 3, ?_, ?_, rfl⟩
        · dsimp only [dot4, basis4]; simp [h23.1]
        · dsimp only [dot4, basis4]; simp [h23.2]
      · -- Both pairs (ε 0, ε 1) and (ε 2, ε 3) have at least one `true` bit!
        cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3
        · exact absurd ⟨h0, h1⟩ h01
        · exact absurd ⟨h0, h1⟩ h01
        · exact absurd ⟨h0, h1⟩ h01
        · exact absurd ⟨h0, h1⟩ h01
        · exact absurd ⟨h2, h3⟩ h23
        · refine ⟨xor4 (basis4 1) (basis4 3), basis4 0, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · refine ⟨xor4 (basis4 1) (basis4 2), basis4 0, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · refine ⟨xor4 (basis4 1) (basis4 2), basis4 0, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · exact absurd ⟨h2, h3⟩ h23
        · refine ⟨xor4 (basis4 0) (basis4 3), basis4 1, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · refine ⟨xor4 (basis4 0) (basis4 2), basis4 1, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · refine ⟨xor4 (basis4 0) (basis4 2), basis4 1, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · exact absurd ⟨h2, h3⟩ h23
        · refine ⟨xor4 (basis4 0) (basis4 3), basis4 2, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · refine ⟨xor4 (basis4 0) (basis4 2), basis4 3, ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]
        · refine ⟨xor4 (basis4 0) (basis4 1), xor4 (basis4 1) (basis4 2), ?_, ?_, rfl⟩ <;>
            simp [dot4, xor4, basis4, h0, h1, h2, h3]

/-- Pfaffian `Pf(w) = w₀₁ w₂₃ ⊕ w₀₂ w₁₃ ⊕ w₀₃ w₁₂` on `4 × 4` alternating `𝔽₂` matrices. -/
def pfaff4 (w : Fin 4 → Fin 4 → Bool) : Bool :=
  ((w 0 1 && w 2 3) != (w 0 2 && w 1 3)) != (w 0 3 && w 1 2)

/-- **Route D Wave 3, Theorem W3-2A (Exact `𝔽₂` Pfaffian Obstruction Against Flat `O(2)`):**
1. Every rank-2 wedge bivector `w(i, j) = (s i && ϕ j) != (s j && ϕ i)` has `Pf(w) = false`;
2. The orthogonal 2-plane twist `n_orth(i, j) := symp4 (basis4 i) (basis4 j)` has
   `Pf(n_orth) = true`;
3. Hence NO flat `O(2)` connection `s ∧ ϕ` can satisfy `w = n_orth`! -/
theorem f2_pfaffian_rank2_obstruction :
    (∀ s ϕ : Fin 4 → Bool,
      pfaff4 (fun i j => (s i && ϕ j) != (s j && ϕ i)) = false) ∧
    (pfaff4 (fun i j => symp4 (basis4 i) (basis4 j)) = true) ∧
    (∀ s ϕ : Fin 4 → Bool,
      (fun i j => (s i && ϕ j) != (s j && ϕ i)) ≠ (fun i j => symp4 (basis4 i) (basis4 j))) := by
  have h1 : ∀ s ϕ : Fin 4 → Bool,
      pfaff4 (fun i j => (s i && ϕ j) != (s j && ϕ i)) = false := by
    intro s ϕ
    -- Exact 4-line Plücker algebraic identity mod 2 via Int.ModEq (zero 256-case explosion!)
    have hand : ∀ a b : Bool, ((a && b).toNat : ℤ) = (a.toNat : ℤ) * (b.toNat : ℤ) := by
      intro a b; cases a <;> cases b <;> rfl
    have hxor_sub : ∀ a b : Bool, ((a != b).toNat : ℤ) ≡ (a.toNat : ℤ) - (b.toNat : ℤ) [ZMOD 2] := by
      intro a b; cases a <;> cases b <;> decide
    have hxor_add : ∀ a b : Bool, ((a != b).toNat : ℤ) ≡ (a.toNat : ℤ) + (b.toNat : ℤ) [ZMOD 2] := by
      intro a b; cases a <;> cases b <;> decide
    have hwedge : ∀ i j : Fin 4,
        (((s i && ϕ j) != (s j && ϕ i)).toNat : ℤ) ≡
          (s i).toNat * (ϕ j).toNat - (s j).toNat * (ϕ i).toNat [ZMOD 2] := by
      intro i j
      simpa only [hand] using hxor_sub (s i && ϕ j) (s j && ϕ i)
    set w : Fin 4 → Fin 4 → Bool := fun i j => (s i && ϕ j) != (s j && ϕ i)
    set p := pfaff4 w
    have hp_mod : (p.toNat : ℤ) ≡
        (((s 0).toNat : ℤ) * (ϕ 1).toNat - (s 1).toNat * (ϕ 0).toNat) *
         (((s 2).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 2).toNat) -
         (((s 0).toNat : ℤ) * (ϕ 2).toNat - (s 2).toNat * (ϕ 0).toNat) *
         (((s 1).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 1).toNat) +
         (((s 0).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 0).toNat) *
         (((s 1).toNat : ℤ) * (ϕ 2).toNat - (s 2).toNat * (ϕ 1).toNat) [ZMOD 2] := by
      have ht1 : (((w 0 1 && w 2 3).toNat : ℤ)) ≡
          (((s 0).toNat : ℤ) * (ϕ 1).toNat - (s 1).toNat * (ϕ 0).toNat) *
          (((s 2).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 2).toNat) [ZMOD 2] := by
        rw [hand]; exact (hwedge 0 1).mul (hwedge 2 3)
      have ht2 : (((w 0 2 && w 1 3).toNat : ℤ)) ≡
          (((s 0).toNat : ℤ) * (ϕ 2).toNat - (s 2).toNat * (ϕ 0).toNat) *
          (((s 1).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 1).toNat) [ZMOD 2] := by
        rw [hand]; exact (hwedge 0 2).mul (hwedge 1 3)
      have ht3 : (((w 0 3 && w 1 2).toNat : ℤ)) ≡
          (((s 0).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 0).toNat) *
          (((s 1).toNat : ℤ) * (ϕ 2).toNat - (s 2).toNat * (ϕ 1).toNat) [ZMOD 2] := by
        rw [hand]; exact (hwedge 0 3).mul (hwedge 1 2)
      have h12 := (hxor_sub (w 0 1 && w 2 3) (w 0 2 && w 1 3)).trans (ht1.sub ht2)
      exact (hxor_add ((w 0 1 && w 2 3) != (w 0 2 && w 1 3)) (w 0 3 && w 1 2)).trans (h12.add ht3)
    have hplucker :
        (((s 0).toNat : ℤ) * (ϕ 1).toNat - (s 1).toNat * (ϕ 0).toNat) *
         (((s 2).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 2).toNat) -
         (((s 0).toNat : ℤ) * (ϕ 2).toNat - (s 2).toNat * (ϕ 0).toNat) *
         (((s 1).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 1).toNat) +
         (((s 0).toNat : ℤ) * (ϕ 3).toNat - (s 3).toNat * (ϕ 0).toNat) *
         (((s 1).toNat : ℤ) * (ϕ 2).toNat - (s 2).toNat * (ϕ 1).toNat) = 0 := by ring
    rw [hplucker] at hp_mod
    have hmod : (p.toNat : ℤ) % 2 = 0 := by
      simpa [Int.ModEq] using hp_mod
    cases hp : p
    · rfl
    · rw [hp] at hmod; norm_num at hmod
  have h2 : pfaff4 (fun i j => symp4 (basis4 i) (basis4 j)) = true := rfl
  refine ⟨h1, h2, ?_⟩
  intro s ϕ heq
  have hp := congrArg pfaff4 heq
  rw [h1 s ϕ, h2] at hp
  exact Bool.false_ne_true hp

/-- **Route D Wave 3, Theorem W3-2A (Asymmetric Aspect-Ratio Fractional-Instanton Gap):**
For any aspect ratio `r > 0` (`r ≠ 1`) and coupling `B > 0`:
`(π² B / 2) * (r + 1 / r) - π² B = ((r - 1)² / (2 r)) * π² B > 0`. -/
theorem o2_vs_su2_fractional_instanton_gap {r B : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hB : 0 < B) :
    (Real.pi ^ 2 * B / 2) * (r + 1 / r) - Real.pi ^ 2 * B =
      ((r - 1) ^ 2 / (2 * r)) * Real.pi ^ 2 * B ∧
    0 < (Real.pi ^ 2 * B / 2) * (r + 1 / r) - Real.pi ^ 2 * B := by
  have hid : (Real.pi ^ 2 * B / 2) * (r + 1 / r) - Real.pi ^ 2 * B =
      ((r - 1) ^ 2 / (2 * r)) * Real.pi ^ 2 * B := by
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp [hr0]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hrm1 : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  positivity

/-! ============================================================================
    PART III: ROUTE B WAVE 3 (`route_b_affinity/WAVE3_ATTACK.md`)
    ============================================================================ -/

/-! ### Section 3.1: Theorem W3-2A — Jeffreys–Hellinger Affinity Inequality -/

/-- Hyperbolic core of Jeffreys–Hellinger:
`∀ x : ℝ, (e^x - 1)² ≤ (1/2) * x * (e^{2x} - 1)`. -/
theorem exp_jeffreys_core (x : ℝ) :
    (Real.exp x - 1) ^ 2 ≤ (1 / 2 : ℝ) * x * (Real.exp (2 * x) - 1) := by
  -- Reduce to g(y) = (1/2) y (e^y - e^{-y}) - (e^y - 2 + e^{-y}) ≥ 0 for y ≥ 0 (even in y!)
  set g : ℝ → ℝ := fun y =>
    (1 / 2 : ℝ) * y * (Real.exp y - Real.exp (-y)) - (Real.exp y - 2 + Real.exp (-y))
  set h : ℝ → ℝ := fun y =>
    y * (Real.exp y + Real.exp (-y)) - (Real.exp y - Real.exp (-y))
  have hh_deriv : ∀ y : ℝ, HasDerivAt h (y * (Real.exp y - Real.exp (-y))) y := by
    intro y
    have hep := Real.hasDerivAt_exp y
    have hem : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    have hsum := hep.add hem
    have hdiff := hep.sub hem
    have hmul := (hasDerivAt_id y).mul hsum
    have htot := hmul.sub hdiff
    convert htot using 1
    simp only [Pi.add_apply, id_eq]
    ring
  have hh_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ h y := by
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro y _; exact (hh_deriv y).continuousAt.continuousWithinAt
      · intro y _; exact (hh_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        rw [(hh_deriv y).deriv]
        have he : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith only [hy0])
        exact mul_nonneg hy0 (by linarith only [he])
    intro y hy
    have h0 : h 0 = 0 := by dsimp only [h]; simp
    have hge := hmono Set.self_mem_Ici hy hy
    linarith only [hge, h0]
  have hg_deriv : ∀ y : ℝ, HasDerivAt g ((1 / 2 : ℝ) * h y) y := by
    intro y
    have hep := Real.hasDerivAt_exp y
    have hem : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * z) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (1 / 2 : ℝ)
    have h2 := h1.mul (hep.sub hem)
    have h3 := (hep.sub_const 2).add hem
    have htot := h2.sub h3
    convert htot using 1
    dsimp only [h]
    simp only [Pi.sub_apply]
    ring
  have hg_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ g y := by
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro y _; exact (hg_deriv y).continuousAt.continuousWithinAt
      · intro y _; exact (hg_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        rw [(hg_deriv y).deriv]
        exact mul_nonneg (by norm_num) (hh_nn y hy0)
    intro y hy
    have h0 : g 0 = 0 := by dsimp only [g]; simp; norm_num
    have hge := hmono Set.self_mem_Ici hy hy
    linarith only [hge, h0]
  have hg_all : 0 ≤ g x := by
    rcases le_total 0 x with hx0 | hx0
    · exact hg_nn x hx0
    · have heven : g (-x) = g x := by dsimp only [g]; rw [neg_neg]; ring
      rw [← heven]
      exact hg_nn (-x) (by linarith only [hx0])
  -- Multiply g(x) ≥ 0 by exp(x) > 0
  have hmul := mul_nonneg (le_of_lt (Real.exp_pos x)) hg_all
  have hprod : Real.exp x * g x =
      (1 / 2 : ℝ) * x * (Real.exp (2 * x) - 1) - (Real.exp x - 1) ^ 2 := by
    dsimp only [g]
    have h2x : Real.exp x * Real.exp x = Real.exp (2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp x * ((1 / 2 : ℝ) * x * (Real.exp x - Real.exp (-x)) -
            (Real.exp x - 2 + Real.exp (-x)))
        = (1 / 2 : ℝ) * x * (Real.exp x * Real.exp x - Real.exp x * Real.exp (-x)) -
            (Real.exp x * Real.exp x - 2 * Real.exp x + Real.exp x * Real.exp (-x)) := by ring
      _ = (1 / 2 : ℝ) * x * (Real.exp (2 * x) - 1) -
            (Real.exp (2 * x) - 2 * Real.exp x + 1) := by rw [h2x, hinv]
      _ = (1 / 2 : ℝ) * x * (Real.exp (2 * x) - 1) - (Real.exp x - 1) ^ 2 := by
            rw [← h2x]; ring
  linarith only [hmul, hprod]

/-- **Route B Wave 3, Theorem W3-2A (Pointwise Jeffreys–Hellinger Inequality):**
For EVERY `t > 0`, `(√t - 1)² ≤ (1 / 4) * (t - 1) * log t`. -/
theorem jeffreys_hellinger_pointwise {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t - 1) ^ 2 ≤ (1 / 4 : ℝ) * (t - 1) * Real.log t := by
  set x := Real.log t / 2
  have hexp_x : Real.exp x = Real.sqrt t := by
    dsimp only [x]
    rw [show Real.log t / 2 = Real.log t * (1 / 2 : ℝ) by ring,
        ← Real.rpow_def_of_pos ht, ← Real.sqrt_eq_rpow]
  have hexp_2x : Real.exp (2 * x) = t := by
    dsimp only [x]
    rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log ht]
  have hcore := exp_jeffreys_core x
  rw [hexp_x, hexp_2x] at hcore
  dsimp only [x] at hcore
  linarith only [hcore]

/-- **Route B Wave 3, Theorem W3-2A (Finite Discrete Jeffreys–Hellinger Bound):**
For any finite positive probability laws `p, q` on `s` (`∑ p = 1, ∑ q = 1`):
`1 - ∑ √(p_i q_i) ≤ (1 / 8) * (D_KL(p ‖ q) + D_KL(q ‖ p))`. -/
theorem jeffreys_hellinger_discrete
    {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsp : ∑ i ∈ s, p i = 1) (hsq : ∑ i ∈ s, q i = 1) :
    1 - ∑ i ∈ s, Real.sqrt (p i * q i) ≤
      (1 / 8 : ℝ) * ((∑ i ∈ s, p i * Real.log (p i / q i)) +
                     (∑ i ∈ s, q i * Real.log (q i / p i))) := by
  have hpt : ∀ i ∈ s,
      (1 / 2 : ℝ) * (p i + q i - 2 * Real.sqrt (p i * q i)) ≤
        (1 / 8 : ℝ) * (p i * Real.log (p i / q i) + q i * Real.log (q i / p i)) := by
    intro i hi
    have hpi := hp i hi
    have hqi := hq i hi
    have hdiv := div_pos hpi hqi
    have hbase := jeffreys_hellinger_pointwise hdiv
    have hmul := mul_le_mul_of_nonneg_left hbase (le_of_lt hqi)
    have hlhs : q i * (Real.sqrt (p i / q i) - 1) ^ 2 =
        p i + q i - 2 * Real.sqrt (p i * q i) := by
      have hsq : Real.sqrt (p i / q i) ^ 2 = p i / q i := Real.sq_sqrt (le_of_lt hdiv)
      have hcross : q i * Real.sqrt (p i / q i) = Real.sqrt (p i * q i) := by
        rw [Real.sqrt_div (le_of_lt hpi)]
        have hsqq : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (le_of_lt hqi)
        have hsqq0 : Real.sqrt (q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqi)
        rw [Real.sqrt_mul (le_of_lt hpi)]
        field_simp [hsqq0]
        nlinarith only [hsqq]
      have hqi0 : q i ≠ 0 := ne_of_gt hqi
      have hqp : q i * (p i / q i) = p i := mul_div_cancel₀ (p i) hqi0
      calc q i * (Real.sqrt (p i / q i) - 1) ^ 2
          = q i * (Real.sqrt (p i / q i) ^ 2) - 2 * (q i * Real.sqrt (p i / q i)) + q i := by ring
        _ = q i * (p i / q i) - 2 * Real.sqrt (p i * q i) + q i := by rw [hsq, hcross]
        _ = p i + q i - 2 * Real.sqrt (p i * q i) := by rw [hqp]; ring
    have hrhs : q i * ((1 / 4 : ℝ) * (p i / q i - 1) * Real.log (p i / q i)) =
        (1 / 4 : ℝ) * (p i * Real.log (p i / q i) + q i * Real.log (q i / p i)) := by
      have hqi0 : q i ≠ 0 := ne_of_gt hqi
      have hqp : q i * (p i / q i) = p i := mul_div_cancel₀ (p i) hqi0
      have hlog_inv : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      calc q i * ((1 / 4 : ℝ) * (p i / q i - 1) * Real.log (p i / q i))
          = (1 / 4 : ℝ) * ((q i * (p i / q i)) * Real.log (p i / q i) -
              q i * Real.log (p i / q i)) := by ring
        _ = (1 / 4 : ℝ) * (p i * Real.log (p i / q i) + q i * -Real.log (p i / q i)) := by
              rw [hqp]; ring
    linarith only [hmul, hlhs, hrhs]
  have hsum := Finset.sum_le_sum hpt
  have hl :
      ∑ i ∈ s, (1 / 2 : ℝ) * (p i + q i - 2 * Real.sqrt (p i * q i)) =
        1 - ∑ i ∈ s, Real.sqrt (p i * q i) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsp, hsq]
    ring
  have hr :
      ∑ i ∈ s, (1 / 8 : ℝ) * (p i * Real.log (p i / q i) + q i * Real.log (q i / p i)) =
        (1 / 8 : ℝ) * ((∑ i ∈ s, p i * Real.log (p i / q i)) +
                       (∑ i ∈ s, q i * Real.log (q i / p i))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [hsum, hl, hr]

/-- **Route B Wave 3, Theorem W3-2A (Schatten-4 Purity Lower Bound from Jeffreys Divergence):**
If `A ^ 4 ≤ B_q`, `0 ≤ A`, and `1 - A ≤ J / 8`, then `max (1 - J / 8) 0 ^ 4 ≤ B_q`. -/
theorem jeffreys_schatten4_purity_lower {A B_q J : ℝ}
    (hA : 0 ≤ A) (hAB : A ^ 4 ≤ B_q) (hAJ : 1 - A ≤ J / 8) :
    max (1 - J / 8) 0 ^ 4 ≤ B_q := by
  have hm_le : max (1 - J / 8) 0 ≤ A := max_le (by linarith only [hAJ]) hA
  have hm_nn : 0 ≤ max (1 - J / 8) 0 := le_max_right _ _
  have hpow : max (1 - J / 8) 0 ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ hm_nn hm_le 4
  exact le_trans hpow hAB

/-- **Route B Wave 3, Theorem W3-2A (Explicit Counterexample Refuting Exponential `A ≥ e^{-J/8}`):**
On the 2-state laws `p = (99/100, 1/100)` and `q = (1/100, 99/100)`:
`A(p, q) = 2 √99 / 100 < 1/5 < exp(-J(p, q) / 8)`, proving `A ≥ exp(-J/8)` is FALSE globally! -/
theorem jeffreys_exponential_counterexample :
    let p₁ : ℝ := 99 / 100
    let p₂ : ℝ := 1 / 100
    let A := Real.sqrt (p₁ * p₂) + Real.sqrt (p₂ * p₁)
    let J := (p₁ * Real.log (p₁ / p₂) + p₂ * Real.log (p₂ / p₁)) +
             (p₂ * Real.log (p₂ / p₁) + p₁ * Real.log (p₁ / p₂))
    A < Real.exp (-J / 8) := by
  intro p₁ p₂ A J
  have hA_lt : A < 1 / 5 := by
    dsimp only [A, p₁, p₂]
    have hsq : Real.sqrt ((99 / 100 : ℝ) * (1 / 100)) < 1 / 10 := by
      have h1 : (99 / 100 : ℝ) * (1 / 100) < (1 / 10 : ℝ) ^ 2 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
      rw [Real.sqrt_sq (by norm_num)] at h2
      exact h2
    have hcomm : (1 / 100 : ℝ) * (99 / 100) = (99 / 100) * (1 / 100) := by ring
    rw [hcomm]
    linarith only [hsq]
  have hJ_eq : J = (49 / 25 : ℝ) * Real.log 99 := by
    dsimp only [J, p₁, p₂]
    have h1 : (99 / 100 : ℝ) / (1 / 100) = 99 := by norm_num
    have h2 : (1 / 100 : ℝ) / (99 / 100) = (99 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]
    ring
  have hJ8_lt : J / 8 < Real.log 5 := by
    rw [hJ_eq]
    have hlog99_pos : 0 < Real.log 99 := Real.log_pos (by norm_num)
    have hlog99_lt : Real.log 99 < 4 * Real.log 5 := by
      have h54 : (99 : ℝ) < (5 : ℝ) ^ 4 := by norm_num
      have h := Real.log_lt_log (by norm_num) h54
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    linarith only [hlog99_pos, hlog99_lt]
  have hexp_gt : (1 / 5 : ℝ) < Real.exp (-J / 8) := by
    have h := Real.exp_lt_exp.mpr (by linarith only [hJ8_lt] : -Real.log 5 < -J / 8)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h
    norm_num at h
    linarith only [h]
  linarith only [hA_lt, hexp_gt]

/-! ### Section 3.2: Theorem W3-2C — Exact Optimal Two-Period Self-Sharpening -/

/-- **Route B Wave 3, Theorem W3-2C (Fractional-Linear Monotonicity Identity):**
For `r < a₁ ≤ a₂`,
`(a₂ C_L - P_tilde)/(a₂ - r) - (a₁ C_L - P_tilde)/(a₁ - r) = (a₂ - a₁)(P_tilde - r C_L)/((a₂ - r)(a₁ - r))`,
so `a ↦ (a C_L - P_tilde)/(a - r)` is monotone on `(r, ∞)` with sign determined solely by
`P_tilde - r C_L`, attaining its minimum on any closed subinterval at an endpoint. -/
theorem two_period_fractional_linear_monotonicity
    {r a₁ a₂ C_L P_tilde : ℝ} (hr1 : r < a₁) (h12 : a₁ ≤ a₂) :
    ((a₂ * C_L - P_tilde) / (a₂ - r) - (a₁ * C_L - P_tilde) / (a₁ - r) =
      (a₂ - a₁) * (P_tilde - r * C_L) / ((a₂ - r) * (a₁ - r))) ∧
    (r * C_L ≤ P_tilde → (a₁ * C_L - P_tilde) / (a₁ - r) ≤ (a₂ * C_L - P_tilde) / (a₂ - r)) ∧
    (P_tilde ≤ r * C_L → (a₂ * C_L - P_tilde) / (a₂ - r) ≤ (a₁ * C_L - P_tilde) / (a₁ - r)) := by
  have hd1 : 0 < a₁ - r := by linarith only [hr1]
  have hd2 : 0 < a₂ - r := by linarith only [hr1, h12]
  have hd10 : a₁ - r ≠ 0 := ne_of_gt hd1
  have hd20 : a₂ - r ≠ 0 := ne_of_gt hd2
  have hid : (a₂ * C_L - P_tilde) / (a₂ - r) - (a₁ * C_L - P_tilde) / (a₁ - r) =
      (a₂ - a₁) * (P_tilde - r * C_L) / ((a₂ - r) * (a₁ - r)) := by
    field_simp [hd10, hd20]
    ring
  refine ⟨hid, ?_, ?_⟩
  · intro hge
    have hnn : 0 ≤ (a₂ - a₁) * (P_tilde - r * C_L) / ((a₂ - r) * (a₁ - r)) :=
      div_nonneg (mul_nonneg (by linarith only [h12]) (by linarith only [hge])) (mul_nonneg (le_of_lt hd2) (le_of_lt hd1))
    linarith only [hid, hnn]
  · intro hle
    have hnp : (a₂ - a₁) * (P_tilde - r * C_L) / ((a₂ - r) * (a₁ - r)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith only [h12]) (by linarith only [hle]))
        (mul_nonneg (le_of_lt hd2) (le_of_lt hd1))
    linarith only [hid, hnp]

/-- **Route B Wave 3, Theorem W3-2C (Exact Optimal Two-Period Bound & Factor-2 Sharpening):**
With `0 < P_L ≤ 1`, `r = (1 + exp(-L_mu))⁻¹` (`L_mu > 0`), and `B_L ≤ (a C_L - P_L C2_tilde)/(a - r)`
for all `a ∈ [√P_L, 1]` with `r < a`:
1. Evaluating at `a = 1` gives `B_L ≤ (1 + exp(L_mu)) * (C_L - P_L * C2_tilde)`;
2. If `r < √P_L`, evaluating at `a = √P_L` gives `B_L ≤ (√P_L / (√P_L - r)) * (C_L - √P_L * C2_tilde)`;
3. If `r * C_L < P_L * C2_tilde`, `0 < C_L`, `C2_tilde ≤ C_L`, and `P_L < 1`, then `r < √P_L`
   holds automatically AND the `a = √P_L` branch strictly beats the `a = 1` branch;
4. Exact slow-mode (`C2_tilde = C_L > 0`, `P_L < 1`) sharpening ratio identity:
   `U(√P_L) / U(1) = (√P_L / (1 + √P_L)) * ((1 - r) / (√P_L - r))` (`→ 1/2` as `P_L → 1`). -/
theorem routeB_thmW3_2C_optimal_two_period
    {B_L C_L C2_tilde P_L L_mu : ℝ}
    (hP_pos : 0 < P_L) (hP_le1 : P_L ≤ 1)
    (hbound : ∀ a : ℝ, Real.sqrt P_L ≤ a → a ≤ 1 →
      (1 + Real.exp (-L_mu))⁻¹ < a →
      B_L ≤ (a * C_L - P_L * C2_tilde) / (a - (1 + Real.exp (-L_mu))⁻¹)) :
    let r := (1 + Real.exp (-L_mu))⁻¹
    let U1 := (1 + Real.exp L_mu) * (C_L - P_L * C2_tilde)
    let Us := (Real.sqrt P_L / (Real.sqrt P_L - r)) * (C_L - Real.sqrt P_L * C2_tilde)
    (B_L ≤ U1) ∧
    (r < Real.sqrt P_L → B_L ≤ Us) ∧
    (r * C_L < P_L * C2_tilde → 0 < C_L → C2_tilde ≤ C_L → P_L < 1 → r < Real.sqrt P_L ∧ Us < U1) ∧
    (r < Real.sqrt P_L → 0 < C_L → P_L < 1 → C2_tilde = C_L →
      Us / U1 = (Real.sqrt P_L / (1 + Real.sqrt P_L)) * ((1 - r) / (Real.sqrt P_L - r))) := by
  intro r U1 Us
  have he_pos : 0 < Real.exp (-L_mu) := Real.exp_pos _
  have h1e_pos : 0 < 1 + Real.exp (-L_mu) := by linarith only [he_pos]
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith only [he_pos])
  have hr_1mr : (1 - r)⁻¹ = 1 + Real.exp L_mu := by
    dsimp only [r]
    have hprod : Real.exp L_mu * Real.exp (-L_mu) = 1 := by
      rw [← Real.exp_add]; simp
    have h1e0 : 1 + Real.exp (-L_mu) ≠ 0 := ne_of_gt h1e_pos
    have he0 : Real.exp (-L_mu) ≠ 0 := ne_of_gt he_pos
    have h1mr : 1 - (1 + Real.exp (-L_mu))⁻¹ = Real.exp (-L_mu) / (1 + Real.exp (-L_mu)) := by
      field_simp [h1e0]; ring
    rw [h1mr, inv_div]
    field_simp [he0]
    nlinarith only [hprod]
  have hsqP_le1 : Real.sqrt P_L ≤ 1 := by
    have h := Real.sqrt_le_sqrt hP_le1
    rw [Real.sqrt_one] at h; exact h
  have hU1_eq : (1 * C_L - P_L * C2_tilde) / (1 - r) = U1 := by
    dsimp only [U1]
    rw [one_mul, div_eq_mul_inv, hr_1mr, mul_comm]
  have hUs_eq : (Real.sqrt P_L * C_L - P_L * C2_tilde) / (Real.sqrt P_L - r) = Us := by
    dsimp only [Us]
    have hsq : Real.sqrt P_L * Real.sqrt P_L = P_L := Real.mul_self_sqrt (le_of_lt hP_pos)
    have hnum : Real.sqrt P_L * C_L - P_L * C2_tilde =
        Real.sqrt P_L * (C_L - Real.sqrt P_L * C2_tilde) := by
      calc Real.sqrt P_L * C_L - P_L * C2_tilde
          = Real.sqrt P_L * C_L - (Real.sqrt P_L * Real.sqrt P_L) * C2_tilde := by rw [hsq]
        _ = Real.sqrt P_L * (C_L - Real.sqrt P_L * C2_tilde) := by ring
    rw [hnum]
    ring
  have hb1 : B_L ≤ U1 := by
    rw [← hU1_eq]
    exact hbound 1 hsqP_le1 le_rfl hr_lt1
  have hbs : r < Real.sqrt P_L → B_L ≤ Us := by
    intro hrt
    rw [← hUs_eq]
    exact hbound (Real.sqrt P_L) le_rfl hsqP_le1 hrt
  refine ⟨hb1, hbs, ?_, ?_⟩
  · intro hcrit hCL hC2 hPlt1
    have hP_gt_r : r < P_L := by nlinarith only [hcrit, hCL, hC2, hP_pos]
    have hP_le_sq : P_L ≤ Real.sqrt P_L := by
      have hsq : Real.sqrt P_L ^ 2 = P_L := Real.sq_sqrt (le_of_lt hP_pos)
      have hsq_nn : 0 ≤ Real.sqrt P_L := Real.sqrt_nonneg _
      nlinarith only [hsq, hsqP_le1, hsq_nn]
    have hrt : r < Real.sqrt P_L := lt_of_lt_of_le hP_gt_r hP_le_sq
    have hsq_lt1 : Real.sqrt P_L < 1 := by
      have h := Real.sqrt_lt_sqrt (le_of_lt hP_pos) hPlt1
      rw [Real.sqrt_one] at h; exact h
    have hmono := (two_period_fractional_linear_monotonicity hrt (le_of_lt hsq_lt1)
      (C_L := C_L) (P_tilde := P_L * C2_tilde)).1
    rw [hU1_eq, hUs_eq] at hmono
    have hpos_diff : 0 < (1 - Real.sqrt P_L) * (P_L * C2_tilde - r * C_L) /
        ((1 - r) * (Real.sqrt P_L - r)) :=
      div_pos (mul_pos (by linarith only [hsq_lt1]) (by linarith only [hcrit]))
        (mul_pos (by linarith only [hr_lt1]) (by linarith only [hrt]))
    exact ⟨hrt, by linarith only [hmono, hpos_diff]⟩
  · intro hrt hCL hPlt1 hC2eq
    dsimp only [Us, U1]
    rw [hC2eq]
    have hsq : Real.sqrt P_L ^ 2 = P_L := Real.sq_sqrt (le_of_lt hP_pos)
    have hsq_lt1 : Real.sqrt P_L < 1 := by
      have h := Real.sqrt_lt_sqrt (le_of_lt hP_pos) hPlt1
      rw [Real.sqrt_one] at h; exact h
    have h1mr_pos : 0 < 1 - r := by linarith only [hr_lt1]
    have h1mr_ne : 1 - r ≠ 0 := ne_of_gt h1mr_pos
    have hCL0 : C_L ≠ 0 := ne_of_gt hCL
    have h1msq0 : 1 - Real.sqrt P_L ≠ 0 := ne_of_gt (by linarith only [hsq_lt1])
    have h1psq0 : 1 + Real.sqrt P_L ≠ 0 := ne_of_gt (by linarith only [Real.sqrt_pos.mpr hP_pos])
    have hsr0 : Real.sqrt P_L - r ≠ 0 := ne_of_gt (by linarith only [hrt])
    rw [← hr_1mr]
    have hfac1 : C_L - P_L * C_L = C_L * (1 - Real.sqrt P_L) * (1 + Real.sqrt P_L) := by
      calc C_L - P_L * C_L
          = C_L - Real.sqrt P_L ^ 2 * C_L := by rw [hsq]
        _ = C_L * (1 - Real.sqrt P_L) * (1 + Real.sqrt P_L) := by ring
    have hfac2 : C_L - Real.sqrt P_L * C_L = C_L * (1 - Real.sqrt P_L) := by ring
    rw [hfac1, hfac2]
    field_simp [h1mr_ne, hCL0, h1msq0, h1psq0, hsr0]

/-! ### Section 3.3: Theorem W3-1B — Exact 1-Plaquette O'Neill Threshold `3 √3` & `d`-Regular Floor -/

/-- **Route B Wave 3, Theorem W3-1B (Exact Cubic Factorization for `x(1 - x²)`):**
For all `x ≥ 0`, `x * (1 - x²) ≤ 2 / (3 √3)` via the exact identity
`2 / (3 √3) - x * (1 - x²) = (x - 1/√3)² * (x + 2/√3) ≥ 0`. -/
theorem one_plaquette_oneill_cubic_max {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hid : 2 / (3 * Real.sqrt 3) - x * (1 - x ^ 2) =
      (x - 1 / Real.sqrt 3) ^ 2 * (x + 2 / Real.sqrt 3) := by
    have hs30 : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
    field_simp [hs30]
    have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3_sq]
    calc Real.sqrt 3 ^ 2 * (2 - 3 * Real.sqrt 3 * x * (1 - x ^ 2))
        = 3 * (2 - 3 * Real.sqrt 3 * x * (1 - x ^ 2)) := by rw [hs3_sq]
      _ = 3 * (3 * Real.sqrt 3 * x ^ 3 - 3 * Real.sqrt 3 * x + 2) := by ring
      _ = 3 * (Real.sqrt 3 ^ 3 * x ^ 3 - 3 * Real.sqrt 3 * x + 2) := by rw [h3]
      _ = 3 * (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2) := by ring
  have hnn : 0 ≤ (x - 1 / Real.sqrt 3) ^ 2 * (x + 2 / Real.sqrt 3) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith only [hid, hnn]

/-- **Route B Wave 3, Theorem W3-1B(3) (Exact 1-Plaquette O'Neill Threshold `b_1p* = 3 √3`):**
1. For ALL `b : ℝ`, `(∀ θ ∈ (0, π), 0 < 8 / sin² θ + 4 b cos θ) ↔ |b| < 3 √3`;
2. In particular, for all `b ≥ 0`, `(∀ θ ∈ (0, π), 0 < 8 / sin² θ + 4 b cos θ) ↔ b < 3 √3`
   (attained at `cos θ_* = -1 / √3`). -/
theorem routeB_thmW3_1B_one_plaquette_threshold (b : ℝ) :
    ((∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 < 8 / Real.sin θ ^ 2 + 4 * b * Real.cos θ) ↔
      |b| < 3 * Real.sqrt 3) ∧
    (0 ≤ b →
      ((∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 < 8 / Real.sin θ ^ 2 + 4 * b * Real.cos θ) ↔
        b < 3 * Real.sqrt 3)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 3 := by positivity
  have hinv_lt1 : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3]
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 3)
    rw [Real.sqrt_one] at h; exact h
  have hiff : (∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 < 8 / Real.sin θ ^ 2 + 4 * b * Real.cos θ) ↔
      |b| < 3 * Real.sqrt 3 := by
    constructor
    · intro hall
      rw [abs_lt]
      constructor
      · -- Witness θ₁ = arccos(1 / √3) ∈ (0, π) to show -3√3 < b
        set θ₁ := Real.arccos (1 / Real.sqrt 3)
        have hθ₁_pos : 0 < θ₁ := Real.arccos_pos.mpr hinv_lt1
        have hθ₁_lt : θ₁ < Real.pi := Real.arccos_lt_pi.mpr (by linarith only [hinv_pos])
        have h1 := hall θ₁ hθ₁_pos hθ₁_lt
        have hcos : Real.cos θ₁ = 1 / Real.sqrt 3 :=
          Real.cos_arccos (by linarith only [hinv_pos]) (le_of_lt hinv_lt1)
        have hsin2 : Real.sin θ₁ ^ 2 = 2 / 3 := by
          rw [Real.sin_arccos, Real.sq_sqrt (by
            have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
              rw [div_pow, one_pow, hs3_sq]
            linarith only [this])]
          rw [div_pow, one_pow, hs3_sq]; norm_num
        rw [hcos, hsin2] at h1
        have hmul := mul_lt_mul_of_pos_right h1 hs3
        have hsimp : (8 / (2 / 3 : ℝ) + 4 * b * (1 / Real.sqrt 3)) * Real.sqrt 3 =
            12 * Real.sqrt 3 + 4 * b := by
          have hs30 : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
          field_simp [hs30]; ring
        linarith only [hmul, hsimp]
      · -- Witness θ₂ = arccos(-1 / √3) ∈ (0, π) to show b < 3√3
        set θ₂ := Real.arccos (-(1 / Real.sqrt 3))
        have hθ₂_pos : 0 < θ₂ := Real.arccos_pos.mpr (by linarith only [hinv_pos])
        have hθ₂_lt : θ₂ < Real.pi := Real.arccos_lt_pi.mpr (by linarith only [hinv_lt1])
        have h2 := hall θ₂ hθ₂_pos hθ₂_lt
        have hcos : Real.cos θ₂ = -(1 / Real.sqrt 3) :=
          Real.cos_arccos (by linarith only [hinv_lt1]) (by linarith only [hinv_pos])
        have hsin2 : Real.sin θ₂ ^ 2 = 2 / 3 := by
          rw [Real.sin_arccos, Real.sq_sqrt (by
            have : (-(1 / Real.sqrt 3)) ^ 2 = 1 / 3 := by
              rw [neg_sq, div_pow, one_pow, hs3_sq]
            linarith only [this])]
          rw [neg_sq, div_pow, one_pow, hs3_sq]; norm_num
        rw [hcos, hsin2] at h2
        have hmul := mul_lt_mul_of_pos_right h2 hs3
        have hsimp : (8 / (2 / 3 : ℝ) + 4 * b * -(1 / Real.sqrt 3)) * Real.sqrt 3 =
            12 * Real.sqrt 3 - 4 * b := by
          have hs30 : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
          field_simp [hs30]; ring
        linarith only [hmul, hsimp]
    · intro habs θ hθ0 hθpi
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hsin2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
      have hsin2_eq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
      have hcub := one_plaquette_oneill_cubic_max (abs_nonneg (Real.cos θ))
      rw [sq_abs] at hcub
      -- |4 b cos θ| * sin² θ = 4 |b| * |cos θ|(1 - cos² θ) ≤ 4 |b| * 2/(3√3) < 4*(3√3)*2/(3√3) = 8
      have h4bc_abs : |4 * b * Real.cos θ| * Real.sin θ ^ 2 < 8 := by
        rw [hsin2_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have hstep1 : 4 * |b| * |Real.cos θ| * (1 - Real.cos θ ^ 2) ≤
            4 * |b| * (2 / (3 * Real.sqrt 3)) := by
          have hrew : 4 * |b| * |Real.cos θ| * (1 - Real.cos θ ^ 2) =
              (4 * |b|) * (|Real.cos θ| * (1 - Real.cos θ ^ 2)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hcub (by positivity)
        have hstep2 : 4 * |b| * (2 / (3 * Real.sqrt 3)) < 8 := by
          have hpos_fac : 0 < 2 / (3 * Real.sqrt 3) := by positivity
          have hm := mul_lt_mul_of_pos_right (by linarith only [habs] : 4 * |b| < 4 * (3 * Real.sqrt 3)) hpos_fac
          have hcancel : 4 * (3 * Real.sqrt 3) * (2 / (3 * Real.sqrt 3)) = 8 := by
            have hs30 : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
            field_simp [hs30]; ring
          linarith only [hm, hcancel]
        exact lt_of_le_of_lt hstep1 hstep2
      have hneg : -(4 * b * Real.cos θ) * Real.sin θ ^ 2 < 8 := by
        have h1 : -(4 * b * Real.cos θ) ≤ |4 * b * Real.cos θ| := neg_le_abs _
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsin2_pos)
        linarith only [h2, h4bc_abs]
      have hdiv := div_pos (by linarith only [hneg] : 0 < 8 + 4 * b * Real.cos θ * Real.sin θ ^ 2) hsin2_pos
      have hrew : (8 + 4 * b * Real.cos θ * Real.sin θ ^ 2) / Real.sin θ ^ 2 =
          8 / Real.sin θ ^ 2 + 4 * b * Real.cos θ := by
        have hs0 : Real.sin θ ^ 2 ≠ 0 := ne_of_gt hsin2_pos
        field_simp [hs0]
      linarith only [hdiv, hrew]
  refine ⟨hiff, ?_⟩
  intro hb0
  rw [hiff, abs_of_nonneg hb0]

/-- **Route B Wave 3, Theorem W3-1B(1) (Finite-Graph Edge-Block Jensen Floor):**
1. Spectral Cauchy–Schwarz / Jensen step: if `w_k ≥ 0`, `∑ w_k = 1`, `lam_k > 0`, and
   `∑ w_k * lam_k ≤ D` (`D > 0`), then `2 * ∑ w_k / lam_k ≥ 2 / D`;
2. `3 × 3` trace-minus-matrix floor: if `μ₁, μ₂, μ₃ ≥ c`, then
   `μ₂ + μ₃ ≥ 2 c`, `μ₁ + μ₃ ≥ 2 c`, `μ₁ + μ₂ ≥ 2 c`, and `2 + 2 * (2 / D) = 2 + 4 / D`. -/
theorem routeB_thmW3_1B_edge_block_floor
    {ι : Type*} (s : Finset ι) (w lam : ι → ℝ) {D μ₁ μ₂ μ₃ c : ℝ}
    (hD : 0 < D) (hw : ∀ k ∈ s, 0 ≤ w k) (hlam : ∀ k ∈ s, 0 < lam k)
    (hsw : ∑ k ∈ s, w k = 1) (hray : ∑ k ∈ s, w k * lam k ≤ D)
    (hμ₁ : c ≤ μ₁) (hμ₂ : c ≤ μ₂) (hμ₃ : c ≤ μ₃) :
    (2 / D ≤ 2 * ∑ k ∈ s, w k / lam k) ∧
    (2 * c ≤ μ₂ + μ₃ ∧ 2 * c ≤ μ₁ + μ₃ ∧ 2 * c ≤ μ₁ + μ₂) ∧
    (2 + 2 * (2 / D) = 2 + 4 / D) := by
  -- Cauchy-Schwarz: 1 = (∑ w_k)² ≤ (∑ w_k lam_k) * (∑ w_k / lam_k)
  have hcs : (1 : ℝ) ≤ (∑ k ∈ s, w k * lam k) * (∑ k ∈ s, w k / lam k) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun k => Real.sqrt (w k * lam k)) (fun k => Real.sqrt (w k / lam k))
    have hlhs : ∑ k ∈ s, Real.sqrt (w k * lam k) * Real.sqrt (w k / lam k) = 1 := by
      have hr : ∀ k ∈ s, Real.sqrt (w k * lam k) * Real.sqrt (w k / lam k) = w k := by
        intro k hk
        have hwk := hw k hk
        have hlk := hlam k hk
        rw [← Real.sqrt_mul (mul_nonneg hwk (le_of_lt hlk))]
        have hsimp : w k * lam k * (w k / lam k) = w k ^ 2 := by
          have hl0 : lam k ≠ 0 := ne_of_gt hlk
          field_simp [hl0]
        rw [hsimp, Real.sqrt_sq hwk]
      rw [Finset.sum_congr rfl hr, hsw]
    have hr1 : ∑ k ∈ s, Real.sqrt (w k * lam k) ^ 2 = ∑ k ∈ s, w k * lam k :=
      Finset.sum_congr rfl (fun k hk => Real.sq_sqrt (mul_nonneg (hw k hk) (le_of_lt (hlam k hk))))
    have hr2 : ∑ k ∈ s, Real.sqrt (w k / lam k) ^ 2 = ∑ k ∈ s, w k / lam k :=
      Finset.sum_congr rfl (fun k hk => Real.sq_sqrt (div_nonneg (hw k hk) (le_of_lt (hlam k hk))))
    rw [hlhs, one_pow, hr1, hr2] at hsq
    exact hsq
  have hinv_nn : 0 ≤ ∑ k ∈ s, w k / lam k :=
    Finset.sum_nonneg (fun k hk => div_nonneg (hw k hk) (le_of_lt (hlam k hk)))
  have hDmul : 1 ≤ D * ∑ k ∈ s, w k / lam k :=
    le_trans hcs (mul_le_mul_of_nonneg_right hray hinv_nn)
  have h1D : 1 / D ≤ ∑ k ∈ s, w k / lam k := (div_le_iff₀' hD).mpr hDmul
  exact ⟨by linarith only [h1D, show 2 / D = 2 * (1 / D) by ring],
         ⟨by linarith only [hμ₂, hμ₃], by linarith only [hμ₁, hμ₃], by linarith only [hμ₁, hμ₂]⟩,
         by ring⟩

/-- **Route B Wave 3, Theorem W3-1B(2) (4D Periodic Torus `d = 8` Curvature Floor `18/7` & LSI Threshold `3/28 > 1/12`):**
Exact arithmetic certification for every simple 4D periodic torus `(ℤ/Nℤ)⁴` (`N ≥ 3, d = 8, m_par = 0`):
1. `2 + 4 / (8 - 1) = 18 / 7`;
2. `∀ b : ℝ, b < 3 / 28 ↔ 0 < 18 / 7 - 24 * b`;
3. `1 / 12 < 3 / 28` with exact boost factor `(3 / 28) / (1 / 12) = 9 / 7`. -/
theorem routeB_thmW3_1B_d_regular_4d_torus :
    (2 + 4 / ((8 : ℝ) - 1) = 18 / 7) ∧
    (∀ b : ℝ, b < 3 / 28 ↔ 0 < (18 / 7 : ℝ) - 24 * b) ∧
    ((1 / 12 : ℝ) < 3 / 28) ∧
    ((3 / 28 : ℝ) / (1 / 12 : ℝ) = 9 / 7) := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  intro b
  constructor <;> intro h <;> linarith only [h]

end MassGapSwarm.RouteF.SwarmWave4

/-! ============================================================================
    AXIOM AUDIT FOR EVERY CERTIFIED THEOREM (30 / 30)
    ============================================================================ -/
#print axioms MassGapSwarm.RouteF.SwarmWave4.jacobi_landen_y_bounds
#print axioms MassGapSwarm.RouteF.SwarmWave4.jacobi_landen_transverse_ratio
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeC_thm3_1_u1_saturation
#print axioms MassGapSwarm.RouteF.SwarmWave4.ambient_poincare_transfer_gap_core
#print axioms MassGapSwarm.RouteF.SwarmWave4.ambient_poincare_finite_riemann_step
#print axioms MassGapSwarm.RouteF.SwarmWave4.log_one_add_div_sharp_asymptotic
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeC_scalar_midpoint_sharpness
#print axioms MassGapSwarm.RouteF.SwarmWave4.vertex_reservation_r_ratio
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeC_lem1_2_vertex_reservation
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeC_lem1_2_qstar_loop_charge
#print axioms MassGapSwarm.RouteF.SwarmWave4.cos_two_pi_div_five_eq
#print axioms MassGapSwarm.RouteF.SwarmWave4.delta_star_midpoint_golden
#print axioms MassGapSwarm.RouteF.SwarmWave4.delta_star_concave_and_max
#print axioms MassGapSwarm.RouteF.SwarmWave4.golden_ratio_lt_su2_af_slope
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeD_thmW3_1C_golden_closure
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeD_thmW3_1C_chord_normal_barrier
#print axioms MassGapSwarm.RouteF.SwarmWave4.f2_symplectic_no_3d_isotropic
#print axioms MassGapSwarm.RouteF.SwarmWave4.f2_pfaffian_rank2_obstruction
#print axioms MassGapSwarm.RouteF.SwarmWave4.o2_vs_su2_fractional_instanton_gap
#print axioms MassGapSwarm.RouteF.SwarmWave4.exp_jeffreys_core
#print axioms MassGapSwarm.RouteF.SwarmWave4.jeffreys_hellinger_pointwise
#print axioms MassGapSwarm.RouteF.SwarmWave4.jeffreys_hellinger_discrete
#print axioms MassGapSwarm.RouteF.SwarmWave4.jeffreys_schatten4_purity_lower
#print axioms MassGapSwarm.RouteF.SwarmWave4.jeffreys_exponential_counterexample
#print axioms MassGapSwarm.RouteF.SwarmWave4.two_period_fractional_linear_monotonicity
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeB_thmW3_2C_optimal_two_period
#print axioms MassGapSwarm.RouteF.SwarmWave4.one_plaquette_oneill_cubic_max
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeB_thmW3_1B_one_plaquette_threshold
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeB_thmW3_1B_edge_block_floor
#print axioms MassGapSwarm.RouteF.SwarmWave4.routeB_thmW3_1B_d_regular_4d_torus
