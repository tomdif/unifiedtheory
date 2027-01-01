/-
Formal Lean 4.28.0 certification of Wave 1/2 unconditional breakthroughs from
Route D (`route_d_rg_bridge/REPORT.md`) and Route B (`route_b_affinity/REPORT.md`):

  PART I — Route D:
    - Theorem 1B: Universal sharp equivalence of Schatten-4 cost C_2, top singular
      value s_1, squared Hellinger H^2, and total variation b_0 (including quadratic
      inversion for C_2 < (1/2) log 2 and finite discrete H^2 <= b_0 <= sqrt(2 H^2 - H^4)).
    - Theorem 3A: Cluster compression tightenings:
        * (3A-i) 256 / 5^224 < 1/2 and general-beta exponent_threshold bound for all beta > 0.
        * (3A-ii) Fixed UV-independent K = 4135 exponent negativity 3 - 4135 * xi_SU2 / 512 < 0
          and R = 1/32 rate/continuum scaling identity.
        * (3A-iv) Exact S^3 geodesic ball volume lower bound via degree-5 Taylor bound on sin,
          and spanning-tree 2-slice slab envelope constants 321/256 and 5.61.

  PART II — Route B:
    - Theorem 1A: Unconditional single-cut Bhattacharyya upper bound G_mu(r,u) <= G_mu^diag(r) <= Y(2r)
      and tensor-product additivity.
    - Theorem 1B: Exact Schatten-bridge correspondence Psi_m / m = C_m(nu_0) - C_m(nu) and
      tightened bridge-pressure sandwich G_op <= Psi_m/m + Y(2mr)/m,
      Psi_m/m <= ((m-1)/m) G_op + (Y(2r) - Y(2mr))/m.
    - Theorem 1C: Exact finite-s conditional variance identity
      E_{mu^2}[Var_{L_u}(k_x)] = Z_{2r} - Tr(K_{2r} Ltilde_u^2) and
      e^{G_mu/2} <= M_0 + sqrt(Tr(K_{2r}(I - Ltilde_u^2))).
    - Theorem 1D: Discrete conductance factor-2 inequality (t-1)(t+1)/(t log t) >= 2
      yielding -E_mu(f^{-1}, f^2) >= 2 E_mu(f, log f) for every finite reversible Markov chain,
      and small-step convexity bound J(qD, D) <= M J(qD, u_0) + M delta_{u_0}.
    - Theorem 2A: Signed/complex-mark equivalence lemma for Xi_0(A).
    - Lemma 3A.1: Exact four-cut ring identity and pair-MI step identity.
    - Theorem 3B: Pointwise sub-Gaussian truncation lemma
      (|x| - M)_+^2 <= (8 / (e^2 * lam^2)) * exp(-lam * M) * cosh(lam * x).

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Real

namespace MassGapSwarm.RouteF.SwarmBreakthroughs

/-! ============================================================================
    PART I: ROUTE D (`route_d_rg_bridge/REPORT.md`)
    ============================================================================ -/

/-! ### Section 1: Route D Theorem 1B — Sharp Equivalence of C_2, s_1, H^2, b_0 -/

/-- Pointwise Hellinger-to-L1 bound: `(√a - √b)^2 ≤ |a - b|` for `a, b ≥ 0`. -/
private theorem sqrt_sub_sq_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have habs_le : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  calc
    (Real.sqrt a - Real.sqrt b) ^ 2 = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by
      rw [← sq, sq_abs]
    _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
      mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    _ = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a + Real.sqrt b| := by
      rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := (abs_mul _ _).symm
    _ = |a - b| := by rw [hdiff]

/-- Finite discrete Hellinger–Total Variation equivalence (Route D Theorem 1B):
for probability laws `p, q` on `s` with `H² = 1 - ∑ √(p_i q_i)` and `b₀ = (1/2) ∑ |p_i - q_i|`,
`0 ≤ H² ≤ 1` and `H² ≤ b₀ ≤ √(2 H² - H⁴)`. -/
theorem hellinger_tv_equivalence {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsp : ∑ i ∈ s, p i = 1) (hsq : ∑ i ∈ s, q i = 1) :
    let H2 := 1 - ∑ i ∈ s, Real.sqrt (p i * q i)
    let b0 := (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i|
    0 ≤ H2 ∧ H2 ≤ 1 ∧ H2 ≤ b0 ∧ b0 ≤ Real.sqrt (2 * H2 - H2 ^ 2) := by
  intro H2 b0
  have hsum_sq_sub : ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 2 * H2 := by
    have hterm : ∀ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
        p i + q i - 2 * Real.sqrt (p i * q i) := by
      intro i hi
      rw [sub_sq, Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi), mul_assoc,
        ← Real.sqrt_mul (hp i hi)]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsp, hsq]
    simp only [H2]; ring
  have hsum_sq_add : ∑ i ∈ s, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 = 2 * (2 - H2) := by
    have hterm : ∀ i ∈ s, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 =
        p i + q i + 2 * Real.sqrt (p i * q i) := by
      intro i hi
      rw [add_sq, Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi), mul_assoc,
        ← Real.sqrt_mul (hp i hi)]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, hsp, hsq]
    simp only [H2]; ring
  have hH2_nn : 0 ≤ H2 := by
    have : 0 ≤ ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hH2_le1 : H2 ≤ 1 := by
    have : 0 ≤ ∑ i ∈ s, Real.sqrt (p i * q i) := sum_nonneg fun _ _ => Real.sqrt_nonneg _
    simp only [H2]; linarith
  have hH2_le_b0 : H2 ≤ b0 := by
    have hsum : ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≤ ∑ i ∈ s, |p i - q i| :=
      sum_le_sum fun i hi => sqrt_sub_sq_le_abs (hp i hi) (hq i hi)
    simp only [b0]; linarith
  have hb0_sq : b0 ^ 2 ≤ 2 * H2 - H2 ^ 2 := by
    have hrew : ∑ i ∈ s, |p i - q i| =
        ∑ i ∈ s, |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      refine sum_congr rfl fun i hi => ?_
      have hdiff : (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) =
          p i - q i := by nlinarith [Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi)]
      rw [← hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => |Real.sqrt (p i) - Real.sqrt (q i)|)
      (fun i => Real.sqrt (p i) + Real.sqrt (q i))
    simp_rw [sq_abs] at hcs
    rw [← hrew, hsum_sq_sub, hsum_sq_add] at hcs
    simp only [b0]
    nlinarith
  exact ⟨hH2_nn, hH2_le1, hH2_le_b0, Real.le_sqrt_of_sq_le hb0_sq⟩

/-- Singular-value comparisons between Schatten-4 cost `C₂ = -(1/2) log(∑ σ_i^4)` and
top singular value `s₁` with `ε₁ = 1 - s₁^2` (Route D Theorem 1B):
- `1 - exp(-C₂ / 2) ≤ 1 - s₁`,
- `ε₁ ≤ 1 - exp(-2 C₂)` unconditionally,
- if `C₂ < (1/2) log 2`, sharp quadratic inversion `ε₁ ≤ (1 - √(2 exp(-2 C₂) - 1)) / 2`. -/
theorem schatten4_vs_top_singular_value {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (σ : ι → ℝ) {i₁ : ι} (hi₁ : i₁ ∈ S)
    (hσ_nn : ∀ i ∈ S, 0 ≤ σ i) (hσ_max : ∀ i ∈ S, σ i ≤ σ i₁)
    (hsum2 : ∑ i ∈ S, (σ i) ^ 2 = 1) :
    let s₁ := σ i₁
    let ε₁ := 1 - s₁ ^ 2
    let C₂ := -(1 / 2 : ℝ) * Real.log (∑ i ∈ S, (σ i) ^ 4)
    (0 < s₁ ∧ s₁ ≤ 1) ∧
    1 - Real.exp (-C₂ / 2) ≤ 1 - s₁ ∧
    ε₁ ≤ 1 - Real.exp (-2 * C₂) ∧
    (C₂ < (1 / 2 : ℝ) * Real.log 2 →
      0 < 2 * Real.exp (-2 * C₂) - 1 ∧
      ε₁ ≤ (1 - Real.sqrt (2 * Real.exp (-2 * C₂) - 1)) / 2) := by
  intro s₁ ε₁ C₂
  have hs₁_le1 : s₁ ≤ 1 := by
    have hsq : s₁ ^ 2 ≤ 1 := by
      rw [← hsum2]
      exact single_le_sum (fun i _ => sq_nonneg (σ i)) hi₁
    nlinarith [hσ_nn i₁ hi₁]
  have hs₁_pos : 0 < s₁ := by
    by_contra hle
    push_neg at hle
    have hs0 : s₁ = 0 := le_antisymm hle (hσ_nn i₁ hi₁)
    have hzero : ∑ i ∈ S, (σ i) ^ 2 = 0 := sum_eq_zero fun i hi => by
      have : σ i = 0 := le_antisymm ((hσ_max i hi).trans_eq hs0) (hσ_nn i hi)
      rw [this, zero_pow two_ne_zero]
    linarith
  have hsum4_ge : s₁ ^ 4 ≤ ∑ i ∈ S, (σ i) ^ 4 :=
    single_le_sum (f := fun i => (σ i) ^ 4) (fun i _ => by positivity) hi₁
  have hsum4_pos : 0 < ∑ i ∈ S, (σ i) ^ 4 := lt_of_lt_of_le (by positivity) hsum4_ge
  have hexp2C : Real.exp (-2 * C₂) = ∑ i ∈ S, (σ i) ^ 4 := by
    have : -2 * C₂ = Real.log (∑ i ∈ S, (σ i) ^ 4) := by simp only [C₂]; ring
    rw [this, Real.exp_log hsum4_pos]
  have hsum4_le_s1sq : ∑ i ∈ S, (σ i) ^ 4 ≤ s₁ ^ 2 := by
    calc
      ∑ i ∈ S, (σ i) ^ 4 = ∑ i ∈ S, (σ i) ^ 2 * (σ i) ^ 2 :=
        sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ S, (σ i) ^ 2 * s₁ ^ 2 := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact sq_le_sq' (by linarith [hσ_nn i hi]) (hσ_max i hi)
      _ = (∑ i ∈ S, (σ i) ^ 2) * s₁ ^ 2 := by rw [← sum_mul]
      _ = s₁ ^ 2 := by rw [hsum2, one_mul]
  have hlower : 1 - Real.exp (-C₂ / 2) ≤ 1 - s₁ := by
    have hpow4 : s₁ ^ 4 ≤ (Real.exp (-C₂ / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have : (4 : ℕ) * (-C₂ / 2) = -2 * C₂ := by push_cast; ring
      rw [this, hexp2C]
      exact hsum4_ge
    have hs_le : s₁ ≤ Real.exp (-C₂ / 2) := by
      by_contra hlt
      push_neg at hlt
      have hpos := Real.exp_pos (-C₂ / 2)
      have hgt : (Real.exp (-C₂ / 2)) ^ 4 < s₁ ^ 4 := by
        have h2 : (Real.exp (-C₂ / 2)) ^ 2 < s₁ ^ 2 := by nlinarith
        nlinarith
      linarith
    linarith
  have huncond : ε₁ ≤ 1 - Real.exp (-2 * C₂) := by
    rw [hexp2C]; simp only [ε₁]; linarith
  refine ⟨⟨hs₁_pos, hs₁_le1⟩, hlower, huncond, ?_⟩
  intro hsmall
  have hgt_half : (1 / 2 : ℝ) < Real.exp (-2 * C₂) := by
    have hlog : -Real.log 2 < -2 * C₂ := by linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_neg, Real.exp_log two_pos] at hexp
    linarith
  have hpos_rad : 0 < 2 * Real.exp (-2 * C₂) - 1 := by linarith
  refine ⟨hpos_rad, ?_⟩
  have hrest_sum2 : ∑ i ∈ S.erase i₁, (σ i) ^ 2 = ε₁ := by
    have := add_sum_erase S (fun i => (σ i) ^ 2) hi₁
    simp only [ε₁, s₁]; linarith
  have hrest_sum4 : ∑ i ∈ S.erase i₁, (σ i) ^ 4 ≤ ε₁ ^ 2 := by
    rw [← hrest_sum2]
    have hnn : ∀ i ∈ S.erase i₁, 0 ≤ (σ i) ^ 2 := fun i _ => sq_nonneg _
    have hterm : ∀ i ∈ S.erase i₁, (σ i) ^ 4 ≤ (σ i) ^ 2 * ∑ j ∈ S.erase i₁, (σ j) ^ 2 := by
      intro i hi
      have hle : (σ i) ^ 2 ≤ ∑ j ∈ S.erase i₁, (σ j) ^ 2 := single_le_sum hnn hi
      calc
        (σ i) ^ 4 = (σ i) ^ 2 * (σ i) ^ 2 := by ring
        _ ≤ (σ i) ^ 2 * ∑ j ∈ S.erase i₁, (σ j) ^ 2 :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    calc
      ∑ i ∈ S.erase i₁, (σ i) ^ 4
          ≤ ∑ i ∈ S.erase i₁, (σ i) ^ 2 * ∑ j ∈ S.erase i₁, (σ j) ^ 2 := sum_le_sum hterm
      _ = (∑ i ∈ S.erase i₁, (σ i) ^ 2) ^ 2 := by rw [← sum_mul, sq]
  have hsum4_split : ∑ i ∈ S, (σ i) ^ 4 = (1 - ε₁) ^ 2 + ∑ i ∈ S.erase i₁, (σ i) ^ 4 := by
    have hadd := add_sum_erase S (fun i => (σ i) ^ 4) hi₁
    have h1 : s₁ ^ 4 = (1 - ε₁) ^ 2 := by simp only [ε₁, s₁]; ring
    linarith
  have hquad : 2 * Real.exp (-2 * C₂) - 1 ≤ (1 - 2 * ε₁) ^ 2 := by
    rw [hexp2C, hsum4_split]
    nlinarith
  have h1m2e_pos : 0 < 1 - 2 * ε₁ := by
    have : (1 / 2 : ℝ) < s₁ ^ 2 := by linarith [hexp2C, hsum4_le_s1sq]
    simp only [ε₁]; linarith
  have hsqrt_le : Real.sqrt (2 * Real.exp (-2 * C₂) - 1) ≤ 1 - 2 * ε₁ := by
    rw [Real.sqrt_le_iff]
    exact ⟨h1m2e_pos.le, hquad⟩
  linarith

/-- Bipartite top singular-vector alignment and lower bound on the Hellinger affinity
`⟨φ₁, A φ₂⟩ ≥ s₁³ - (1 - s₁²)^{3/2}` (Route D Theorem 1B). -/
theorem bipartite_top_singular_alignment {α β : Type*} (I : Finset α) (J : Finset β)
    (q : α → β → ℝ) (u₁ : α → ℝ) (v₁ : β → ℝ) {s₁ : ℝ}
    (hq : ∀ x ∈ I, ∀ y ∈ J, 0 ≤ q x y)
    (hq_sum : ∑ x ∈ I, ∑ y ∈ J, q x y = 1)
    (hs₁ : 0 ≤ s₁)
    (hu_nn : ∀ x ∈ I, 0 ≤ u₁ x) (hv_nn : ∀ y ∈ J, 0 ≤ v₁ y)
    (hu_norm : ∑ x ∈ I, (u₁ x) ^ 2 = 1) (hv_norm : ∑ y ∈ J, (v₁ y) ^ 2 = 1)
    (hAv : ∀ x ∈ I, ∑ y ∈ J, Real.sqrt (q x y) * v₁ y = s₁ * u₁ x)
    (hAu : ∀ y ∈ J, ∑ x ∈ I, Real.sqrt (q x y) * u₁ x = s₁ * v₁ y) :
    let A : α → β → ℝ := fun x y => Real.sqrt (q x y)
    let φ₁ : α → ℝ := fun x => Real.sqrt (∑ y ∈ J, q x y)
    let φ₂ : β → ℝ := fun y => Real.sqrt (∑ x ∈ I, q x y)
    let ε₁ : ℝ := 1 - s₁ ^ 2
    (s₁ ≤ 1) ∧
    (s₁ ≤ ∑ x ∈ I, φ₁ x * u₁ x) ∧
    (s₁ ≤ ∑ y ∈ J, φ₂ y * v₁ y) ∧
    (∑ x ∈ I, ∑ y ∈ J, (A x y - s₁ * u₁ x * v₁ y) ^ 2 = ε₁) ∧
    (s₁ ^ 3 - ε₁ ^ (3 / 2 : ℝ) ≤ ∑ x ∈ I, ∑ y ∈ J, φ₁ x * A x y * φ₂ y) := by
  intro A φ₁ φ₂ ε₁
  -- Row-wise exact norm identity: ∑_y (A x y - s₁ u₁ x v₁ y)^2 = (φ₁ x)^2 - s₁^2 (u₁ x)^2.
  have hrow_id : ∀ x ∈ I,
      ∑ y ∈ J, (A x y - s₁ * u₁ x * v₁ y) ^ 2 = (φ₁ x) ^ 2 - s₁ ^ 2 * (u₁ x) ^ 2 := by
    intro x hx
    have hμx_nn : 0 ≤ ∑ y ∈ J, q x y := sum_nonneg fun y hy => hq x hx y hy
    have h1 : ∑ y ∈ J, (A x y) ^ 2 = (φ₁ x) ^ 2 := by
      simp only [A, φ₁]
      rw [Real.sq_sqrt hμx_nn]
      exact sum_congr rfl fun y hy => Real.sq_sqrt (hq x hx y hy)
    have h2 : ∑ y ∈ J, A x y * (s₁ * u₁ x * v₁ y) = s₁ ^ 2 * (u₁ x) ^ 2 := by
      have : ∑ y ∈ J, A x y * (s₁ * u₁ x * v₁ y) =
          (s₁ * u₁ x) * ∑ y ∈ J, A x y * v₁ y := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      rw [this, hAv x hx]; ring
    have h3 : ∑ y ∈ J, (s₁ * u₁ x * v₁ y) ^ 2 = s₁ ^ 2 * (u₁ x) ^ 2 := by
      have : ∑ y ∈ J, (s₁ * u₁ x * v₁ y) ^ 2 =
          (s₁ ^ 2 * (u₁ x) ^ 2) * ∑ y ∈ J, (v₁ y) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      rw [this, hv_norm, mul_one]
    have hexp : ∑ y ∈ J, (A x y - s₁ * u₁ x * v₁ y) ^ 2 =
        (∑ y ∈ J, (A x y) ^ 2) - 2 * (∑ y ∈ J, A x y * (s₁ * u₁ x * v₁ y)) +
        (∑ y ∈ J, (s₁ * u₁ x * v₁ y) ^ 2) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [hexp, h1, h2, h3]; ring
  -- Column-wise exact norm identity: ∑_x (A x y - s₁ u₁ x v₁ y)^2 = (φ₂ y)^2 - s₁^2 (v₁ y)^2.
  have hcol_id : ∀ y ∈ J,
      ∑ x ∈ I, (A x y - s₁ * u₁ x * v₁ y) ^ 2 = (φ₂ y) ^ 2 - s₁ ^ 2 * (v₁ y) ^ 2 := by
    intro y hy
    have hμy_nn : 0 ≤ ∑ x ∈ I, q x y := sum_nonneg fun x hx => hq x hx y hy
    have h1 : ∑ x ∈ I, (A x y) ^ 2 = (φ₂ y) ^ 2 := by
      simp only [A, φ₂]
      rw [Real.sq_sqrt hμy_nn]
      exact sum_congr rfl fun x hx => Real.sq_sqrt (hq x hx y hy)
    have h2 : ∑ x ∈ I, A x y * (s₁ * u₁ x * v₁ y) = s₁ ^ 2 * (v₁ y) ^ 2 := by
      have : ∑ x ∈ I, A x y * (s₁ * u₁ x * v₁ y) =
          (s₁ * v₁ y) * ∑ x ∈ I, A x y * u₁ x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [this, hAu y hy]; ring
    have h3 : ∑ x ∈ I, (s₁ * u₁ x * v₁ y) ^ 2 = s₁ ^ 2 * (v₁ y) ^ 2 := by
      have : ∑ x ∈ I, (s₁ * u₁ x * v₁ y) ^ 2 =
          (s₁ ^ 2 * (v₁ y) ^ 2) * ∑ x ∈ I, (u₁ x) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [this, hu_norm, mul_one]
    have hexp : ∑ x ∈ I, (A x y - s₁ * u₁ x * v₁ y) ^ 2 =
        (∑ x ∈ I, (A x y) ^ 2) - 2 * (∑ x ∈ I, A x y * (s₁ * u₁ x * v₁ y)) +
        (∑ x ∈ I, (s₁ * u₁ x * v₁ y) ^ 2) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hexp, h1, h2, h3]; ring
  -- Total HS norm of R = A - s₁ u₁ ⊗ v₁ equals ε₁ = 1 - s₁^2.
  have hφ₁_norm : ∑ x ∈ I, (φ₁ x) ^ 2 = 1 := by
    rw [← hq_sum]
    exact sum_congr rfl fun x hx => Real.sq_sqrt (sum_nonneg fun y hy => hq x hx y hy)
  have hφ₂_norm : ∑ y ∈ J, (φ₂ y) ^ 2 = 1 := by
    have hcomm : ∑ y ∈ J, ∑ x ∈ I, q x y = 1 := by rw [sum_comm]; exact hq_sum
    rw [← hcomm]
    exact sum_congr rfl fun y hy => Real.sq_sqrt (sum_nonneg fun x hx => hq x hx y hy)
  have hR_hs : ∑ x ∈ I, ∑ y ∈ J, (A x y - s₁ * u₁ x * v₁ y) ^ 2 = ε₁ := by
    rw [sum_congr rfl hrow_id, sum_sub_distrib, ← mul_sum, hφ₁_norm, hu_norm, mul_one]
  have hε₁_nn : 0 ≤ ε₁ := by
    rw [← hR_hs]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hs₁_le1 : s₁ ≤ 1 := by nlinarith only [hε₁_nn, hs₁]
  -- Pointwise domination s₁ * u₁ x ≤ φ₁ x and s₁ * v₁ y ≤ φ₂ y, yielding c_u, c_v ≥ s₁.
  have hcu : s₁ ≤ ∑ x ∈ I, φ₁ x * u₁ x := by
    have hpt : ∀ x ∈ I, s₁ * (u₁ x) ^ 2 ≤ φ₁ x * u₁ x := by
      intro x hx
      have hnn : 0 ≤ (φ₁ x) ^ 2 - s₁ ^ 2 * (u₁ x) ^ 2 := by
        rw [← hrow_id x hx]; exact sum_nonneg fun _ _ => sq_nonneg _
      have hle : s₁ * u₁ x ≤ φ₁ x := by
        have hφnn : 0 ≤ φ₁ x := Real.sqrt_nonneg _
        have hsu : 0 ≤ s₁ * u₁ x := mul_nonneg hs₁ (hu_nn x hx)
        nlinarith only [hnn, hφnn, hsu]
      calc
        s₁ * (u₁ x) ^ 2 = (s₁ * u₁ x) * u₁ x := by ring
        _ ≤ φ₁ x * u₁ x := mul_le_mul_of_nonneg_right hle (hu_nn x hx)
    calc
      s₁ = s₁ * ∑ x ∈ I, (u₁ x) ^ 2 := by rw [hu_norm, mul_one]
      _ = ∑ x ∈ I, s₁ * (u₁ x) ^ 2 := mul_sum I _ _
      _ ≤ ∑ x ∈ I, φ₁ x * u₁ x := sum_le_sum hpt
  have hcv : s₁ ≤ ∑ y ∈ J, φ₂ y * v₁ y := by
    have hpt : ∀ y ∈ J, s₁ * (v₁ y) ^ 2 ≤ φ₂ y * v₁ y := by
      intro y hy
      have hnn : 0 ≤ (φ₂ y) ^ 2 - s₁ ^ 2 * (v₁ y) ^ 2 := by
        rw [← hcol_id y hy]; exact sum_nonneg fun _ _ => sq_nonneg _
      have hle : s₁ * v₁ y ≤ φ₂ y := by
        have hφnn : 0 ≤ φ₂ y := Real.sqrt_nonneg _
        have hsv : 0 ≤ s₁ * v₁ y := mul_nonneg hs₁ (hv_nn y hy)
        nlinarith only [hnn, hφnn, hsv]
      calc
        s₁ * (v₁ y) ^ 2 = (s₁ * v₁ y) * v₁ y := by ring
        _ ≤ φ₂ y * v₁ y := mul_le_mul_of_nonneg_right hle (hv_nn y hy)
    calc
      s₁ = s₁ * ∑ y ∈ J, (v₁ y) ^ 2 := by rw [hv_norm, mul_one]
      _ = ∑ y ∈ J, s₁ * (v₁ y) ^ 2 := mul_sum J _ _
      _ ≤ ∑ y ∈ J, φ₂ y * v₁ y := sum_le_sum hpt
  -- Orthogonal decomposition φ₁ = c_u u₁ + w₁, φ₂ = c_v v₁ + w₂.
  set cu := ∑ x ∈ I, φ₁ x * u₁ x
  set cv := ∑ y ∈ J, φ₂ y * v₁ y
  let w₁ : α → ℝ := fun x => φ₁ x - cu * u₁ x
  let w₂ : β → ℝ := fun y => φ₂ y - cv * v₁ y
  let R : α → β → ℝ := fun x y => A x y - s₁ * u₁ x * v₁ y
  have hw₁_norm : ∑ x ∈ I, (w₁ x) ^ 2 = 1 - cu ^ 2 := by
    have hpt : ∀ x ∈ I, (w₁ x) ^ 2 = (φ₁ x) ^ 2 - 2 * cu * (φ₁ x * u₁ x) + cu ^ 2 * (u₁ x) ^ 2 := by
      intro x _; simp only [w₁]; ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hφ₁_norm, hu_norm]
    ring
  have hw₂_norm : ∑ y ∈ J, (w₂ y) ^ 2 = 1 - cv ^ 2 := by
    have hpt : ∀ y ∈ J, (w₂ y) ^ 2 = (φ₂ y) ^ 2 - 2 * cv * (φ₂ y * v₁ y) + cv ^ 2 * (v₁ y) ^ 2 := by
      intro y _; simp only [w₂]; ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hφ₂_norm, hv_norm]
    ring
  have hRv : ∀ x ∈ I, ∑ y ∈ J, R x y * v₁ y = 0 := by
    intro x hx
    have : ∑ y ∈ J, R x y * v₁ y =
        (∑ y ∈ J, A x y * v₁ y) - (s₁ * u₁ x) * (∑ y ∈ J, (v₁ y) ^ 2) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by simp only [R]; ring
    rw [this, hAv x hx, hv_norm, mul_one, sub_self]
  have hRu : ∀ y ∈ J, ∑ x ∈ I, R x y * u₁ x = 0 := by
    intro y hy
    have : ∑ x ∈ I, R x y * u₁ x =
        (∑ x ∈ I, A x y * u₁ x) - (s₁ * v₁ y) * (∑ x ∈ I, (u₁ x) ^ 2) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by simp only [R]; ring
    rw [this, hAu y hy, hu_norm, mul_one, sub_self]
  -- Exact identity: ⟨φ₁, A φ₂⟩ = s₁ * cu * cv + ⟨w₁, R w₂⟩.
  have hdecomp : ∑ x ∈ I, ∑ y ∈ J, φ₁ x * A x y * φ₂ y =
      s₁ * cu * cv + ∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y := by
    have hsplitA : ∑ x ∈ I, ∑ y ∈ J, φ₁ x * A x y * φ₂ y =
        s₁ * cu * cv + ∑ x ∈ I, ∑ y ∈ J, φ₁ x * R x y * φ₂ y := by
      have hB : ∑ x ∈ I, ∑ y ∈ J, φ₁ x * (s₁ * u₁ x * v₁ y) * φ₂ y = s₁ * cu * cv := by
        calc
          ∑ x ∈ I, ∑ y ∈ J, φ₁ x * (s₁ * u₁ x * v₁ y) * φ₂ y
              = ∑ x ∈ I, (s₁ * (φ₁ x * u₁ x)) * ∑ y ∈ J, φ₂ y * v₁ y := by
                refine sum_congr rfl fun x _ => ?_
                rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
          _ = (∑ x ∈ I, s₁ * (φ₁ x * u₁ x)) * cv := by rw [← sum_mul]
          _ = s₁ * cu * cv := by rw [← mul_sum]
      rw [← hB, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by simp only [R]; ring
    have hRorth : ∑ x ∈ I, ∑ y ∈ J, φ₁ x * R x y * φ₂ y =
        ∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y := by
      have h1 : ∑ x ∈ I, ∑ y ∈ J, (cu * u₁ x) * R x y * φ₂ y = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun y hy => ?_
        have : ∑ x ∈ I, (cu * u₁ x) * R x y * φ₂ y = (cu * φ₂ y) * ∑ x ∈ I, R x y * u₁ x := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        rw [this, hRu y hy, mul_zero]
      have h2 : ∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * (cv * v₁ y) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have : ∑ y ∈ J, w₁ x * R x y * (cv * v₁ y) = (w₁ x * cv) * ∑ y ∈ J, R x y * v₁ y := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        rw [this, hRv x hx, mul_zero]
      have h3 : ∑ x ∈ I, ∑ y ∈ J, φ₁ x * R x y * φ₂ y =
          (∑ x ∈ I, ∑ y ∈ J, (cu * u₁ x) * R x y * φ₂ y) +
          (∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * (cv * v₁ y)) +
          (∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by simp only [w₁, w₂]; ring
      linarith
    linarith
  -- Cauchy-Schwarz twice on ⟨w₁, R w₂⟩: ⟨w₁, R w₂⟩^2 ≤ ‖R‖_HS^2 * ‖w₁‖_2^2 * ‖w₂‖_2^2 ≤ ε₁^3.
  have hrem_sq : (∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y) ^ 2 ≤ ε₁ ^ 3 := by
    have hrew : ∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y =
        ∑ x ∈ I, w₁ x * (∑ y ∈ J, R x y * w₂ y) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [hrew]
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq I w₁ (fun x => ∑ y ∈ J, R x y * w₂ y)
    have hcs2 : ∑ x ∈ I, (∑ y ∈ J, R x y * w₂ y) ^ 2 ≤
        (∑ x ∈ I, ∑ y ∈ J, (R x y) ^ 2) * (∑ y ∈ J, (w₂ y) ^ 2) := by
      rw [sum_mul]
      exact sum_le_sum fun x _ => Finset.sum_mul_sq_le_sq_mul_sq J (fun y => R x y) w₂
    have hw1_le : ∑ x ∈ I, (w₁ x) ^ 2 ≤ ε₁ := by
      rw [hw₁_norm]; simp only [ε₁]; nlinarith only [hs₁, hcu]
    have hw2_le : ∑ y ∈ J, (w₂ y) ^ 2 ≤ ε₁ := by
      rw [hw₂_norm]; simp only [ε₁]; nlinarith only [hs₁, hcv]
    have hw1_nn : 0 ≤ ∑ x ∈ I, (w₁ x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hw2_nn : 0 ≤ ∑ y ∈ J, (w₂ y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [hR_hs] at hcs2
    calc
      (∑ x ∈ I, w₁ x * ∑ y ∈ J, R x y * w₂ y) ^ 2
          ≤ (∑ x ∈ I, (w₁ x) ^ 2) * (∑ x ∈ I, (∑ y ∈ J, R x y * w₂ y) ^ 2) := hcs1
      _ ≤ (∑ x ∈ I, (w₁ x) ^ 2) * (ε₁ * ∑ y ∈ J, (w₂ y) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs2 hw1_nn
      _ ≤ ε₁ * (ε₁ * ε₁) := by
        have hmul2 : ε₁ * ∑ y ∈ J, (w₂ y) ^ 2 ≤ ε₁ * ε₁ := mul_le_mul_of_nonneg_left hw2_le hε₁_nn
        exact mul_le_mul hw1_le hmul2 (mul_nonneg hε₁_nn hw2_nn) hε₁_nn
      _ = ε₁ ^ 3 := by ring
  have hrem_lower : -(ε₁ ^ (3 / 2 : ℝ)) ≤ ∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y := by
    have hrpow_sq : (ε₁ ^ (3 / 2 : ℝ)) ^ 2 = ε₁ ^ 3 := by
      rw [← Real.rpow_natCast (ε₁ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hε₁_nn]
      norm_num
    have hnn : 0 ≤ ε₁ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε₁_nn _
    nlinarith only [hrem_sq, hrpow_sq, hnn,
      sq_nonneg (∑ x ∈ I, ∑ y ∈ J, w₁ x * R x y * w₂ y + ε₁ ^ (3 / 2 : ℝ))]
  have hcucv : s₁ ^ 3 ≤ s₁ * cu * cv := by
    have hcu_nn : 0 ≤ cu := hs₁.trans hcu
    have h2 : s₁ * s₁ ≤ cu * cv := mul_le_mul hcu hcv hs₁ hcu_nn
    have h3 := mul_le_mul_of_nonneg_left h2 hs₁
    linarith [show s₁ * (s₁ * s₁) = s₁ ^ 3 by ring, show s₁ * (cu * cv) = s₁ * cu * cv by ring]
  exact ⟨hs₁_le1, hcu, hcv, hR_hs, by linarith only [hdecomp, hrem_lower, hcucv]⟩

/-- Route D Theorem 1B (Complete Universal Sharp Equivalence Chain):
for any finite bipartite law `q` with marginals `μ₁, μ₂`, top singular triple `(s₁, u₁, v₁)`,
and singular-value spectrum `σ` (with `s₁ = σ i₁`),
`1 - e^{-C₂/2} ≤ 1 - s₁ ≤ H² ≤ 1 - s₁³ + ε₁^{3/2} ≤ (3/2) ε₁ + ε₁^{3/2}`,
`H² ≤ b₀ ≤ √(2 H² - H⁴)`, and for `C₂ < (1/2) log 2`,
`ε₁ ≤ (1 - √(2 e^{-2 C₂} - 1)) / 2`. -/
theorem routeD_thm1B_universal_equivalence {α β ι : Type*} [DecidableEq ι]
    (I : Finset α) (J : Finset β) (S : Finset ι)
    (q : α → β → ℝ) (u₁ : α → ℝ) (v₁ : β → ℝ) (σ : ι → ℝ) {i₁ : ι} (hi₁ : i₁ ∈ S)
    (hq : ∀ x ∈ I, ∀ y ∈ J, 0 ≤ q x y)
    (hq_sum : ∑ x ∈ I, ∑ y ∈ J, q x y = 1)
    (hσ_nn : ∀ i ∈ S, 0 ≤ σ i) (hσ_max : ∀ i ∈ S, σ i ≤ σ i₁)
    (hσ_sum2 : ∑ i ∈ S, (σ i) ^ 2 = 1)
    (hu_nn : ∀ x ∈ I, 0 ≤ u₁ x) (hv_nn : ∀ y ∈ J, 0 ≤ v₁ y)
    (hu_norm : ∑ x ∈ I, (u₁ x) ^ 2 = 1) (hv_norm : ∑ y ∈ J, (v₁ y) ^ 2 = 1)
    (hAv : ∀ x ∈ I, ∑ y ∈ J, Real.sqrt (q x y) * v₁ y = σ i₁ * u₁ x)
    (hAu : ∀ y ∈ J, ∑ x ∈ I, Real.sqrt (q x y) * u₁ x = σ i₁ * v₁ y)
    (hop : ∑ x ∈ I, ∑ y ∈ J,
        Real.sqrt (∑ y' ∈ J, q x y') * Real.sqrt (q x y) * Real.sqrt (∑ x' ∈ I, q x' y) ≤ σ i₁) :
    let μ₁ : α → ℝ := fun x => ∑ y ∈ J, q x y
    let μ₂ : β → ℝ := fun y => ∑ x ∈ I, q x y
    let s₁ := σ i₁
    let ε₁ := 1 - s₁ ^ 2
    let C₂ := -(1 / 2 : ℝ) * Real.log (∑ i ∈ S, (σ i) ^ 4)
    let H2 := 1 - ∑ x ∈ I, ∑ y ∈ J, Real.sqrt (q x y * (μ₁ x * μ₂ y))
    let b0 := (1 / 2 : ℝ) * ∑ x ∈ I, ∑ y ∈ J, |q x y - μ₁ x * μ₂ y|
    1 - Real.exp (-C₂ / 2) ≤ 1 - s₁ ∧
    1 - s₁ ≤ H2 ∧
    H2 ≤ 1 - s₁ ^ 3 + ε₁ ^ (3 / 2 : ℝ) ∧
    1 - s₁ ^ 3 + ε₁ ^ (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) * ε₁ + ε₁ ^ (3 / 2 : ℝ) ∧
    H2 ≤ b0 ∧
    b0 ≤ Real.sqrt (2 * H2 - H2 ^ 2) ∧
    (C₂ < (1 / 2 : ℝ) * Real.log 2 →
      ε₁ ≤ (1 - Real.sqrt (2 * Real.exp (-2 * C₂) - 1)) / 2) := by
  intro μ₁ μ₂ s₁ ε₁ C₂ H2 b0
  obtain ⟨⟨hs₁_pos, hs₁_le1⟩, hC2_lo, _, hquad⟩ :=
    schatten4_vs_top_singular_value S σ hi₁ hσ_nn hσ_max hσ_sum2
  obtain ⟨_, _, _, _, haff_lo⟩ :=
    bipartite_top_singular_alignment I J q u₁ v₁ hq hq_sum hs₁_pos.le
      hu_nn hv_nn hu_norm hv_norm hAv hAu
  -- Identify ∑ √(μ₁ x) √(q x y) √(μ₂ y) = ∑ √(q x y * (μ₁ x * μ₂ y)).
  have haff_eq : ∑ x ∈ I, ∑ y ∈ J, Real.sqrt (μ₁ x) * Real.sqrt (q x y) * Real.sqrt (μ₂ y) =
      ∑ x ∈ I, ∑ y ∈ J, Real.sqrt (q x y * (μ₁ x * μ₂ y)) := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have h1 : 0 ≤ μ₁ x := sum_nonneg fun y' hy' => hq x hx y' hy'
    have h2 : 0 ≤ μ₂ y := sum_nonneg fun x' hx' => hq x' hx' y hy
    have h3 : 0 ≤ q x y := hq x hx y hy
    rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (mul_nonneg h1 h3)]
    congr 1; ring
  have h1s1_le_H2 : 1 - s₁ ≤ H2 := by
    simp only [H2]; rw [← haff_eq]; linarith
  have hH2_le_cube : H2 ≤ 1 - s₁ ^ 3 + ε₁ ^ (3 / 2 : ℝ) := by
    simp only [H2, ε₁, s₁]; rw [← haff_eq]; linarith
  have hcube_le_lin : 1 - s₁ ^ 3 + ε₁ ^ (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) * ε₁ + ε₁ ^ (3 / 2 : ℝ) := by
    have halg : (3 / 2 : ℝ) * (1 - s₁ ^ 2) - (1 - s₁ ^ 3) =
        (1 / 2 : ℝ) * (1 - s₁) ^ 2 * (2 * s₁ + 1) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - s₁) ^ 2 * (2 * s₁ + 1) := by
      have : 0 ≤ 2 * s₁ + 1 := by linarith
      positivity
    simp only [ε₁]; linarith
  -- Apply `hellinger_tv_equivalence` on the product `I ×ˢ J`.
  have hprod_sum : ∑ p ∈ I ×ˢ J, μ₁ p.1 * μ₂ p.2 = 1 := by
    rw [sum_product]
    have hμ₂ : ∑ y ∈ J, μ₂ y = 1 := by simp only [μ₂]; rw [sum_comm]; exact hq_sum
    calc
      ∑ x ∈ I, ∑ y ∈ J, μ₁ x * μ₂ y = ∑ x ∈ I, μ₁ x * ∑ y ∈ J, μ₂ y :=
        sum_congr rfl fun x _ => (mul_sum J _ _).symm
      _ = ∑ x ∈ I, μ₁ x := by rw [hμ₂]; exact sum_congr rfl fun _ _ => mul_one _
      _ = 1 := hq_sum
  have hhtv := hellinger_tv_equivalence (I ×ˢ J)
    (fun p => q p.1 p.2) (fun p => μ₁ p.1 * μ₂ p.2)
    (fun p hp => hq p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun p hp => mul_nonneg
      (sum_nonneg fun y hy => hq p.1 (mem_product.mp hp).1 y hy)
      (sum_nonneg fun x hx => hq x hx p.2 (mem_product.mp hp).2))
    (by rw [sum_product]; exact hq_sum)
    hprod_sum
  rw [sum_product, sum_product] at hhtv
  exact ⟨hC2_lo, h1s1_le_H2, hH2_le_cube, hcube_le_lin, hhtv.2.2.1, hhtv.2.2.2,
    fun h => (hquad h).2⟩

/-! ### Section 2: Route D Theorem 3A — Cluster Compression Tightenings -/

/-- The existing `WilsonGroundSlabEnergy.lean` envelope and `WilsonClusterSourceDecay.lean` rate. -/
def leanEnvelope (β : ℝ) : ℝ := 1568 / β ^ 2 + (28 / (3 * β)) * Real.log (2 * β + 5)
def leanThreshold (β : ℝ) : ℝ := 192 * leanEnvelope β
def clusterRate (β R : ℝ) : ℝ := Real.exp (-β * (R - 96 * leanEnvelope β) / 4)

/-- Route D Theorem 3A-i: Exact arithmetic bound `256 / 5^224 < 1/2` and unconditional
all-`β > 0` exponent_threshold rate identity and budget bound (removing `β ≥ 256`). -/
theorem routeD_thm3A_i_budget_half {β : ℝ} (hβ : 0 < β) :
    (256 : ℝ) / (5 : ℝ) ^ 224 < 1 / 2 ∧
    clusterRate β (leanThreshold β) = Real.exp (-37632 / β) / (2 * β + 5) ^ 224 ∧
    256 * clusterRate β (leanThreshold β) < 1 / 2 ∧
    ∀ m : ℕ, 1 ≤ m →
      (256 * clusterRate β (leanThreshold β)) ^ (m - 1) * clusterRate β (leanThreshold β) =
        Real.exp (-37632 * (m : ℝ) / β) * (256 : ℝ) ^ (m - 1) / (2 * β + 5) ^ (224 * m) := by
  have h5_224 : (256 : ℝ) / (5 : ℝ) ^ 224 < 1 / 2 := by
    have h54 : (512 : ℝ) < (5 : ℝ) ^ 4 := by norm_num
    have hpow : (5 : ℝ) ^ 4 ≤ (5 : ℝ) ^ 224 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [div_lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 5) 224) two_pos]
    calc
      (256 : ℝ) * 2 = 512 := by norm_num
      _ < (5 : ℝ) ^ 4 := h54
      _ ≤ (5 : ℝ) ^ 224 := hpow
      _ = 1 * (5 : ℝ) ^ 224 := (one_mul _).symm
  have h2b5 : 0 < 2 * β + 5 := by linarith
  have hrate : clusterRate β (leanThreshold β) = Real.exp (-37632 / β) / (2 * β + 5) ^ 224 := by
    simp only [clusterRate, leanThreshold, leanEnvelope]
    have hexp : -β * (192 * (1568 / β ^ 2 + 28 / (3 * β) * Real.log (2 * β + 5)) -
        96 * (1568 / β ^ 2 + 28 / (3 * β) * Real.log (2 * β + 5))) / 4 =
        -37632 / β - (224 : ℕ) * Real.log (2 * β + 5) := by
      push_cast
      field_simp [hβ.ne']
      ring
    rw [hexp, Real.exp_sub, Real.exp_nat_mul, Real.exp_log h2b5]
  have hbudget : 256 * clusterRate β (leanThreshold β) < 1 / 2 := by
    rw [hrate]
    have hexp_le1 : Real.exp (-37632 / β) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le
    have hpow_gt : (5 : ℝ) ^ 224 ≤ (2 * β + 5) ^ 224 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 224
    have hfrac : Real.exp (-37632 / β) / (2 * β + 5) ^ 224 ≤ 1 / (5 : ℝ) ^ 224 :=
      (div_le_div_of_nonneg_right hexp_le1 (pow_nonneg h2b5.le 224)).trans
        (div_le_div_of_nonneg_left zero_le_one (pow_pos (by norm_num : (0 : ℝ) < 5) 224) hpow_gt)
    have hmul := mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 256)
    rw [mul_one_div] at hmul
    exact hmul.trans_lt h5_224
  refine ⟨h5_224, hrate, hbudget, ?_⟩
  intro m hm
  rw [hrate]
  have hsplit : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [mul_pow, div_pow, ← pow_mul]
  have h1 : (Real.exp (-37632 / β)) ^ (m - 1) * Real.exp (-37632 / β) =
      Real.exp (-37632 * (m : ℝ) / β) := by
    rw [← pow_succ, hsplit, ← Real.exp_nat_mul]
    congr 1; ring
  have h2 : (2 * β + 5) ^ (224 * (m - 1)) * (2 * β + 5) ^ 224 = (2 * β + 5) ^ (224 * m) := by
    rw [← pow_add]
    congr 1
    have : 224 * (m - 1) + 224 = 224 * (m - 1 + 1) := by ring
    rw [this, hsplit]
  calc
    256 ^ (m - 1) * (Real.exp (-37632 / β) ^ (m - 1) / (2 * β + 5) ^ (224 * (m - 1))) *
        (Real.exp (-37632 / β) / (2 * β + 5) ^ 224)
        = 256 ^ (m - 1) * ((Real.exp (-37632 / β) ^ (m - 1) / (2 * β + 5) ^ (224 * (m - 1))) *
            (Real.exp (-37632 / β) / (2 * β + 5) ^ 224)) := mul_assoc _ _ _
    _ = 256 ^ (m - 1) * ((Real.exp (-37632 / β) ^ (m - 1) * Real.exp (-37632 / β)) /
            ((2 * β + 5) ^ (224 * (m - 1)) * (2 * β + 5) ^ 224)) := by rw [div_mul_div_comm]
    _ = 256 ^ (m - 1) * (Real.exp (-37632 * (m : ℝ) / β) / (2 * β + 5) ^ (224 * m)) := by rw [h1, h2]
    _ = Real.exp (-37632 * (m : ℝ) / β) * 256 ^ (m - 1) / (2 * β + 5) ^ (224 * m) := by
          rw [mul_comm, div_mul_eq_mul_div]

/-- Route D Theorem 3A-ii: Fixed UV-independent cluster size `K = 4135` exponent negativity
`3 - 4135 * (11 / (3 * π^2)) / 512 < 0`, plus the `R = 1/32` rate bound and asymptotically
free continuum scaling identity. -/
theorem routeD_thm3A_ii_fixed_K_4135 :
    let ξ := (11 : ℝ) / (3 * Real.pi ^ 2)
    3 - 4135 * ξ / 512 < 0 ∧
    (∀ {β env : ℝ}, 0 < β → 96 * env ≤ 1 / 64 →
      Real.exp (-β * (1 / 32 - 96 * env) / 4) ≤ Real.exp (-β / 256)) ∧
    (∀ {B ξ' D β K : ℝ}, 0 < D → 2 * β = B + ξ' * Real.log D →
      D ^ (3 : ℝ) * Real.exp (-K * β / 256) =
        Real.exp (-K * B / 512) * D ^ (3 - K * ξ' / 512)) := by
  intro ξ
  refine ⟨?_, ?_, ?_⟩
  · have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
    have hden : 0 < 3 * Real.pi ^ 2 := by positivity
    have hξ_gt : (11 : ℝ) / (3 * (3.1416 : ℝ) ^ 2) < ξ :=
      div_lt_div_of_pos_left (by norm_num) hden (by linarith)
    have hnum : (3 : ℝ) < 4135 * ((11 : ℝ) / (3 * (3.1416 : ℝ) ^ 2)) / 512 := by norm_num
    linarith
  · intro β env hβ henv
    apply Real.exp_le_exp.mpr
    nlinarith
  · intro B ξ' D β K hD htraj
    have hβeq : β = (B + ξ' * Real.log D) / 2 := by linarith
    rw [hβeq, Real.rpow_def_of_pos hD, Real.rpow_def_of_pos hD, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring

/-- Degree-5 Taylor upper bound for `sin x` on `[0, ∞)`:
`sin x ≤ x - x^3 / 6 + x^5 / 120`. Used to prove the exact `S^3` ball lower bound. -/
theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  -- Step 1: 1 - x^2 / 2 ≤ cos x for x ≥ 0.
  have hcos1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let f₁ : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hderiv₁ : ∀ u, HasDerivAt f₁ (u - Real.sin u) u := by
      intro u
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)
      convert h1.sub h2 using 1; ring
    have hmono₁ : MonotoneOn f₁ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hderiv₁ u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv₁ u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          rw [(hderiv₁ u).deriv]
          linarith [Real.sin_le hu.le])
    have h0 := hmono₁ (Set.self_mem_Ici) ht ht
    simp only [f₁, Real.cos_zero] at h0
    linarith
  -- Step 2: x - x^3 / 6 ≤ sin x for x ≥ 0.
  have hsin3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    let f₂ : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
    have hderiv₂ : ∀ u, HasDerivAt f₂ (Real.cos u - (1 - u ^ 2 / 2)) u := by
      intro u
      have h1 := Real.hasDerivAt_sin u
      have h2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
        have hp := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
        have : (3 : ℝ) * u ^ 2 / 6 = u ^ 2 / 2 := by ring
        rw [show (3 : ℕ) * u ^ (3 - 1) / 6 = u ^ 2 / 2 by push_cast; ring] at hp
        exact (hasDerivAt_id u).sub hp
      exact h1.sub h2
    have hmono₂ : MonotoneOn f₂ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hderiv₂ u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv₂ u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          rw [(hderiv₂ u).deriv]
          linarith [hcos1 u hu.le])
    have h0 := hmono₂ (Set.self_mem_Ici) ht ht
    simp only [f₂, Real.sin_zero] at h0
    linarith
  -- Step 3: cos x ≤ 1 - x^2 / 2 + x^4 / 24 for x ≥ 0.
  have hcos4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    let f₃ : ℝ → ℝ := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
    have hderiv₃ : ∀ u, HasDerivAt f₃ (Real.sin u - (u - u ^ 3 / 6)) u := by
      intro u
      have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 24) (-u + u ^ 3 / 6) u := by
        have ha : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)
        have hb : HasDerivAt (fun v : ℝ => v ^ 4 / 24) (u ^ 3 / 6) u := by
          have hp := (hasDerivAt_pow 4 u).div_const (24 : ℝ)
          rw [show (4 : ℕ) * u ^ (4 - 1) / 24 = u ^ 3 / 6 by push_cast; ring] at hp
          exact hp
        exact ha.add hb
      have h2 := Real.hasDerivAt_cos u
      convert h1.sub h2 using 1; ring
    have hmono₃ : MonotoneOn f₃ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hderiv₃ u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv₃ u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ici] at hu
          rw [(hderiv₃ u).deriv]
          linarith [hsin3 u hu.le])
    have h0 := hmono₃ (Set.self_mem_Ici) ht ht
    simp only [f₃, Real.cos_zero] at h0
    linarith
  -- Step 4: sin x ≤ x - x^3 / 6 + x^5 / 120 for x ≥ 0.
  let f₄ : ℝ → ℝ := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u
  have hderiv₄ : ∀ u, HasDerivAt f₄ ((1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6 + v ^ 5 / 120)
        (1 - u ^ 2 / 2 + u ^ 4 / 24) u := by
      have ha : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
        have hp := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
        rw [show (3 : ℕ) * u ^ (3 - 1) / 6 = u ^ 2 / 2 by push_cast; ring] at hp
        exact (hasDerivAt_id u).sub hp
      have hb : HasDerivAt (fun v : ℝ => v ^ 5 / 120) (u ^ 4 / 24) u := by
        have hp := (hasDerivAt_pow 5 u).div_const (120 : ℝ)
        rw [show (5 : ℕ) * u ^ (5 - 1) / 120 = u ^ 4 / 24 by push_cast; ring] at hp
        exact hp
      exact ha.add hb
    exact h1.sub (Real.hasDerivAt_sin u)
  have hmono₄ : MonotoneOn f₄ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hderiv₄ u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv₄ u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        rw [(hderiv₄ u).deriv]
        linarith [hcos4 u hu.le])
  have h0 := hmono₄ (Set.self_mem_Ici) hx hx
  simp only [f₄, Real.sin_zero] at h0
  linarith

/-- Route D Theorem 3A-iv (Part 1): Exact `S^3` geodesic ball Haar volume lower bound
`(2 / (3 π)) θ³ (1 - θ² / 5) ≤ (θ - sin θ cos θ) / π` for all `θ ≥ 0`. -/
theorem s3_geodesic_ball_volume_lower {θ : ℝ} (hθ : 0 ≤ θ) :
    (2 / (3 * Real.pi)) * θ ^ 3 * (1 - θ ^ 2 / 5) ≤ (θ - Real.sin θ * Real.cos θ) / Real.pi := by
  have h2θ : 0 ≤ 2 * θ := by linarith
  have hsin := sin_le_taylor5 h2θ
  rw [Real.sin_two_mul] at hsin
  have hnum : (2 / 3 : ℝ) * θ ^ 3 * (1 - θ ^ 2 / 5) ≤ θ - Real.sin θ * Real.cos θ := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum Real.pi_pos.le
  have hlhs : ((2 / 3 : ℝ) * θ ^ 3 * (1 - θ ^ 2 / 5)) / Real.pi =
      (2 / (3 * Real.pi)) * θ ^ 3 * (1 - θ ^ 2 / 5) := by ring
  linarith

/-- Chained 4-digit lower bounds on `exp 11` and `exp 12` (fast kernel verification). -/
private theorem exp_eleven_twelve_gt :
    (59749 : ℝ) < Real.exp 11 ∧ (162370 : ℝ) < Real.exp 12 := by
  have he1 : (1359 / 500 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (7387 / 1000 : ℝ) < Real.exp 2 := by
    have hsq := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hsq
    push_cast at hsq; norm_num at hsq
    linarith only [hsq]
  have he4 : (5456 / 100 : ℝ) < Real.exp 4 := by
    have hsq := pow_lt_pow_left₀ he2 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hsq
    push_cast at hsq; norm_num at hsq
    linarith only [hsq]
  have he8 : (2976 : ℝ) < Real.exp 8 := by
    have hsq := pow_lt_pow_left₀ he4 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hsq
    push_cast at hsq; norm_num at hsq
    linarith only [hsq]
  have he12 : (162370 : ℝ) < Real.exp 12 := by
    have hmul := mul_lt_mul'' he8 he4 (by norm_num) (by norm_num)
    rw [← Real.exp_add, show (8 : ℝ) + 4 = 12 by norm_num] at hmul
    exact (show (162370 : ℝ) < 2976 * (5456 / 100) by norm_num).trans hmul
  have he3 : (20077 / 1000 : ℝ) < Real.exp 3 := by
    have hmul := mul_lt_mul'' he2 he1 (by norm_num) (by norm_num)
    rw [← Real.exp_add, show (2 : ℝ) + 1 = 3 by norm_num] at hmul
    exact (show (20077 / 1000 : ℝ) < (7387 / 1000) * (1359 / 500) by norm_num).trans hmul
  have he11 : (59749 : ℝ) < Real.exp 11 := by
    have hmul := mul_lt_mul'' he8 he3 (by norm_num) (by norm_num)
    rw [← Real.exp_add, show (8 : ℝ) + 3 = 11 by norm_num] at hmul
    exact (show (59749 : ℝ) < 2976 * (20077 / 1000) by norm_num).trans hmul
  exact ⟨he11, he12⟩

/-- Route D Theorem 3A-iv (Part 2): Spanning-tree 2-slice slab envelope constants `321 / 256`
and `5.61`: for all `N ≥ 4` and `β ≥ 1`, with `θ = √(5 / (56 β))`,
the spanning-tree `S^3`-ball slab bound is at most `((321 / 256) log β + 5.61) / β`. -/
theorem routeD_thm3A_iv_slab_tree_envelope {N : ℕ} (hN : 4 ≤ N) {β : ℝ} (hβ : 1 ≤ β) :
    let θ := Real.sqrt (5 / (56 * β))
    let linksPerPlaq := (5 * (N : ℝ) ^ 3 + 1) / (6 * (N : ℝ) ^ 3)
    let actPerPlaq := (84 * (N : ℝ) ^ 3 + 12) / (6 * (N : ℝ) ^ 3)
    let ballVol := (θ - Real.sin θ * Real.cos θ) / Real.pi
    linksPerPlaq ≤ 321 / 384 ∧
    actPerPlaq ≤ 85 / 6 ∧
    actPerPlaq * θ ^ 2 - (linksPerPlaq / β) * Real.log ballVol ≤
      ((321 / 256 : ℝ) * Real.log β + 561 / 100) / β := by
  intro θ linksPerPlaq actPerPlaq ballVol
  have hβpos : 0 < β := by linarith
  have hN3 : (64 : ℝ) ≤ (N : ℝ) ^ 3 := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
      _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
  have hN3pos : (0 : ℝ) < (N : ℝ) ^ 3 := by linarith
  have hlinks : linksPerPlaq ≤ 321 / 384 := by
    simp only [linksPerPlaq]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hN3]
  have hact : actPerPlaq ≤ 85 / 6 := by
    simp only [actPerPlaq]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hN3]
  refine ⟨hlinks, hact, ?_⟩
  have hθpos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ ^ 2 = 5 / (56 * β) := Real.sq_sqrt (by positivity)
  have h1m : (55 / 56 : ℝ) ≤ 1 - θ ^ 2 / 5 := by
    rw [hθsq]
    have : 5 / (56 * β) / 5 ≤ 1 / 56 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hβ]
    linarith only [this]
  have hvol_lb : (55 / (84 * Real.pi)) * θ ^ 3 ≤ ballVol := by
    have hs3 := s3_geodesic_ball_volume_lower hθpos.le
    have hmul : (2 / (3 * Real.pi)) * θ ^ 3 * (55 / 56) ≤
        (2 / (3 * Real.pi)) * θ ^ 3 * (1 - θ ^ 2 / 5) :=
      mul_le_mul_of_nonneg_left h1m (by positivity)
    have hsim : (2 / (3 * Real.pi)) * θ ^ 3 * (55 / 56) = (55 / (84 * Real.pi)) * θ ^ 3 := by
      ring
    linarith only [hs3, hmul, hsim]
  have hvol_pos : 0 < (55 / (84 * Real.pi)) * θ ^ 3 := by
    have := Real.pi_pos; positivity
  have hvol_le1 : ballVol ≤ 1 := by
    have hsin_le : -(1 : ℝ) ≤ Real.sin θ * Real.cos θ := by
      nlinarith only [Real.sin_le_one θ, Real.neg_one_le_sin θ,
        Real.cos_le_one θ, Real.neg_one_le_cos θ]
    have hθ_lt : θ < 1 := by
      rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
      linarith only [hβ]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    simp only [ballVol]
    rw [div_le_one Real.pi_pos]
    linarith only [hsin_le, hθ_lt, hpi]
  have hlog_ball_le0 : Real.log ballVol ≤ 0 :=
    Real.log_nonpos (hvol_pos.trans_le hvol_lb).le hvol_le1
  have hlog_lb : Real.log ((55 / (84 * Real.pi)) * θ ^ 3) ≤ Real.log ballVol :=
    Real.log_le_log hvol_pos hvol_lb
  have hneg_log : -Real.log ((55 / (84 * Real.pi)) * θ ^ 3) =
      (3 / 2 : ℝ) * Real.log β + (3 / 2 : ℝ) * Real.log (56 / 5) +
      Real.log (84 * Real.pi / 55) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.log ((55 / (84 * Real.pi)) * θ ^ 3) =
        Real.log (55 / (84 * Real.pi)) + 3 * Real.log θ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    have h2 : Real.log θ = (Real.log (5 / (56 * β))) / 2 := Real.log_sqrt (by positivity)
    have h3 : Real.log (5 / (56 * β)) = -Real.log (56 / 5) - Real.log β := by
      have : (5 : ℝ) / (56 * β) = ((56 / 5 : ℝ) * β)⁻¹ := by field_simp [hβpos.ne']
      rw [this, Real.log_inv, Real.log_mul (by norm_num) hβpos.ne']
      ring
    have h4 : Real.log (55 / (84 * Real.pi)) = -Real.log (84 * Real.pi / 55) := by
      have : (55 : ℝ) / (84 * Real.pi) = (84 * Real.pi / 55)⁻¹ := by field_simp [hpi.ne']
      rw [this, Real.log_inv]
    rw [h1, h2, h3, h4]; ring
  obtain ⟨he11, he12⟩ := exp_eleven_twelve_gt
  have hlog56 : Real.log (56 / 5 : ℝ) ≤ (12 + ((176235 : ℝ) / 162370 - 1)) / 5 := by
    have h5 : (56 / 5 : ℝ) ^ 5 ≤ 176235 := by norm_num
    have hratio : (56 / 5 : ℝ) ^ 5 / Real.exp 12 ≤ (176235 : ℝ) / 162370 :=
      (div_le_div_of_nonneg_right h5 (Real.exp_pos _).le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he12.le)
    have hl := Real.log_le_sub_one_of_pos (show 0 < (56 / 5 : ℝ) ^ 5 / Real.exp 12 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hl
    push_cast at hl
    linarith only [hl, hratio]
  have hlogpi : Real.log (84 * Real.pi / 55) ≤ 11 / 7 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hu : 84 * Real.pi / 55 < 4799 / 1000 := by linarith only [hpi_lt]
    have hu_nn : 0 ≤ 84 * Real.pi / 55 := by have := Real.pi_pos; positivity
    have h2 : (84 * Real.pi / 55) ^ 2 < 23031 / 1000 :=
      (pow_lt_pow_left₀ hu hu_nn (by norm_num : 2 ≠ 0)).trans (by norm_num)
    have h4 : (84 * Real.pi / 55) ^ 4 < 53043 / 100 := by
      have := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)
      rw [← pow_mul] at this
      exact this.trans (by norm_num)
    have h7 : (84 * Real.pi / 55) ^ 7 < 59749 := by
      have h6 : (84 * Real.pi / 55) ^ 6 < (53043 / 100 : ℝ) * (23031 / 1000) := by
        have := mul_lt_mul'' h4 h2 (by positivity) (by positivity)
        rwa [← pow_add] at this
      have h7' : (84 * Real.pi / 55) ^ 7 < ((53043 / 100 : ℝ) * (23031 / 1000)) * (4799 / 1000) := by
        have := mul_lt_mul'' h6 hu (by positivity) hu_nn
        rwa [← pow_succ] at this
      exact h7'.trans (by norm_num)
    have hlt : (84 * Real.pi / 55) ^ 7 < Real.exp 11 := h7.trans he11
    have hl := Real.log_lt_log (by have := Real.pi_pos; positivity) hlt
    rw [Real.log_pow, Real.log_exp] at hl
    push_cast at hl
    linarith only [hl]
  have hterm1 : actPerPlaq * θ ^ 2 ≤ ((85 / 6 : ℝ) * (5 / 56)) / β := by
    rw [hθsq]
    have h1 : actPerPlaq * (5 / (56 * β)) ≤ (85 / 6) * (5 / (56 * β)) :=
      mul_le_mul_of_nonneg_right hact (by positivity)
    have h2 : (85 / 6 : ℝ) * (5 / (56 * β)) = ((85 / 6 : ℝ) * (5 / 56)) / β := by ring
    linarith only [h1, h2]
  have hterm2 : -(linksPerPlaq / β) * Real.log ballVol ≤
      (321 / 384 : ℝ) * (-Real.log ((55 / (84 * Real.pi)) * θ ^ 3)) / β := by
    have hstep1 : linksPerPlaq * (-Real.log ballVol) ≤
        (321 / 384 : ℝ) * (-Real.log ((55 / (84 * Real.pi)) * θ ^ 3)) :=
      mul_le_mul hlinks (by linarith only [hlog_lb]) (by linarith only [hlog_ball_le0]) (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hstep1 hβpos.le
    have hL : -(linksPerPlaq / β) * Real.log ballVol = linksPerPlaq * (-Real.log ballVol) / β := by
      ring
    linarith only [hdiv, hL]
  have hconst_le : (85 / 6 : ℝ) * (5 / 56) +
      (321 / 384 : ℝ) * ((3 / 2 : ℝ) * Real.log (56 / 5) + Real.log (84 * Real.pi / 55)) ≤
      561 / 100 := by
    have hnum_c : (85 / 6 : ℝ) * (5 / 56) +
        (321 / 384 : ℝ) * ((3 / 2 : ℝ) * ((12 + ((176235 : ℝ) / 162370 - 1)) / 5) +
          (11 / 7 : ℝ)) ≤ 561 / 100 := by norm_num
    linarith only [hlog56, hlogpi, hnum_c]
  have hcomb : ((85 / 6 : ℝ) * (5 / 56)) / β +
      (321 / 384 : ℝ) * (-Real.log ((55 / (84 * Real.pi)) * θ ^ 3)) / β ≤
      ((321 / 256 : ℝ) * Real.log β + 561 / 100) / β := by
    rw [hneg_log, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hβpos.le
    linarith only [hconst_le]
  linarith only [hterm1, hterm2, hcomb]

/-- Route D Theorem 3A-iv (Part 3 — All-`N ≥ 1` Zero-Tree Drop-In):
without spanning-tree gauge fixing (`7 N^3` links, `96 N^3 β θ^2` action, valid for EVERY `N ≥ 1`
and `β ≥ 1`), setting `θ = √(7 / (64 β))` yields
`16 * θ^2 - (7 / (6 * β)) * log((θ - sin θ cos θ) / π) ≤ ((7 / 4) * log β + 7.46) / β`. -/
theorem routeD_thm3A_iv_all_N_envelope {β : ℝ} (hβ : 1 ≤ β) :
    let θ := Real.sqrt (7 / (64 * β))
    let ballVol := (θ - Real.sin θ * Real.cos θ) / Real.pi
    16 * θ ^ 2 - (7 / (6 * β)) * Real.log ballVol ≤
      ((7 / 4 : ℝ) * Real.log β + 746 / 100) / β := by
  intro θ ballVol
  have hβpos : 0 < β := by linarith
  have hθpos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ ^ 2 = 7 / (64 * β) := Real.sq_sqrt (by positivity)
  have h1m : (313 / 320 : ℝ) ≤ 1 - θ ^ 2 / 5 := by
    rw [hθsq]
    have : 7 / (64 * β) / 5 ≤ 7 / 320 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hβ]
    linarith only [this]
  have hvol_lb : (313 / (480 * Real.pi)) * θ ^ 3 ≤ ballVol := by
    have hs3 := s3_geodesic_ball_volume_lower hθpos.le
    have hmul : (2 / (3 * Real.pi)) * θ ^ 3 * (313 / 320) ≤
        (2 / (3 * Real.pi)) * θ ^ 3 * (1 - θ ^ 2 / 5) :=
      mul_le_mul_of_nonneg_left h1m (by positivity)
    have hsim : (2 / (3 * Real.pi)) * θ ^ 3 * (313 / 320) = (313 / (480 * Real.pi)) * θ ^ 3 := by
      ring
    linarith only [hs3, hmul, hsim]
  have hvol_pos : 0 < (313 / (480 * Real.pi)) * θ ^ 3 := by
    have := Real.pi_pos; positivity
  have hlog_lb : Real.log ((313 / (480 * Real.pi)) * θ ^ 3) ≤ Real.log ballVol :=
    Real.log_le_log hvol_pos hvol_lb
  have hneg_log : -Real.log ((313 / (480 * Real.pi)) * θ ^ 3) =
      (3 / 2 : ℝ) * Real.log β + (3 / 2 : ℝ) * Real.log (64 / 7) +
      Real.log (480 * Real.pi / 313) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.log ((313 / (480 * Real.pi)) * θ ^ 3) =
        Real.log (313 / (480 * Real.pi)) + 3 * Real.log θ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; rfl
    have h2 : Real.log θ = (Real.log (7 / (64 * β))) / 2 := Real.log_sqrt (by positivity)
    have h3 : Real.log (7 / (64 * β)) = -Real.log (64 / 7) - Real.log β := by
      have : (7 : ℝ) / (64 * β) = ((64 / 7 : ℝ) * β)⁻¹ := by field_simp [hβpos.ne']
      rw [this, Real.log_inv, Real.log_mul (by norm_num) hβpos.ne']
      ring
    have h4 : Real.log (313 / (480 * Real.pi)) = -Real.log (480 * Real.pi / 313) := by
      have : (313 : ℝ) / (480 * Real.pi) = (480 * Real.pi / 313)⁻¹ := by field_simp [hpi.ne']
      rw [this, Real.log_inv]
    rw [h1, h2, h3, h4]; ring
  have he11 : (59749 : ℝ) < Real.exp 11 := exp_eleven_twelve_gt.1
  have hlog64 : Real.log (64 / 7 : ℝ) ≤ (11 + ((63887 : ℝ) / 59749 - 1)) / 5 := by
    have h5 : (64 / 7 : ℝ) ^ 5 ≤ 63887 := by norm_num
    have hratio : (64 / 7 : ℝ) ^ 5 / Real.exp 11 ≤ (63887 : ℝ) / 59749 :=
      (div_le_div_of_nonneg_right h5 (Real.exp_pos _).le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he11.le)
    have hl := Real.log_le_sub_one_of_pos (show 0 < (64 / 7 : ℝ) ^ 5 / Real.exp 11 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hl
    push_cast at hl
    linarith only [hl, hratio]
  have hlog480 : Real.log (480 * Real.pi / 313) ≤ (11 + ((60280 : ℝ) / 59749 - 1)) / 7 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hu : 480 * Real.pi / 313 < 4818 / 1000 := by linarith only [hpi_lt]
    have hu_nn : 0 ≤ 480 * Real.pi / 313 := by have := Real.pi_pos; positivity
    have h2 : (480 * Real.pi / 313) ^ 2 < 23214 / 1000 :=
      (pow_lt_pow_left₀ hu hu_nn (by norm_num : 2 ≠ 0)).trans (by norm_num)
    have h4 : (480 * Real.pi / 313) ^ 4 < 53890 / 100 := by
      have := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)
      rw [← pow_mul] at this
      exact this.trans (by norm_num)
    have h7 : (480 * Real.pi / 313) ^ 7 ≤ 60280 := by
      have h6 : (480 * Real.pi / 313) ^ 6 < (53890 / 100 : ℝ) * (23214 / 1000) := by
        have := mul_lt_mul'' h4 h2 (by positivity) (by positivity)
        rwa [← pow_add] at this
      have h7' : (480 * Real.pi / 313) ^ 7 < ((53890 / 100 : ℝ) * (23214 / 1000)) * (4818 / 1000) := by
        have := mul_lt_mul'' h6 hu (by positivity) hu_nn
        rwa [← pow_succ] at this
      exact (h7'.trans (by norm_num)).le
    have hratio : (480 * Real.pi / 313) ^ 7 / Real.exp 11 ≤ (60280 : ℝ) / 59749 :=
      (div_le_div_of_nonneg_right h7 (Real.exp_pos _).le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he11.le)
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < (480 * Real.pi / 313) ^ 7 / Real.exp 11 by have := Real.pi_pos; positivity)
    rw [Real.log_div (by have := Real.pi_pos; positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hl
    push_cast at hl
    linarith only [hl, hratio]
  have hconst_le : (7 / 4 : ℝ) +
      (7 / 6 : ℝ) * ((3 / 2 : ℝ) * Real.log (64 / 7) + Real.log (480 * Real.pi / 313)) ≤
      746 / 100 := by
    have hnum_c : (7 / 4 : ℝ) +
        (7 / 6 : ℝ) * ((3 / 2 : ℝ) * ((11 + ((63887 : ℝ) / 59749 - 1)) / 5) +
          (11 + ((60280 : ℝ) / 59749 - 1)) / 7) ≤
        746 / 100 := by norm_num
    linarith only [hlog64, hlog480, hnum_c]
  have h1 : 16 * θ ^ 2 = (7 / 4 : ℝ) / β := by rw [hθsq]; ring
  have h2 : -(7 / (6 * β)) * Real.log ballVol ≤
      (7 / 6 : ℝ) * (-Real.log ((313 / (480 * Real.pi)) * θ ^ 3)) / β := by
    have hstep := mul_le_mul_of_nonneg_left (show -Real.log ballVol ≤
        -Real.log ((313 / (480 * Real.pi)) * θ ^ 3) by linarith only [hlog_lb])
      (show (0 : ℝ) ≤ 7 / (6 * β) by positivity)
    have hA : -(7 / (6 * β)) * Real.log ballVol = 7 / (6 * β) * (-Real.log ballVol) := by ring
    have hB : 7 / (6 * β) * (-Real.log ((313 / (480 * Real.pi)) * θ ^ 3)) =
        (7 / 6 : ℝ) * (-Real.log ((313 / (480 * Real.pi)) * θ ^ 3)) / β := by ring
    linarith only [hstep, hA, hB]
  have hcomb : (7 / 4 : ℝ) / β +
      (7 / 6 : ℝ) * (-Real.log ((313 / (480 * Real.pi)) * θ ^ 3)) / β ≤
      ((7 / 4 : ℝ) * Real.log β + 746 / 100) / β := by
    rw [hneg_log, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hβpos.le
    linarith only [hconst_le]
  linarith only [h1, h2, hcomb]

/-! ============================================================================
    PART II: ROUTE B (`route_b_affinity/REPORT.md`)
    ============================================================================ -/

/-! ### Section 3: Route B Theorem 1A — Single-Cut Bhattacharyya Bound & Tensor Additivity -/

/-- Route B Theorem 1A: Unconditional single-cut Bhattacharyya upper bound
`G_μ(r, u) ≤ G_μ^{diag}(r) = Y(2r) + 2 log A(μ_{2r}, μ) ≤ Y(2r)`. -/
theorem routeB_thm1A_single_cut_bhattacharyya {α : Type*} (s : Finset α)
    (Kr Lu : α → α → ℝ) (μ : α → ℝ)
    (hLu : ∀ y ∈ s, ∀ z ∈ s, 0 ≤ Lu y z)
    (hLu_sum : ∀ y ∈ s, ∑ z ∈ s, Lu y z = 1)
    (hμ : ∀ x ∈ s, 0 ≤ μ x) (hμ_sum : ∑ x ∈ s, μ x = 1)
    (hqpos : 0 < ∑ x ∈ s, ∑ z ∈ s,
      Real.sqrt (μ x) * Real.sqrt (∑ y ∈ s, (Kr x y) ^ 2 * Lu y z) * Real.sqrt (μ z)) :
    let B : α → α → ℝ := fun x z => Real.sqrt (∑ y ∈ s, (Kr x y) ^ 2 * Lu y z)
    let D2r : α → ℝ := fun x => ∑ y ∈ s, (Kr x y) ^ 2
    let Z2r : ℝ := ∑ x ∈ s, D2r x
    let μ2r : α → ℝ := fun x => D2r x / Z2r
    let Gμ : ℝ := 2 * Real.log (∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z))
    let Gdiag : ℝ := 2 * Real.log (∑ x ∈ s, Real.sqrt (μ x * D2r x))
    let A : ℝ := ∑ x ∈ s, Real.sqrt (μ2r x * μ x)
    Gμ ≤ Gdiag ∧ Gdiag = Real.log Z2r + 2 * Real.log A ∧ Gdiag ≤ Real.log Z2r := by
  intro B D2r Z2r μ2r Gμ Gdiag A
  -- Pointwise Cauchy-Schwarz in z: ∑_z √(μ z) B(x, z) ≤ √(D2r x).
  have hrow : ∀ x ∈ s, ∑ z ∈ s, Real.sqrt (μ z) * B x z ≤ Real.sqrt (D2r x) := by
    intro x hx
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun z => Real.sqrt (μ z)) (fun z => B x z)
    have h1 : ∑ z ∈ s, (Real.sqrt (μ z)) ^ 2 = 1 := by
      rw [← hμ_sum]; exact sum_congr rfl fun z hz => Real.sq_sqrt (hμ z hz)
    have h2 : ∑ z ∈ s, (B x z) ^ 2 = D2r x := by
      have hsq : ∑ z ∈ s, (B x z) ^ 2 = ∑ z ∈ s, ∑ y ∈ s, (Kr x y) ^ 2 * Lu y z :=
        sum_congr rfl fun z hz =>
          Real.sq_sqrt (sum_nonneg fun y hy => mul_nonneg (sq_nonneg _) (hLu y hy z hz))
      rw [hsq, sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [← mul_sum, hLu_sum y hy, mul_one]
    rw [h1, one_mul, h2] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hstep1 : ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z) ≤
      ∑ x ∈ s, Real.sqrt (μ x * D2r x) := by
    calc
      ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z)
          = ∑ x ∈ s, Real.sqrt (μ x) * ∑ z ∈ s, Real.sqrt (μ z) * B x z := by
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ ∑ x ∈ s, Real.sqrt (μ x) * Real.sqrt (D2r x) :=
            sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hrow x hx) (Real.sqrt_nonneg _)
      _ = ∑ x ∈ s, Real.sqrt (μ x * D2r x) :=
            sum_congr rfl fun x hx => (Real.sqrt_mul (hμ x hx) (D2r x)).symm
  have hdiag_pos : 0 < ∑ x ∈ s, Real.sqrt (μ x * D2r x) := lt_of_lt_of_le hqpos hstep1
  -- Cauchy-Schwarz in x: ∑ √(μ x D2r x) ≤ √Z2r.
  have hdiag_le_Z : ∑ x ∈ s, Real.sqrt (μ x * D2r x) ≤ Real.sqrt Z2r := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (μ x)) (fun x => Real.sqrt (D2r x))
    have h1 : ∑ x ∈ s, (Real.sqrt (μ x)) ^ 2 = 1 := by
      rw [← hμ_sum]; exact sum_congr rfl fun x hx => Real.sq_sqrt (hμ x hx)
    have h2 : ∑ x ∈ s, (Real.sqrt (D2r x)) ^ 2 = Z2r :=
      sum_congr rfl fun x _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have hrew : ∑ x ∈ s, Real.sqrt (μ x) * Real.sqrt (D2r x) = ∑ x ∈ s, Real.sqrt (μ x * D2r x) :=
      sum_congr rfl fun x hx => (Real.sqrt_mul (hμ x hx) _).symm
    rw [hrew, h1, one_mul, h2] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hZpos : 0 < Z2r := by
    have hsq : 0 < Real.sqrt Z2r := lt_of_lt_of_le hdiag_pos hdiag_le_Z
    by_contra hle; push_neg at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hsq
    linarith
  have hA_eq : A = (∑ x ∈ s, Real.sqrt (μ x * D2r x)) / Real.sqrt Z2r := by
    simp only [A, μ2r]
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← div_eq_mul_inv]
    have hDnn : 0 ≤ D2r x := sum_nonneg fun _ _ => sq_nonneg _
    rw [div_mul_eq_mul_div, Real.sqrt_div (mul_nonneg hDnn (hμ x hx)), mul_comm (D2r x) (μ x)]
  have h1 : Gμ ≤ Gdiag := by
    simp only [Gμ, Gdiag]
    linarith [Real.log_le_log hqpos hstep1]
  have h2 : Gdiag = Real.log Z2r + 2 * Real.log A := by
    simp only [Gdiag]
    rw [hA_eq, Real.log_div hdiag_pos.ne' (Real.sqrt_pos.mpr hZpos).ne', Real.log_sqrt hZpos.le]
    ring
  have h3 : Gdiag ≤ Real.log Z2r := by
    simp only [Gdiag]
    have hlog := Real.log_le_log hdiag_pos hdiag_le_Z
    rw [Real.log_sqrt hZpos.le] at hlog
    linarith
  exact ⟨h1, h2, h3⟩

/-- Route B Theorem 1A (Tensor Additivity): `G_μ^{diag}` is exactly additive on tensor products. -/
theorem routeB_thm1A_tensor_additivity {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (μ₁ D₁ : α → ℝ) (μ₂ D₂ : β → ℝ)
    (hμ₁ : ∀ x ∈ s₁, 0 ≤ μ₁ x) (hD₁ : ∀ x ∈ s₁, 0 ≤ D₁ x)
    (hpos₁ : 0 < ∑ x ∈ s₁, Real.sqrt (μ₁ x * D₁ x))
    (hpos₂ : 0 < ∑ y ∈ s₂, Real.sqrt (μ₂ y * D₂ y)) :
    2 * Real.log (∑ p ∈ s₁ ×ˢ s₂, Real.sqrt ((μ₁ p.1 * μ₂ p.2) * (D₁ p.1 * D₂ p.2))) =
      2 * Real.log (∑ x ∈ s₁, Real.sqrt (μ₁ x * D₁ x)) +
      2 * Real.log (∑ y ∈ s₂, Real.sqrt (μ₂ y * D₂ y)) := by
  have hfac : ∑ p ∈ s₁ ×ˢ s₂, Real.sqrt ((μ₁ p.1 * μ₂ p.2) * (D₁ p.1 * D₂ p.2)) =
      (∑ x ∈ s₁, Real.sqrt (μ₁ x * D₁ x)) * (∑ y ∈ s₂, Real.sqrt (μ₂ y * D₂ y)) := by
    rw [sum_product, sum_mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [show (μ₁ x * μ₂ y) * (D₁ x * D₂ y) = (μ₁ x * D₁ x) * (μ₂ y * D₂ y) by ring,
      Real.sqrt_mul (mul_nonneg (hμ₁ x hx) (hD₁ x hx))]
  rw [hfac, Real.log_mul hpos₁.ne' hpos₂.ne']
  ring

/-! ### Section 4: Route B Theorem 1B — Exact Schatten-Bridge Correspondence & Sandwich -/

/-- Finite nonnegative eigenvalue power-sum sandwich:
`λ_max^m ≤ ∑ λ_i^m ≤ λ_max^{m - 1} * ∑ λ_i` for every `m ≥ 1`. -/
theorem eigenvalue_power_sum_sandwich {α : Type*} (s : Finset α) (lam : α → ℝ)
    {i₀ : α} (hi₀ : i₀ ∈ s) (hnn : ∀ i ∈ s, 0 ≤ lam i) (hmax : ∀ i ∈ s, lam i ≤ lam i₀)
    {m : ℕ} (hm : 1 ≤ m) :
    (lam i₀) ^ m ≤ ∑ i ∈ s, (lam i) ^ m ∧
    ∑ i ∈ s, (lam i) ^ m ≤ (lam i₀) ^ (m - 1) * ∑ i ∈ s, lam i := by
  constructor
  · exact single_le_sum (fun i hi => pow_nonneg (hnn i hi) m) hi₀
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hpow : (lam i) ^ (m - 1) ≤ (lam i₀) ^ (m - 1) :=
      pow_le_pow_left₀ (hnn i hi) (hmax i hi) (m - 1)
    have hsplit : m - 1 + 1 = m := Nat.sub_add_cancel hm
    calc
      (lam i) ^ m = (lam i) ^ (m - 1) * lam i := by rw [← pow_succ, hsplit]
      _ ≤ (lam i₀) ^ (m - 1) * lam i := mul_le_mul_of_nonneg_right hpow (hnn i hi)

/-- Route B Theorem 1B: Exact Schatten-bridge correspondence `Ψ_m / m = C_m(ν₀) - C_m(ν)` and
tightened bridge-pressure sandwich `G_op ≤ Ψ_m / m + Y(2mr) / m` and
`Ψ_m / m ≤ ((m - 1) / m) * G_op + (Y(2r) - Y(2mr)) / m`. -/
theorem routeB_thm1B_schatten_bridge_sandwich {m : ℕ} (hm : 1 ≤ m)
    {trCm opC Z2r Z2mr : ℝ} (htr : 0 < trCm) (hop : 0 < opC) (hZ2r : 0 < Z2r) (hZ2mr : 0 < Z2mr)
    (hlo : opC ^ m ≤ trCm) (hhi : trCm ≤ opC ^ (m - 1) * Z2r) :
    let Ψm := Real.log (trCm / Z2mr)
    let Cm_ν0 := Real.log Z2r - Real.log Z2mr / (m : ℝ)
    let Cm_ν := Real.log Z2r - Real.log trCm / (m : ℝ)
    let Gop := Real.log opC
    let Y2r := Real.log Z2r
    let Y2mr := Real.log Z2mr
    Ψm / (m : ℝ) = Cm_ν0 - Cm_ν ∧
    Gop ≤ Ψm / (m : ℝ) + Y2mr / (m : ℝ) ∧
    Ψm / (m : ℝ) ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * Gop + (Y2r - Y2mr) / (m : ℝ) := by
  intro Ψm Cm_ν0 Cm_ν Gop Y2r Y2mr
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hΨ : Ψm = Real.log trCm - Y2mr := Real.log_div htr.ne' hZ2mr.ne'
  have hcorr : Ψm / (m : ℝ) = Cm_ν0 - Cm_ν := by
    rw [hΨ]
    simp only [Cm_ν0, Cm_ν, Y2mr]
    ring
  have hlog_lo : (m : ℝ) * Gop ≤ Real.log trCm := by
    have := Real.log_le_log (pow_pos hop m) hlo
    rwa [Real.log_pow] at this
  have hlog_hi : Real.log trCm ≤ ((m - 1 : ℕ) : ℝ) * Gop + Y2r := by
    have := Real.log_le_log htr hhi
    rwa [Real.log_mul (pow_pos hop (m - 1)).ne' hZ2r.ne', Real.log_pow] at this
  refine ⟨hcorr, ?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right hlog_lo hmpos.le
    rw [mul_div_cancel_left₀ _ hmpos.ne'] at hdiv
    rw [hΨ, sub_div]
    linarith
  · have hdiv := div_le_div_of_nonneg_right hlog_hi hmpos.le
    rw [add_div, ← div_mul_eq_mul_div] at hdiv
    rw [hΨ, sub_div, sub_div]
    linarith only [hdiv]

/-! ### Section 5: Route B Theorem 1C — Exact Finite-s Conditional Variance Identity -/

/-- Route B Theorem 1C (Part 1): Exact finite-`s` conditional variance operator identity
`E_{μ^2}[Var_{L_u}(k_x)] = Z_{2r} - Tr(K_{2r} Ltilde_u^2)`. -/
theorem routeB_thm1C_exact_variance_identity {α : Type*} (s : Finset α)
    (Kr Lu : α → α → ℝ) (μ : α → ℝ)
    (hKr_sym : ∀ x ∈ s, ∀ y ∈ s, Kr x y = Kr y x)
    (hμ_pos : ∀ x ∈ s, 0 < μ x)
    (hLu_sum : ∀ z ∈ s, ∑ y ∈ s, Lu z y = 1)
    (hLu_rev : ∀ y ∈ s, ∀ z ∈ s, μ y * Lu y z = μ z * Lu z y) :
    let k : α → α → ℝ := fun x y => Kr x y / Real.sqrt (μ x * μ y)
    let Ltilde : α → α → ℝ := fun y z => Real.sqrt (μ y) * Lu y z / Real.sqrt (μ z)
    let K2r : α → α → ℝ := fun x x' => ∑ y ∈ s, Kr x y * Kr y x'
    let Z2r : ℝ := ∑ x ∈ s, K2r x x
    ∑ x ∈ s, ∑ z ∈ s, μ x * μ z *
        ((∑ y ∈ s, Lu z y * (k x y) ^ 2) - (∑ y ∈ s, Lu z y * k x y) ^ 2) =
      Z2r - ∑ x ∈ s, ∑ x' ∈ s, K2r x x' * (∑ z ∈ s, Ltilde x' z * Ltilde z x) := by
  intro k Ltilde K2r Z2r
  -- Term 1: E_{μ^2}[L_u(k_x^2)(z)] = Z_{2r}.
  have hterm1 : ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * (k x y) ^ 2) = Z2r := by
    have hinner : ∀ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * (k x y) ^ 2) = K2r x x := by
      intro x hx
      calc
        ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * (k x y) ^ 2)
            = ∑ z ∈ s, ∑ y ∈ s, μ x * (μ z * Lu z y) * (k x y) ^ 2 := by
              refine sum_congr rfl fun z _ => ?_
              rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        _ = ∑ z ∈ s, ∑ y ∈ s, (Kr x y) ^ 2 * Lu y z := by
              refine sum_congr rfl fun z hz => sum_congr rfl fun y hy => ?_
              rw [← hLu_rev y hy z hz]
              simp only [k]
              rw [div_pow, Real.sq_sqrt (mul_pos (hμ_pos x hx) (hμ_pos y hy)).le]
              field_simp [(hμ_pos x hx).ne', (hμ_pos y hy).ne']
        _ = ∑ y ∈ s, ∑ z ∈ s, (Kr x y) ^ 2 * Lu y z := sum_comm
        _ = ∑ y ∈ s, (Kr x y) ^ 2 := by
              refine sum_congr rfl fun y hy => ?_
              rw [← mul_sum, hLu_sum y hy, mul_one]
        _ = K2r x x := sum_congr rfl fun y hy => by
              rw [hKr_sym y hy x hx, sq]
    exact sum_congr rfl hinner
  -- Term 2: E_{μ^2}[(L_u k_x(z))^2] = Tr(K_{2r} Ltilde_u^2).
  have hLtilde_sym : ∀ y ∈ s, ∀ z ∈ s, Ltilde y z = Ltilde z y := by
    intro y hy z hz
    simp only [Ltilde]
    have hμy := hμ_pos y hy
    have hμz := hμ_pos z hz
    have hsqy : 0 < Real.sqrt (μ y) := Real.sqrt_pos.mpr hμy
    have hsqz : 0 < Real.sqrt (μ z) := Real.sqrt_pos.mpr hμz
    rw [div_eq_div_iff hsqz.ne' hsqy.ne']
    have h1 : Real.sqrt (μ y) * Lu y z * Real.sqrt (μ y) = μ y * Lu y z := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt hμy.le]
    have h2 : Real.sqrt (μ z) * Lu z y * Real.sqrt (μ z) = μ z * Lu z y := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt hμz.le]
    rw [h1, h2]
    exact hLu_rev y hy z hz
  have hterm2 : ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * k x y) ^ 2 =
      ∑ x ∈ s, ∑ x' ∈ s, K2r x x' * (∑ z ∈ s, Ltilde x' z * Ltilde z x) := by
    have hfac : ∀ x ∈ s, ∀ z ∈ s,
        μ x * μ z * (∑ y ∈ s, Lu z y * k x y) ^ 2 =
        (∑ y ∈ s, Ltilde z y * Kr x y) ^ 2 := by
      intro x hx z hz
      have hμx := hμ_pos x hx
      have hμz := hμ_pos z hz
      have hsqx : 0 < Real.sqrt (μ x) := Real.sqrt_pos.mpr hμx
      have hsqz : 0 < Real.sqrt (μ z) := Real.sqrt_pos.mpr hμz
      have hinner : Real.sqrt (μ x) * Real.sqrt (μ z) * ∑ y ∈ s, Lu z y * k x y =
          ∑ y ∈ s, Ltilde z y * Kr x y := by
        rw [mul_sum]
        refine sum_congr rfl fun y hy => ?_
        have hμy := hμ_pos y hy
        simp only [k, Ltilde]
        rw [Real.sqrt_mul hμx.le]
        field_simp [hsqx.ne', hsqz.ne', (Real.sqrt_pos.mpr hμy).ne']
      calc
        μ x * μ z * (∑ y ∈ s, Lu z y * k x y) ^ 2
            = (Real.sqrt (μ x) * Real.sqrt (μ z) * ∑ y ∈ s, Lu z y * k x y) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hμx.le, Real.sq_sqrt hμz.le]
        _ = (∑ y ∈ s, Ltilde z y * Kr x y) ^ 2 := by rw [hinner]
    calc
      ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * k x y) ^ 2
          = ∑ x ∈ s, ∑ z ∈ s, (∑ y ∈ s, Ltilde z y * Kr x y) ^ 2 :=
            sum_congr rfl fun x hx => sum_congr rfl fun z hz => hfac x hx z hz
      _ = ∑ x ∈ s, ∑ z ∈ s, ∑ y₁ ∈ s, ∑ y₂ ∈ s,
            (Ltilde z y₁ * Kr x y₁) * (Ltilde z y₂ * Kr x y₂) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
            rw [sq, sum_mul_sum]
      _ = ∑ y₁ ∈ s, ∑ y₂ ∈ s,
            (∑ x ∈ s, Kr y₁ x * Kr x y₂) * (∑ z ∈ s, Ltilde y₂ z * Ltilde z y₁) := by
            -- Reorder sums: (x, z, y₁, y₂) -> (y₁, y₂, x, z) and use symmetries of Kr, Ltilde.
            have h1 : ∀ x ∈ s,
                ∑ z ∈ s, ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Ltilde z y₁ * Kr x y₁) * (Ltilde z y₂ * Kr x y₂) =
                ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Kr y₁ x * Kr x y₂) * ∑ z ∈ s, Ltilde y₂ z * Ltilde z y₁ := by
              intro x hx
              rw [sum_comm]
              refine sum_congr rfl fun y₁ hy₁ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun y₂ hy₂ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun z hz => ?_
              rw [hKr_sym y₁ hy₁ x hx, hLtilde_sym y₂ hy₂ z hz]
              ring
            rw [sum_congr rfl h1, sum_comm]
            refine sum_congr rfl fun y₁ _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun y₂ _ => ?_
            rw [sum_mul]
      _ = ∑ x ∈ s, ∑ x' ∈ s, K2r x x' * (∑ z ∈ s, Ltilde x' z * Ltilde z x) := rfl
  -- Subtract Term 2 from Term 1.
  have hsplit : ∑ x ∈ s, ∑ z ∈ s, μ x * μ z *
        ((∑ y ∈ s, Lu z y * (k x y) ^ 2) - (∑ y ∈ s, Lu z y * k x y) ^ 2) =
      (∑ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * (k x y) ^ 2)) -
      (∑ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * k x y) ^ 2) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [hsplit, hterm1, hterm2]

/-- Route B Theorem 1C (Part 2): Upper bound `e^{G_μ/2} ≤ M₀ + √(Z_{2r} - Tr(K_{2r} Ltilde_u^2))`. -/
theorem routeB_thm1C_Gmu_variance_bound {α : Type*} (s : Finset α)
    (Kr Lu : α → α → ℝ) (μ : α → ℝ)
    (hKr_nn : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ Kr x y)
    (hKr_sym : ∀ x ∈ s, ∀ y ∈ s, Kr x y = Kr y x)
    (hμ_pos : ∀ x ∈ s, 0 < μ x) (hμ_sum : ∑ x ∈ s, μ x = 1)
    (hLu_nn : ∀ y ∈ s, ∀ z ∈ s, 0 ≤ Lu y z)
    (hLu_sum : ∀ z ∈ s, ∑ y ∈ s, Lu z y = 1)
    (hLu_rev : ∀ y ∈ s, ∀ z ∈ s, μ y * Lu y z = μ z * Lu z y) :
    let k : α → α → ℝ := fun x y => Kr x y / Real.sqrt (μ x * μ y)
    let Ltilde : α → α → ℝ := fun y z => Real.sqrt (μ y) * Lu y z / Real.sqrt (μ z)
    let K2r : α → α → ℝ := fun x x' => ∑ y ∈ s, Kr x y * Kr y x'
    let Z2r : ℝ := ∑ x ∈ s, K2r x x
    let B : α → α → ℝ := fun x z => Real.sqrt (∑ y ∈ s, (Kr x y) ^ 2 * Lu y z)
    let M₀ : ℝ := ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * (∑ y ∈ s, Lu z y * k x y)
    ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z) ≤
      M₀ + Real.sqrt (Z2r - ∑ x ∈ s, ∑ x' ∈ s, K2r x x' * (∑ z ∈ s, Ltilde x' z * Ltilde z x)) := by
  intro k Ltilde K2r Z2r B M₀
  -- Reversibility identity: √(μ x) B(x, z) √(μ z) = μ x * μ z * √(L_u(k_x^2)(z)).
  have hB_id : ∀ x ∈ s, ∀ z ∈ s,
      Real.sqrt (μ x) * B x z * Real.sqrt (μ z) =
      μ x * μ z * Real.sqrt (∑ y ∈ s, Lu z y * (k x y) ^ 2) := by
    intro x hx z hz
    have hμx := hμ_pos x hx
    have hμz := hμ_pos z hz
    have hsum_eq : ∑ y ∈ s, (Kr x y) ^ 2 * Lu y z =
        μ x * μ z * ∑ y ∈ s, Lu z y * (k x y) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hμy := hμ_pos y hy
      simp only [k]
      rw [div_pow, Real.sq_sqrt (mul_pos hμx hμy).le]
      have hrev := hLu_rev y hy z hz
      field_simp [hμx.ne', hμy.ne']
      nlinarith only [hrev]
    simp only [B]
    rw [hsum_eq, Real.sqrt_mul (mul_pos hμx hμz).le, Real.sqrt_mul hμx.le]
    have h1 := Real.sq_sqrt hμx.le
    have h2 := Real.sq_sqrt hμz.le
    have h3 : Real.sqrt (μ x) * Real.sqrt (μ x) = μ x := by rw [← sq, h1]
    have h4 : Real.sqrt (μ z) * Real.sqrt (μ z) = μ z := by rw [← sq, h2]
    calc
      Real.sqrt (μ x) * (Real.sqrt (μ x) * Real.sqrt (μ z) * Real.sqrt (∑ y ∈ s, Lu z y * k x y ^ 2)) *
          Real.sqrt (μ z)
          = (Real.sqrt (μ x) * Real.sqrt (μ x)) * (Real.sqrt (μ z) * Real.sqrt (μ z)) *
            Real.sqrt (∑ y ∈ s, Lu z y * k x y ^ 2) := by ring
      _ = μ x * μ z * Real.sqrt (∑ y ∈ s, Lu z y * k x y ^ 2) := by rw [h3, h4]
  -- Pointwise variance bound: √(L_u(k_x^2)) - L_u(k_x) ≤ √(L_u(k_x^2) - (L_u(k_x))^2).
  have hpt_var : ∀ x ∈ s, ∀ z ∈ s,
      let v2 := ∑ y ∈ s, Lu z y * (k x y) ^ 2
      let v1 := ∑ y ∈ s, Lu z y * k x y
      0 ≤ v2 - v1 ^ 2 ∧ Real.sqrt v2 - v1 ≤ Real.sqrt (v2 - v1 ^ 2) := by
    intro x hx z hz v2 v1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun y => Real.sqrt (Lu z y)) (fun y => Real.sqrt (Lu z y) * k x y)
    have hL1 : ∑ y ∈ s, Real.sqrt (Lu z y) * (Real.sqrt (Lu z y) * k x y) = v1 := by
      refine sum_congr rfl fun y hy => ?_
      rw [← mul_assoc, ← sq, Real.sq_sqrt (hLu_nn z hz y hy)]
    have hL2 : ∑ y ∈ s, (Real.sqrt (Lu z y)) ^ 2 = 1 := by
      rw [← hLu_sum z hz]
      exact sum_congr rfl fun y hy => Real.sq_sqrt (hLu_nn z hz y hy)
    have hL3 : ∑ y ∈ s, (Real.sqrt (Lu z y) * k x y) ^ 2 = v2 := by
      refine sum_congr rfl fun y hy => ?_
      rw [mul_pow, Real.sq_sqrt (hLu_nn z hz y hy)]
    rw [hL1, hL2, one_mul, hL3] at hcs
    have hvar_nn : 0 ≤ v2 - v1 ^ 2 := by linarith
    have hv1_nn : 0 ≤ v1 := sum_nonneg fun y hy =>
      mul_nonneg (hLu_nn z hz y hy) (div_nonneg (hKr_nn x hx y hy) (Real.sqrt_nonneg _))
    have hv2_nn : 0 ≤ v2 := by nlinarith only [hvar_nn, sq_nonneg v1]
    have hdiff_nn : 0 ≤ Real.sqrt v2 - v1 := by
      have := Real.le_sqrt_of_sq_le hcs; linarith
    refine ⟨hvar_nn, Real.le_sqrt_of_sq_le ?_⟩
    have hsq2 : (Real.sqrt v2) ^ 2 = v2 := Real.sq_sqrt hv2_nn
    nlinarith only [hsq2, mul_nonneg hv1_nn hdiff_nn]
  -- Average over μ ⊗ μ and apply Cauchy-Schwarz (Jensen for sqrt).
  let varFn : α → α → ℝ := fun x z =>
    (∑ y ∈ s, Lu z y * (k x y) ^ 2) - (∑ y ∈ s, Lu z y * k x y) ^ 2
  have hdiff_le : (∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z)) - M₀ ≤
      ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * Real.sqrt (varFn x z) := by
    rw [sum_congr rfl fun x hx => sum_congr rfl fun z hz => hB_id x hx z hz]
    simp only [M₀]
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun z hz => ?_
    have hmu := mul_pos (hμ_pos x hx) (hμ_pos z hz)
    have hpt := (hpt_var x hx z hz).2
    have hmul := mul_le_mul_of_nonneg_left hpt hmu.le
    linarith only [hmul]
  have hjensen : ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * Real.sqrt (varFn x z) ≤
      Real.sqrt (∑ x ∈ s, ∑ z ∈ s, μ x * μ z * varFn x z) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
      (fun p => Real.sqrt (μ p.1 * μ p.2))
      (fun p => Real.sqrt (μ p.1 * μ p.2) * Real.sqrt (varFn p.1 p.2))
    have h1 : ∑ p ∈ s ×ˢ s, (Real.sqrt (μ p.1 * μ p.2)) ^ 2 = 1 := by
      rw [sum_product]
      have hsq : ∑ x ∈ s, ∑ z ∈ s, (Real.sqrt (μ x * μ z)) ^ 2 = ∑ x ∈ s, ∑ z ∈ s, μ x * μ z :=
        sum_congr rfl fun x hx => sum_congr rfl fun z hz =>
          Real.sq_sqrt (mul_pos (hμ_pos x hx) (hμ_pos z hz)).le
      rw [hsq, ← sum_mul_sum, hμ_sum, mul_one]
    have h2 : ∑ p ∈ s ×ˢ s,
        Real.sqrt (μ p.1 * μ p.2) * (Real.sqrt (μ p.1 * μ p.2) * Real.sqrt (varFn p.1 p.2)) =
        ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * Real.sqrt (varFn x z) := by
      rw [sum_product]
      refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
      rw [← mul_assoc, ← sq, Real.sq_sqrt (mul_pos (hμ_pos x hx) (hμ_pos z hz)).le]
    have h3 : ∑ p ∈ s ×ˢ s, (Real.sqrt (μ p.1 * μ p.2) * Real.sqrt (varFn p.1 p.2)) ^ 2 =
        ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * varFn x z := by
      rw [sum_product]
      refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
      rw [mul_pow, Real.sq_sqrt (mul_pos (hμ_pos x hx) (hμ_pos z hz)).le,
        Real.sq_sqrt (hpt_var x hx z hz).1]
    rw [h1, one_mul, h2, h3] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hid := routeB_thm1C_exact_variance_identity s Kr Lu μ hKr_sym hμ_pos hLu_sum hLu_rev
  dsimp only [varFn] at hdiff_le hjensen
  rw [hid] at hjensen
  linarith

/-! ### Section 6: Route B Theorem 1D — Conductance Factor-2 & Small-Step Convexity -/

/-- `2 θ ≤ exp θ - exp (-θ)` for all `θ ≥ 0` (i.e. `sinh θ ≥ θ`). -/
theorem two_mul_le_exp_sub_exp_neg {θ : ℝ} (hθ : 0 ≤ θ) :
    2 * θ ≤ Real.exp θ - Real.exp (-θ) := by
  let g : ℝ → ℝ := fun u => Real.exp u - Real.exp (-u) - 2 * u
  have hderiv : ∀ u, HasDerivAt g (Real.exp u + Real.exp (-u) - 2) u := by
    intro u
    have h1 := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have h3 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
      (fun u _ => by
        rw [(hderiv u).deriv]
        have he : 0 < Real.exp u := Real.exp_pos u
        have hinv : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
        rw [hinv]
        have hsq : 0 ≤ (Real.exp u - 1) ^ 2 / Real.exp u := div_nonneg (sq_nonneg _) he.le
        have hid : (Real.exp u - 1) ^ 2 / Real.exp u = Real.exp u + (Real.exp u)⁻¹ - 2 := by
          field_simp [he.ne']; ring
        linarith)
  have h0 := hmono (Set.self_mem_Ici) hθ hθ
  simp only [g, neg_zero, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

/-- Route B Theorem 1D (Part 1a): Universal conductance ratio inequality
`2 ≤ (t - 1) * (t + 1) / (t * log t)` for all `t > 0, t ≠ 1`. -/
theorem routeB_thm1D_conductance_ratio_ge_two {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    2 ≤ (t - 1) * (t + 1) / (t * Real.log t) := by
  set θ := Real.log t
  have hexp : Real.exp θ = t := Real.exp_log ht
  have hexp_neg : Real.exp (-θ) = t⁻¹ := by rw [Real.exp_neg, hexp]
  have hrew : (t - 1) * (t + 1) / (t * θ) = (Real.exp θ - Real.exp (-θ)) / θ := by
    rw [hexp, hexp_neg]
    have hθne : θ ≠ 0 := fun h => hne (by rw [← hexp, h, Real.exp_zero])
    field_simp [ht.ne', hθne]; ring
  rw [hrew]
  rcases lt_or_gt_of_ne (show θ ≠ 0 from fun h => hne (by rw [← hexp, h, Real.exp_zero])) with hlt | hgt
  · have hpos : 0 ≤ -θ := by linarith
    have h2 := two_mul_le_exp_sub_exp_neg hpos
    rw [neg_neg] at h2
    rw [le_div_iff_of_neg hlt]
    linarith
  · rw [le_div_iff₀ hgt]
    exact two_mul_le_exp_sub_exp_neg hgt.le

/-- Route B Theorem 1D (Part 1b): For EVERY finite reversible Markov chain with nonnegative
conductances `c(y, z) ≥ 0` and strictly positive function `f > 0`,
`2 * E_μ(f, log f) ≤ -E_μ(f^{-1}, f^2)`. -/
theorem routeB_thm1D_dirichlet_factor_two {α : Type*} (s : Finset α)
    (c : α → α → ℝ) (f : α → ℝ)
    (hc : ∀ y ∈ s, ∀ z ∈ s, 0 ≤ c y z)
    (hf : ∀ y ∈ s, 0 < f y) :
    2 * ((1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s, c y z * (f y - f z) * (Real.log (f y) - Real.log (f z))) ≤
      -(1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s, c y z * ((f y)⁻¹ - (f z)⁻¹) * ((f y) ^ 2 - (f z) ^ 2) := by
  -- Prove termwise: 2 * (f y - f z) * (log(f y) - log(f z)) ≤ -((f y)⁻¹ - (f z)⁻¹) * ((f y)^2 - (f z)^2).
  have hpt : ∀ y ∈ s, ∀ z ∈ s,
      2 * ((f y - f z) * (Real.log (f y) - Real.log (f z))) ≤
      -((f y)⁻¹ - (f z)⁻¹) * ((f y) ^ 2 - (f z) ^ 2) := by
    intro y hy z hz
    have hfy := hf y hy
    have hfz := hf z hz
    by_cases heq : f y = f z
    · simp [heq]
    · set t := f y / f z
      have htpos : 0 < t := div_pos hfy hfz
      have htne : t ≠ 1 := fun h => heq ((div_eq_one_iff_eq hfz.ne').mp h)
      have hrat := routeB_thm1D_conductance_ratio_ge_two htpos htne
      have hlog : Real.log (f y) - Real.log (f z) = Real.log t :=
        (Real.log_div hfy.ne' hfz.ne').symm
      have hL : (f y - f z) * (Real.log (f y) - Real.log (f z)) =
          f z * ((t - 1) * Real.log t) := by
        rw [hlog]; simp only [t]; field_simp [hfz.ne']
      have hR : -((f y)⁻¹ - (f z)⁻¹) * ((f y) ^ 2 - (f z) ^ 2) =
          f z * ((t - 1) * (t - 1) * (t + 1) / t) := by
        simp only [t]; field_simp [hfy.ne', hfz.ne']; ring
      rw [hL, hR]
      have hcore : 2 * ((t - 1) * Real.log t) ≤ (t - 1) * (t - 1) * (t + 1) / t := by
        rcases lt_or_gt_of_ne htne with hlt | hgt
        · have hlog_neg : Real.log t < 0 := Real.log_neg htpos hlt
          have hden_neg : t * Real.log t < 0 := mul_neg_of_pos_of_neg htpos hlog_neg
          have hmul := (le_div_iff_of_neg hden_neg).mp hrat
          have htm1_neg : t - 1 < 0 := by linarith
          have hstep := mul_le_mul_of_nonpos_left hmul htm1_neg.le
          have hdiv := div_le_div_of_nonneg_right hstep htpos.le
          have hA : (t - 1) * (2 * (t * Real.log t)) / t = 2 * ((t - 1) * Real.log t) := by
            field_simp [htpos.ne']
          have hB : (t - 1) * ((t - 1) * (t + 1)) / t = (t - 1) * (t - 1) * (t + 1) / t := by
            ring
          linarith
        · have hlog_pos : 0 < Real.log t := Real.log_pos hgt
          have hden_pos : 0 < t * Real.log t := mul_pos htpos hlog_pos
          have hmul := (le_div_iff₀ hden_pos).mp hrat
          have htm1_pos : 0 ≤ t - 1 := by linarith
          have hstep := mul_le_mul_of_nonneg_left hmul htm1_pos
          have hdiv := div_le_div_of_nonneg_right hstep htpos.le
          have hA : (t - 1) * (2 * (t * Real.log t)) / t = 2 * ((t - 1) * Real.log t) := by
            field_simp [htpos.ne']
          have hB : (t - 1) * ((t - 1) * (t + 1)) / t = (t - 1) * (t - 1) * (t + 1) / t := by
            ring
          linarith
      have hfz_mul := mul_le_mul_of_nonneg_left hcore hfz.le
      linarith
  have hsum : ∑ y ∈ s, ∑ z ∈ s, c y z * (2 * ((f y - f z) * (Real.log (f y) - Real.log (f z)))) ≤
      ∑ y ∈ s, ∑ z ∈ s, c y z * (-((f y)⁻¹ - (f z)⁻¹) * ((f y) ^ 2 - (f z) ^ 2)) :=
    sum_le_sum fun y hy => sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (hpt y hy z hz) (hc y hy z hz)
  have hL : 2 * ((1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s,
      c y z * (f y - f z) * (Real.log (f y) - Real.log (f z))) =
      (1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s,
      c y z * (2 * ((f y - f z) * (Real.log (f y) - Real.log (f z)))) := by
    have hcancel : 2 * ((1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s,
        c y z * (f y - f z) * (Real.log (f y) - Real.log (f z))) =
        ∑ y ∈ s, ∑ z ∈ s, c y z * (f y - f z) * (Real.log (f y) - Real.log (f z)) := by ring
    rw [hcancel, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  have hR : -(1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s,
      c y z * ((f y)⁻¹ - (f z)⁻¹) * ((f y) ^ 2 - (f z) ^ 2) =
      (1 / 2 : ℝ) * ∑ y ∈ s, ∑ z ∈ s,
      c y z * (-((f y)⁻¹ - (f z)⁻¹) * ((f y) ^ 2 - (f z) ^ 2)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Route B Theorem 1D (Part 2 — Red-Team Zero-Error Tightening):
for `D = M * u₀ ≤ s` and discrete convex `H`, `δ_{M u₀} ≥ M * δ_{u₀}` and therefore
`J(q * D, D) ≤ M * J(q * D, u₀)` with ZERO additive error (which strictly strengthens
`J(q * D, D) ≤ M * J(q * D, u₀) + M * δ_{u₀}` whenever `δ_{u₀} ≥ 0`). -/
theorem routeB_thm1D_small_step_convexity {H : ℕ → ℝ}
    (hconv : ∀ j, H (j + 1) - H j ≤ H (j + 2) - H (j + 1))
    (s q M u₀ : ℕ) (hMs : M * u₀ ≤ s) (hδu : 0 ≤ H (s - u₀) - H s) :
    let D := M * u₀
    let J := fun r u => H r - H (r + u) - H (s - u) + H s
    let δ := fun v => H (s - v) - H s
    (M : ℝ) * δ u₀ ≤ δ D ∧
    J (q * D) D ≤ (M : ℝ) * J (q * D) u₀ ∧
    J (q * D) D ≤ (M : ℝ) * J (q * D) u₀ + (M : ℝ) * δ u₀ := by
  intro D J δ
  have hdiff_mono : ∀ {a b : ℕ}, a ≤ b → H (a + 1) - H a ≤ H (b + 1) - H b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hconv k)
  have hstep_mono : ∀ {a b : ℕ}, a ≤ b → H (a + u₀) - H a ≤ H (b + u₀) - H b := by
    intro a b hab
    have htel : ∀ c n : ℕ, H (c + n) - H c = ∑ k ∈ range n, (H (c + k + 1) - H (c + k)) := by
      intro c n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ← ih]
        have : c + (n + 1) = c + n + 1 := by omega
        rw [this]; ring
    rw [htel a u₀, htel b u₀]
    exact sum_le_sum fun k _ => hdiff_mono (by omega)
  have htelM : ∀ n : ℕ,
      H (q * D) - H (q * D + n * u₀) =
      ∑ m ∈ range n, (H (q * D + m * u₀) - H (q * D + (m + 1) * u₀)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      ring
  have hbound : H (q * D) - H (q * D + M * u₀) ≤ (M : ℝ) * (H (q * D) - H (q * D + u₀)) := by
    rw [htelM M]
    calc
      ∑ m ∈ range M, (H (q * D + m * u₀) - H (q * D + (m + 1) * u₀))
          ≤ ∑ _m ∈ range M, (H (q * D) - H (q * D + u₀)) := by
            refine sum_le_sum fun m _ => ?_
            have hstep := hstep_mono (a := q * D) (b := q * D + m * u₀) (by omega)
            have hadd : q * D + m * u₀ + u₀ = q * D + (m + 1) * u₀ := by ring
            rw [hadd] at hstep
            linarith
      _ = (M : ℝ) * (H (q * D) - H (q * D + u₀)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
  -- Superadditivity of δ_v = H(s - v) - H(s): M * δ_{u₀} ≤ δ_{M * u₀}.
  have htel_δ : ∀ n : ℕ,
      H (s - n * u₀) - H s =
      ∑ m ∈ range n, (H (s - (m + 1) * u₀) - H (s - m * u₀)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      ring
  have hδ_super : (M : ℝ) * δ u₀ ≤ δ D := by
    simp only [δ, D]
    rw [htel_δ M]
    calc
      (M : ℝ) * (H (s - u₀) - H s)
          = ∑ _m ∈ range M, (H (s - u₀) - H s) := by
            rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ range M, (H (s - (m + 1) * u₀) - H (s - m * u₀)) := by
            refine sum_le_sum fun m hm => ?_
            rw [mem_range] at hm
            have hle1 : (m + 1) * u₀ ≤ M * u₀ := Nat.mul_le_mul_right u₀ hm
            have hu_le : u₀ ≤ (m + 1) * u₀ := Nat.le_mul_of_pos_left u₀ (Nat.succ_pos m)
            have hstep := hstep_mono (a := s - (m + 1) * u₀) (b := s - u₀)
              (Nat.sub_le_sub_left hu_le s)
            have h1 : s - (m + 1) * u₀ + u₀ = s - m * u₀ := by
              have : (m + 1) * u₀ = m * u₀ + u₀ := by ring
              omega
            have h2 : s - u₀ + u₀ = s := by omega
            rw [h1, h2] at hstep
            linarith
  have hzero : J (q * D) D ≤ (M : ℝ) * J (q * D) u₀ := by
    simp only [J, D]
    simp only [δ, D] at hδ_super
    linarith
  have hMδ_nn : 0 ≤ (M : ℝ) * δ u₀ := mul_nonneg (Nat.cast_nonneg M) hδu
  exact ⟨hδ_super, hzero, by linarith⟩

/-! ### Section 7: Route B Theorem 2A — Signed/Complex-Mark Equivalence Lemma -/

/-- Route B Theorem 2A: Signed/complex-mark equivalence lemma for `Ξ₀(A)`.
For bounded conditional mark `g : α → ℂ` (`‖g i‖ ≤ 1`) with `2 p₀ ≤ ‖E_μ[g]‖`,
the plain endpoint event `E = {i | p₀ ≤ ‖g i‖}` satisfies `μ(E) ≥ p₀` and
`p₀^2 * exp(Fq) * ν(E) ≤ exp(Fq) * E_ν[‖g‖^2] = Ξ₀(A)`. -/
theorem routeB_thm2A_signed_mark_equivalence {α : Type*} (s : Finset α)
    (μ ν : α → ℝ) (g : α → ℂ) {p₀ Fq : ℝ}
    (hp₀ : 0 < p₀)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμ_sum : ∑ i ∈ s, μ i = 1)
    (hν : ∀ i ∈ s, 0 ≤ ν i)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hmean : 2 * p₀ ≤ ‖∑ i ∈ s, (μ i : ℂ) * g i‖) :
    let E := s.filter (fun i => p₀ ≤ ‖g i‖)
    p₀ ≤ ∑ i ∈ E, μ i ∧
    p₀ ^ 2 * Real.exp Fq * (∑ i ∈ E, ν i) ≤ Real.exp Fq * ∑ i ∈ s, ν i * ‖g i‖ ^ 2 := by
  classical
  intro E
  constructor
  · have hnorm_le : ‖∑ i ∈ s, (μ i : ℂ) * g i‖ ≤ ∑ i ∈ s, μ i * ‖g i‖ := by
      calc
        ‖∑ i ∈ s, (μ i : ℂ) * g i‖ ≤ ∑ i ∈ s, ‖(μ i : ℂ) * g i‖ := norm_sum_le _ _
        _ = ∑ i ∈ s, μ i * ‖g i‖ := sum_congr rfl fun i hi => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ i hi)]
    have hsplit : ∑ i ∈ s, μ i * ‖g i‖ =
        (∑ i ∈ E, μ i * ‖g i‖) + (∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i * ‖g i‖) :=
      (sum_filter_add_sum_filter_not s (fun i => p₀ ≤ ‖g i‖) (fun i => μ i * ‖g i‖)).symm
    have h1 : ∑ i ∈ E, μ i * ‖g i‖ ≤ ∑ i ∈ E, μ i :=
      sum_le_sum fun i hi => by
        have his := (mem_filter.mp hi).1
        simpa using mul_le_mul_of_nonneg_left (hg i his) (hμ i his)
    have h2 : ∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i * ‖g i‖ ≤ p₀ := by
      have hlt : ∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i * ‖g i‖ ≤
          ∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i * p₀ :=
        sum_le_sum fun i hi => by
          have ⟨his, hnot⟩ := mem_filter.mp hi
          push_neg at hnot
          exact mul_le_mul_of_nonneg_left hnot.le (hμ i his)
      have hsub : ∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i ≤ 1 := by
        rw [← hμ_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hμ i hi
      calc
        ∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i * ‖g i‖
            ≤ (∑ i ∈ s.filter (fun i => ¬ p₀ ≤ ‖g i‖), μ i) * p₀ := by rwa [← sum_mul] at hlt
        _ ≤ 1 * p₀ := mul_le_mul_of_nonneg_right hsub hp₀.le
        _ = p₀ := one_mul p₀
    linarith
  · have hνE : p₀ ^ 2 * ∑ i ∈ E, ν i ≤ ∑ i ∈ s, ν i * ‖g i‖ ^ 2 := by
      calc
        p₀ ^ 2 * ∑ i ∈ E, ν i = ∑ i ∈ E, ν i * p₀ ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ i ∈ E, ν i * ‖g i‖ ^ 2 :=
          sum_le_sum fun i hi => by
            have ⟨his, hge⟩ := mem_filter.mp hi
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₀.le hge 2) (hν i his)
        _ ≤ ∑ i ∈ s, ν i * ‖g i‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun i hi _ => mul_nonneg (hν i hi) (sq_nonneg _)
    have hexp := mul_le_mul_of_nonneg_left hνE (Real.exp_pos Fq).le
    linarith

/-! ### Section 8: Route B Lemma 3A.1 — Exact Four-Cut Ring & Pair-MI Step Identities -/

/-- Route B Lemma 3A.1 (Part 1): Exact four-cut ring identity
`I(X_{-T}, X_0; X_q, X_{q+T}) - I(X_0; X_q) = (H_{s-q-2T} - H_{s-q}) - 2 (H_{s-T} - H_s) ≤ Δ_{q+2T}`. -/
theorem routeB_lem3A1_four_cut_identity {Ys Hq Hsq Hsq2T HsT Hs Δq2T : ℝ}
    (hδT : 0 ≤ HsT - Hs) (hHsq : Hs ≤ Hsq) (hδq2T : Hsq2T - Hs ≤ Δq2T) :
    let I4 := Ys + Hq + Hsq2T - 2 * HsT
    let Iq := Ys + Hq + Hsq - 2 * Hs
    I4 - Iq = (Hsq2T - Hsq) - 2 * (HsT - Hs) ∧ I4 - Iq ≤ Δq2T := by
  intro I4 Iq
  constructor
  · simp only [I4, Iq]; ring
  · simp only [I4, Iq]; linarith

/-- Route B Lemma 3A.1 (Part 2): Exact pair-MI step identity
`I_v - I_{v+u} = J(v, u) - J(s - v - u, u) ≤ J(v, u)`. -/
theorem routeB_lem3A1_pair_mi_step {Ys Hv Hvu Hsv Hsvu Hsu Hs : ℝ}
    (hJ2 : 0 ≤ Hsvu - Hsv - Hsu + Hs) :
    let Iv := Hv + Hsv + Ys - 2 * Hs
    let Ivu := Hvu + Hsvu + Ys - 2 * Hs
    let Jvu := Hv - Hvu - Hsu + Hs
    let Jsvu := Hsvu - Hsv - Hsu + Hs
    Iv - Ivu = Jvu - Jsvu ∧ Iv - Ivu ≤ Jvu := by
  intro Iv Ivu Jvu Jsvu
  constructor
  · simp only [Iv, Ivu, Jvu, Jsvu]; ring
  · simp only [Iv, Ivu, Jvu]; linarith

/-! ### Section 9: Route B Theorem 3B — Pointwise Sub-Gaussian Truncation Lemma -/

/-- Elementary exponential bound: `t^2 ≤ 4 * exp(-2) * exp(t)` for all `t ≥ 0`. -/
theorem sq_le_four_exp_neg_two_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 ≤ 4 * Real.exp (-2) * Real.exp t := by
  have h1 : t / 2 ≤ Real.exp (t / 2 - 1) := by
    linarith [Real.add_one_le_exp (t / 2 - 1)]
  have hsq : (t / 2) ^ 2 ≤ (Real.exp (t / 2 - 1)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have hexp : (Real.exp (t / 2 - 1)) ^ 2 = Real.exp (-2) * Real.exp t := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp] at hsq
  linarith

/-- Route B Theorem 3B (Pointwise Sub-Gaussian Truncation Lemma):
for all `x ∈ ℝ`, `M ≥ 0`, and `λ > 0`,
`(|x| - M)_+^2 ≤ (8 / (e^2 * λ^2)) * exp(-λ * M) * cosh(λ * x)`. -/
theorem routeB_thm3B_subgaussian_truncation (x : ℝ) {M lam : ℝ} (hlam : 0 < lam) :
    (max (|x| - M) 0) ^ 2 ≤
      (8 / (Real.exp 2 * lam ^ 2)) * Real.exp (-lam * M) * Real.cosh (lam * x) := by
  have hcosh_ge : Real.exp (lam * |x|) ≤ 2 * Real.cosh (lam * x) := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-(lam * x))]
    · rw [abs_of_nonpos hx, mul_neg]
      linarith [Real.exp_pos (lam * x)]
  by_cases hle : |x| - M ≤ 0
  · rw [max_eq_right hle, zero_pow two_ne_zero]
    have hcosh_pos : 0 < Real.cosh (lam * x) := by
      rw [Real.cosh_eq]; positivity
    positivity
  · push_neg at hle
    rw [max_eq_left hle.le]
    have ht_nn : 0 ≤ lam * (|x| - M) := mul_nonneg hlam.le hle.le
    have hcore := sq_le_four_exp_neg_two_mul_exp ht_nn
    have hexp_split : Real.exp (lam * (|x| - M)) = Real.exp (-lam * M) * Real.exp (lam * |x|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, mul_pow] at hcore
    have hstep : lam ^ 2 * (|x| - M) ^ 2 ≤
        4 * Real.exp (-2) * Real.exp (-lam * M) * (2 * Real.cosh (lam * x)) := by
      calc
        lam ^ 2 * (|x| - M) ^ 2 ≤ 4 * Real.exp (-2) * (Real.exp (-lam * M) * Real.exp (lam * |x|)) := hcore
        _ = (4 * Real.exp (-2) * Real.exp (-lam * M)) * Real.exp (lam * |x|) := by ring
        _ ≤ (4 * Real.exp (-2) * Real.exp (-lam * M)) * (2 * Real.cosh (lam * x)) :=
          mul_le_mul_of_nonneg_left hcosh_ge (by positivity)
    have hdiv := div_le_div_of_nonneg_right hstep (sq_pos_of_pos hlam).le
    rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hlam).ne'] at hdiv
    have hrew : 4 * Real.exp (-2) * Real.exp (-lam * M) * (2 * Real.cosh (lam * x)) / lam ^ 2 =
        8 / (Real.exp 2 * lam ^ 2) * Real.exp (-lam * M) * Real.cosh (lam * x) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos 2).ne', hlam.ne']
      ring
    linarith

/-! ## Axiom Audit: Verify every declared theorem uses ONLY standard axioms -/

#print axioms hellinger_tv_equivalence
#print axioms schatten4_vs_top_singular_value
#print axioms bipartite_top_singular_alignment
#print axioms routeD_thm1B_universal_equivalence
#print axioms routeD_thm3A_i_budget_half
#print axioms routeD_thm3A_ii_fixed_K_4135
#print axioms sin_le_taylor5
#print axioms s3_geodesic_ball_volume_lower
#print axioms routeD_thm3A_iv_slab_tree_envelope
#print axioms routeD_thm3A_iv_all_N_envelope
#print axioms routeB_thm1A_single_cut_bhattacharyya
#print axioms routeB_thm1A_tensor_additivity
#print axioms eigenvalue_power_sum_sandwich
#print axioms routeB_thm1B_schatten_bridge_sandwich
#print axioms routeB_thm1C_exact_variance_identity
#print axioms routeB_thm1C_Gmu_variance_bound
#print axioms two_mul_le_exp_sub_exp_neg
#print axioms routeB_thm1D_conductance_ratio_ge_two
#print axioms routeB_thm1D_dirichlet_factor_two
#print axioms routeB_thm1D_small_step_convexity
#print axioms routeB_thm2A_signed_mark_equivalence
#print axioms routeB_lem3A1_four_cut_identity
#print axioms routeB_lem3A1_pair_mi_step
#print axioms sq_le_four_exp_neg_two_mul_exp
#print axioms routeB_thm3B_subgaussian_truncation

end MassGapSwarm.RouteF.SwarmBreakthroughs
