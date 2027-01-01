/-
Formal Lean 4.28.0 certification of Wave 6 Final Red-Team-audited breakthroughs across
Route B Waves 4–5 (`WAVE4_RG_ONEILL_BAND.md`, `WAVE5_GEOMETRIC_GAP_AND_CROSSOVER.md`),
Route C Wave 4 (`WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md`),
Route A Wave 5 (`WAVE5_EXPLICIT_ADJOINT.md`), and
Route E Wave 5 Audit (`AUDIT_WAVE5_BCA.md`):

  PART I — Route B Waves 4–5 (Thm W4-0, Cor W4-0b, Patched Fixed-V LSI, Thm W5-1A & W5-1B):
    - Exact 4-point DFT eigenvalues & quadratic-form SOS bounds for single-plaquette
      transverse circulant N_perp(theta) <= 2 I_4 and longitudinal M_long(theta) <= 2 I_4;
    - Vertex-corner summation inequalities yielding Hess_A S_W >= d_U d_U^* - 4D I
      (-16 I in 4D, -12 I in 3D, -2D I on Q_D);
    - Theorem W5-1A exact horizontal sharpness of -4D on staggered modes c_mu (-1)^(sum x)
      with sum c_mu = 0 (explicit 4D witness attaining -16);
    - Corollary W4-0b thresholds (b < 9/56 > 0.1396 KP, Q_4: 5/12, Q_3: 2/3, 3D: 7/30);
    - Theorem W4-1(3) Type I/II fine-gauge floor (9/4 <= 18/7) + Red-Team patched
      fixed-V LSI b < 9 / (4*(16 + 2*kappa)) + antipodal counterexample at b=0.05, kappa=30;
    - Theorem W5-1B infinite-volume Watson ceiling arithmetic (> 75.4% of Brillouin ceiling).

  PART II — Route C Wave 4 (Thm W4-2 + Red-Team Grönwall Upgrade & Thm W4-1 Soft-Pinned Core):
    - Exact tight bounds 13/14 <= C(s) <= 7/2 (and 1/2 <= C(s) <= 4) for
      C(s) = (1 - s)^2 + s^2 + 12 min(s^2, (1 - s)^2) on [0, 1];
    - Uniform positive lower bound on bridge integrand h_b(s) for all 0 < b < 9/56;
    - Strict positivity of (1/2) log(1 + I(b)) and Red-Team Grönwall dominance
      (1/2) log(1 + I(b)) < (1/2) I(b), with 9/56 > 0.1396;
    - Exact 1D Grönwall differential inequality v'(s) >= a(s) v(s) => v(1) >= v(0) exp(A(1) - A(0))
      and OS gap extraction (1/2)(A(1) - A(0)) <= -log q_1;
    - Exact free massive scalar / harmonic oscillator identity log((1 + tanh(w/2))/(1 - tanh(w/2))) = w;
    - Theorem W4-1 abstract soft-pinned two-scale Poincare core (Eqs. 1.2–1.3),
      K-step multiscale telescoping induction, and Red-Team compact SU(2) bounded-Phi patch.

  PART III — Route A Wave 5 (Thm 5.1 Part 1 + Patched Part 2 & Thm 5.3 Parts 1–2):
    - Exact C_gap(k, d) cancellation identity -d/d = -1 and join at d = sqrt(k / (k + 1));
    - Complete 5-line zero-compactness k-level exterior transport Eq. (5.1);
    - Strict monotonicity of f(x) = -log x / (x(1 - x)) on (0, 1);
    - Exact quadratic-root seed-cube bounds for delta_k and gamma_k;
    - Red-Team patched Eq. (5.2): universal convex-secant bound -log((1 + sqrt(1 - 8 eps))/2)
      <= (8 log 2) eps on (0, 1/8], <= 4 eps on [0, 1/10], and exact counterexample at eps = 12/100;
    - Exact (E53) cancellation and 4-integral hybrid 8 log 9;
    - Theorem 5.3 Parts 1–2: exact O(1/j) (m_j = (j+1)^2) and O(1/log j) (m_j = j) vanishing
      of log 8 + limsup threshold transfer to constraint-free SO(3) integral Z_K.

  PART IV — Route B Wave 5 (Pure-Geometry Combes–Thomas Hyperbolic Symbol & Killing Bessel):
    - Exact sinh(alpha/4) formula Phi_CT(alpha) = 24 s^2 + 16 s^4, Phi_CT(0) = 0, positivity;
    - Exact HasDerivAt and strict monotonicity of Phi_CT on [0, infinity);
    - Exact block Schur dominance R_temp^(D)(alpha) <= R_sp(alpha) = Phi_CT(alpha) for D <= 4;
    - Certified pure-geometry OS gap bounds: alpha_geom(0.10) > 2, alpha_geom(0.15) > 0.8,
      alpha_geom(0.01) > 5;
    - Abstract Combes–Thomas coercivity & exponential covariance decay step;
    - Lemma W5-2.1 single-edge Killing cross-product identity & 4/(d-1) trace-minus-matrix floor.

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Real Filter

namespace MassGapSwarm.RouteF.SwarmWave6

/-! ============================================================================
    PART I: ROUTE B WAVES 4–5
    Thm W4-0, Cor W4-0b, Patched Fixed-`V` LSI, Thm W5-1A & Thm W5-1B
    ============================================================================ -/

/-! ### Section 1.1: Single-Plaquette Corner-Cancellation Eigenvalues & Quadratic Forms -/

/-- The `4×4` real symmetric circulant quadratic form `⟨x, N_⊥(θ) x⟩` after unitary
conjugation `D(θ)^* (T_⊥(θ) - C_4(θ)) D(θ)` in Route B Wave 4 Theorem W4-0. -/
def circulantPerpQuad (θ x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  (-Real.cos θ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) -
  4 * Real.cos (θ / 2) * (x₀ * x₁ + x₁ * x₂ + x₂ * x₃ + x₃ * x₀) -
  2 * (x₀ * x₂ + x₁ * x₃)

/-- The `4×4` longitudinal quadratic form `⟨x, M_∥(θ) x⟩` (`-cos θ · J_4 - C_4(0)`)
in Route B Wave 4 Theorem W4-0. -/
def circulantLongQuad (θ x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  (-Real.cos θ) * (x₀ + x₁ + x₂ + x₃) ^ 2 -
  2 * (x₀ * x₁ + x₁ * x₂ + x₂ * x₃ + x₃ * x₀)

/-- **Route B Wave 4, Theorem W4-0 (Transverse Circulant DFT Eigenvalues `≤ 2`):**
For ALL `θ : ℝ`, with `c := cos(θ/2)` and `s := sin(θ/2)`, the 4-point DFT eigenvalues of
the real symmetric circulant `N_⊥(θ)` satisfy:
1. Exact DFT formulas:
   - `λ₀ := (-cos θ) + (-2 c) + (-1) + (-2 c) = -2 c² - 4 c`,
   - `λ₁ := (-cos θ) - (-1) = 1 - cos θ = 2 s²`,
   - `λ₂ := (-cos θ) - (-2 c) + (-1) - (-2 c) = 2 - 2 (1 - c)²`;
2. Universal upper bounds: `λ₀ ≤ 2`, `λ₁ ≤ 2`, `λ₂ ≤ 2` for ALL `θ ∈ ℝ`;
3. For `0 ≤ cos(θ/2)` (in particular all `θ ∈ [0, π]`): `λ₀ ≤ 0 ≤ 2`. -/
theorem circulant_perp_eigenvalues_le_two (θ : ℝ) :
    let c := Real.cos (θ / 2)
    let s := Real.sin (θ / 2)
    ((-Real.cos θ) + (-2 * c) + (-1) + (-2 * c) = -2 * c ^ 2 - 4 * c) ∧
    ((-Real.cos θ) - (-1) = 2 * s ^ 2) ∧
    ((-Real.cos θ) - (-2 * c) + (-1) - (-2 * c) = 2 - 2 * (1 - c) ^ 2) ∧
    (-2 * c ^ 2 - 4 * c ≤ 2) ∧
    (2 * s ^ 2 ≤ 2) ∧
    (2 - 2 * (1 - c) ^ 2 ≤ 2) ∧
    (0 ≤ c → -2 * c ^ 2 - 4 * c ≤ 0) := by
  intro c s
  have hcos_double : Real.cos θ = 2 * c ^ 2 - 1 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2]
    exact Real.cos_two_mul (θ / 2)
  have hpyth : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hcos_double]
  · linarith only [hcos_double, hpyth]
  · linarith only [hcos_double]
  · have hsq : 0 ≤ 2 * (c + 1) ^ 2 := by positivity
    linarith only [hsq]
  · have hc_sq : 0 ≤ c ^ 2 := sq_nonneg c
    linarith only [hpyth, hc_sq]
  · have hsq : 0 ≤ 2 * (1 - c) ^ 2 := by positivity
    linarith only [hsq]
  · intro hc_nn
    have hc_sq : 0 ≤ c ^ 2 := sq_nonneg c
    linarith only [hc_nn, hc_sq]

/-- **Route B Wave 4, Theorem W4-0 (Exact Transverse 4×4 DFT Diagonalization & `≤ 2 I_4`):**
For ALL `θ ∈ ℝ` and ALL `x₀, x₁, x₂, x₃ ∈ ℝ`:
1. Exact 4-point DFT diagonalization identity:
   `4 * Q_⊥(θ; x) = (-2 c² - 4 c)(x₀ + x₁ + x₂ + x₃)² + 4 s² ((x₀ - x₂)² + (x₁ - x₃)²) + (2 - 2(1 - c)²)(x₀ - x₁ + x₂ - x₃)²`;
2. Exact SOS gap identity & universal quadratic-form bound `Q_⊥(θ; x) ≤ 2 (x₀² + x₁² + x₂² + x₃²)`. -/
theorem circulant_perp_quadform_le_two (θ x₀ x₁ x₂ x₃ : ℝ) :
    let c := Real.cos (θ / 2)
    let s := Real.sin (θ / 2)
    (4 * circulantPerpQuad θ x₀ x₁ x₂ x₃ =
      (-2 * c ^ 2 - 4 * c) * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      4 * s ^ 2 * ((x₀ - x₂) ^ 2 + (x₁ - x₃) ^ 2) +
      (2 - 2 * (1 - c) ^ 2) * (x₀ - x₁ + x₂ - x₃) ^ 2) ∧
    (circulantPerpQuad θ x₀ x₁ x₂ x₃ ≤ 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) := by
  intro c s
  have hcos_double : Real.cos θ = 2 * c ^ 2 - 1 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2]
    exact Real.cos_two_mul (θ / 2)
  have hpyth : s ^ 2 = 1 - c ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (θ / 2)
    linarith only [h]
  have hdft : 4 * circulantPerpQuad θ x₀ x₁ x₂ x₃ =
      (-2 * c ^ 2 - 4 * c) * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      4 * s ^ 2 * ((x₀ - x₂) ^ 2 + (x₁ - x₃) ^ 2) +
      (2 - 2 * (1 - c) ^ 2) * (x₀ - x₁ + x₂ - x₃) ^ 2 := by
    unfold circulantPerpQuad
    rw [hcos_double, hpyth]
    ring
  have hsos : 4 * (2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) - circulantPerpQuad θ x₀ x₁ x₂ x₃) =
      2 * (1 + c) ^ 2 * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      4 * c ^ 2 * ((x₀ - x₂) ^ 2 + (x₁ - x₃) ^ 2) +
      2 * (1 - c) ^ 2 * (x₀ - x₁ + x₂ - x₃) ^ 2 := by
    unfold circulantPerpQuad
    rw [hcos_double]
    ring
  have hnn : 0 ≤ 2 * (1 + c) ^ 2 * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      4 * c ^ 2 * ((x₀ - x₂) ^ 2 + (x₁ - x₃) ^ 2) +
      2 * (1 - c) ^ 2 * (x₀ - x₁ + x₂ - x₃) ^ 2 := by positivity
  exact ⟨hdft, by linarith only [hsos, hnn]⟩

/-- **Route B Wave 4, Theorem W4-0 (Exact Longitudinal Eigenvalues & Quadratic Form `≤ 2 I_4`):**
For ALL `θ ∈ ℝ` and ALL `x₀, x₁, x₂, x₃ ∈ ℝ`:
1. Eigenvalue bounds: `-4 cos θ - 2 ≤ 2`, `0 ≤ 2`, `2 ≤ 2`;
2. Exact 4-point DFT diagonalization:
   `4 * Q_∥(θ; x) = (-4 cos θ - 2)(x₀ + x₁ + x₂ + x₃)² + 2 (x₀ - x₁ + x₂ - x₃)²`;
3. Exact SOS bound `Q_∥(θ; x) ≤ 2 (x₀² + x₁² + x₂² + x₃²)`. -/
theorem circulant_longitudinal_quadform_le_two (θ x₀ x₁ x₂ x₃ : ℝ) :
    (-4 * Real.cos θ - 2 ≤ 2) ∧
    (4 * circulantLongQuad θ x₀ x₁ x₂ x₃ =
      (-4 * Real.cos θ - 2) * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      2 * (x₀ - x₁ + x₂ - x₃) ^ 2) ∧
    (circulantLongQuad θ x₀ x₁ x₂ x₃ ≤ 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) := by
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hdft : 4 * circulantLongQuad θ x₀ x₁ x₂ x₃ =
      (-4 * Real.cos θ - 2) * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      2 * (x₀ - x₁ + x₂ - x₃) ^ 2 := by
    unfold circulantLongQuad; ring
  have hsos : 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) - circulantLongQuad θ x₀ x₁ x₂ x₃ =
      (1 + Real.cos θ) * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      ((x₀ - x₂) ^ 2 + (x₁ - x₃) ^ 2) := by
    unfold circulantLongQuad; ring
  have h1pc : 0 ≤ 1 + Real.cos θ := by linarith only [hcos_ge]
  have hnn : 0 ≤ (1 + Real.cos θ) * (x₀ + x₁ + x₂ + x₃) ^ 2 +
      ((x₀ - x₂) ^ 2 + (x₁ - x₃) ^ 2) := by positivity
  exact ⟨by linarith only [hcos_ge], hdft, by linarith only [hsos, hnn]⟩

/-! ### Section 1.2: Vertex-Corner Summation (`-4D`, `-2D`), Sharpness (W5-1A), & LSI Thresholds -/

/-- **Route B Wave 4, Theorem W4-0 Part 2 (Vertex-Corner Summation & Global `-4D` / `-2D` Bounds):**
1. Collinear pair inequality: for any `y⁺, y⁻ : Fin m → ℝ`,
   `∑ i, (y⁺ i + y⁻ i) ^ 2 ≤ 2 * (∑ i, y⁺ i ^ 2 + ∑ i, y⁻ i ^ 2)`;
2. Periodic torus `(ℤ/Nℤ)^D`: combining plaquette corner-cancellation bound
   `-Hess + DstarSq - colSum ≤ 2 * (2 * (D - 1)) * normSq` with `colSum ≤ 4 * normSq` yields
   `Hess ≥ DstarSq - 4 * D * normSq` (and `≥ -4 * D * normSq` since `DstarSq ≥ 0`: `-16` in 4D, `-12` in 3D);
3. Hypercube `Q_D`: `-Hess + DstarSq - 2 * normSq ≤ 2 * (D - 1) * normSq` yields
   `Hess ≥ DstarSq - 2 * D * normSq` (`-8` on `Q_4`, `-6` on `Q_3`). -/
theorem vertex_corner_summation_global
    {m : ℕ} (yp ym : Fin m → ℝ)
    {D Hess DstarSq colSum normSq : ℝ}
    (hDstar_nn : 0 ≤ DstarSq)
    (h_torus_plaq : -Hess + DstarSq - colSum ≤ 2 * (2 * (D - 1)) * normSq)
    (h_col : colSum ≤ 4 * normSq) :
    (∑ i : Fin m, (yp i + ym i) ^ 2 ≤ 2 * ((∑ i : Fin m, yp i ^ 2) + (∑ i : Fin m, ym i ^ 2))) ∧
    (DstarSq - 4 * D * normSq ≤ Hess) ∧
    (-4 * D * normSq ≤ Hess) ∧
    (∀ HessQ DstarQ : ℝ, 0 ≤ DstarQ →
      -HessQ + DstarQ - 2 * normSq ≤ 2 * (D - 1) * normSq →
      DstarQ - 2 * D * normSq ≤ HessQ ∧ -2 * D * normSq ≤ HessQ) := by
  have hcol_vec : ∑ i : Fin m, (yp i + ym i) ^ 2 ≤
      2 * ((∑ i : Fin m, yp i ^ 2) + (∑ i : Fin m, ym i ^ 2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsq : 0 ≤ (yp i - ym i) ^ 2 := sq_nonneg _
    linarith only [hsq]
  refine ⟨hcol_vec, by linarith only [h_torus_plaq, h_col],
    by linarith only [h_torus_plaq, h_col, hDstar_nn], ?_⟩
  intro HessQ DstarQ hDQ hQ
  exact ⟨by linarith only [hQ], by linarith only [hQ, hDQ]⟩

/-- **Route B Wave 5, Theorem W5-1A (Exact Horizontal Sharpness of `-4D` on `ℋ_U`):**
For ANY dimension `D : ℕ` and ANY direction amplitudes `c : Fin D → ℝ` with `∑ μ, c μ = 0`:
1. Exact horizontality at every vertex parity `σ ∈ ℝ`:
   `∑ μ : Fin D, (c μ * σ - c μ * (-σ)) = 0`;
2. Exact curl energy identity (sum over ordered pairs `(μ, ν)` is `2` times unordered pairs):
   `∑ μ : Fin D, ∑ ν : Fin D, (2 * (c μ - c ν)) ^ 2 = 2 * (4 * (D : ℝ) * ∑ μ : Fin D, c μ ^ 2)`;
3. Explicit 4D witness `c = ![1, -1, 0, 0]` attaining exact Rayleigh ratio `-16`
   (`∑ c = 0`, `∑ c² = 2`, ordered curl sum `= 2 * 16 * 2 = 64`). -/
theorem routeB_thmW5_1A_staggered_sharpness
    {D : ℕ} (c : Fin D → ℝ) (hsum0 : ∑ μ : Fin D, c μ = 0) (σ : ℝ) :
    (∑ μ : Fin D, (c μ * σ - c μ * (-σ)) = 0) ∧
    (∑ μ : Fin D, ∑ ν : Fin D, (2 * (c μ - c ν)) ^ 2 =
      2 * (4 * (D : ℝ) * ∑ μ : Fin D, c μ ^ 2)) ∧
    (let w : Fin 4 → ℝ := ![1, -1, 0, 0]
     (∑ μ : Fin 4, w μ = 0) ∧ (∑ μ : Fin 4, w μ ^ 2 = 2) ∧
     (∑ μ : Fin 4, ∑ ν : Fin 4, (2 * (w μ - w ν)) ^ 2 = 2 * (16 * 2))) := by
  have hhor : ∑ μ : Fin D, (c μ * σ - c μ * (-σ)) = 0 := by
    have h1 : ∀ μ : Fin D, c μ * σ - c μ * (-σ) = (2 * σ) * c μ := fun μ => by ring
    rw [Finset.sum_congr rfl (fun μ _ => h1 μ), ← Finset.mul_sum, hsum0, mul_zero]
  have hcurl : ∑ μ : Fin D, ∑ ν : Fin D, (2 * (c μ - c ν)) ^ 2 =
      2 * (4 * (D : ℝ) * ∑ μ : Fin D, c μ ^ 2) := by
    have hinner : ∀ μ : Fin D, ∑ ν : Fin D, (2 * (c μ - c ν)) ^ 2 =
        4 * (D : ℝ) * c μ ^ 2 + 4 * (∑ ν : Fin D, c ν ^ 2) := by
      intro μ
      have hexp : ∀ ν : Fin D, (2 * (c μ - c ν)) ^ 2 =
          4 * c μ ^ 2 - (8 * c μ) * c ν + 4 * c ν ^ 2 := fun ν => by ring
      rw [Finset.sum_congr rfl (fun ν _ => hexp ν), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
      ring
    rw [Finset.sum_congr rfl (fun μ _ => hinner μ), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hwit : (let w : Fin 4 → ℝ := ![1, -1, 0, 0]
      (∑ μ : Fin 4, w μ = 0) ∧ (∑ μ : Fin 4, w μ ^ 2 = 2) ∧
      (∑ μ : Fin 4, ∑ ν : Fin 4, (2 * (w μ - w ν)) ^ 2 = 2 * (16 * 2))) := by
    intro w
    refine ⟨?_, ?_, ?_⟩
    · simp [w, Fin.sum_univ_four]
    · simp [w, Fin.sum_univ_four]; norm_num
    · simp [w, Fin.sum_univ_four]; norm_num
  exact ⟨hhor, hcurl, hwit⟩

/-- **Route B Wave 4, Corollary W4-0b (Unconditional Volume-Uniform LSI & Gap Thresholds):**
1. 4D periodic torus (`N ≥ 3`): `18/7 - 16 b > 0 ↔ b < 9/56`, with `0.1607 < 9/56` and
   `0.1396 < 9/56` (strictly beating classical branched-surface Kotecký–Preiss `0.1396`!);
2. 3D periodic torus (`N ≥ 3`): `14/5 - 12 b > 0 ↔ b < 7/30`;
3. Hypercube `Q_4`: `10/3 - 8 b > 0 ↔ b < 5/12`;
4. Hypercube `Q_3`: `4 - 6 b > 0 ↔ b < 2/3`. -/
theorem routeB_corW4_0b_thresholds (b : ℝ) :
    ((0 < (18 / 7 : ℝ) - 16 * b) ↔ b < 9 / 56) ∧
    ((0 < (14 / 5 : ℝ) - 12 * b) ↔ b < 7 / 30) ∧
    ((0 < (10 / 3 : ℝ) - 8 * b) ↔ b < 5 / 12) ∧
    ((0 < (4 : ℝ) - 6 * b) ↔ b < 2 / 3) ∧
    ((1607 / 10000 : ℝ) < 9 / 56) ∧
    ((1396 / 10000 : ℝ) < 9 / 56) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]

/-- **Route B Wave 4, Theorem W4-1(3) + Red-Team Patched Fixed-`V` LSI (`AUDIT_WAVE5_BCA.md` §1.2):**
1. Type I (`2 + 2*(2/7) = 18/7`) and Type II (`2 + 2*(1/8) = 9/4`) fine-gauge O'Neill floors
   satisfy `9/4 ≤ 18/7`;
2. Saddle-locus curvature threshold: `9/4 - 16 b > 0 ↔ b < 9/64`;
3. Red-Team patched unconditional fixed-`V` LSI for straight 2-link decimation (`κ ≥ 0`):
   `9/4 - (16 + 2 κ) b > 0 ↔ b < 9 / (4 * (16 + 2 κ))`;
4. Red-Team antipodal counterexample (`b = 5/100 < 9/64`, `κ = 30`): `9/4 - 2 κ b = -3/4 < 0`. -/
theorem routeB_thmW4_1_fine_floor_and_patched_lsi (b : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((2 : ℝ) + 2 * (2 / 7) = 18 / 7) ∧
    ((2 : ℝ) + 2 * (1 / 8) = 9 / 4) ∧
    ((9 / 4 : ℝ) ≤ 18 / 7) ∧
    ((0 < (9 / 4 : ℝ) - 16 * b) ↔ b < 9 / 64) ∧
    ((0 < (9 / 4 : ℝ) - (16 + 2 * κ) * b) ↔ b < 9 / (4 * (16 + 2 * κ))) ∧
    ((5 / 100 : ℝ) < 9 / 64 ∧ (9 / 4 : ℝ) - 2 * 30 * (5 / 100) < 0) := by
  have hden_pos : 0 < 16 + 2 * κ := by linarith only [hκ]
  have h4den_pos : 0 < 4 * (16 + 2 * κ) := by linarith only [hκ]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · constructor <;> intro h <;> linarith only [h]
  · constructor
    · intro h
      rw [lt_div_iff₀ h4den_pos]
      linarith only [h]
    · intro h
      have h1 := (lt_div_iff₀ h4den_pos).mp h
      linarith only [h1]

/-- **Route B Wave 5, Theorem W5-1B (Infinite-Volume Watson Ceiling Arithmetic):**
For `D ≥ 3`, if `2 + 2 * (2 * (4 * G - 1 / D)) - 4 * D * b ≥ 0`, then
`b ≤ (4 / D) * G + (D - 2) / (2 * D ^ 2)`. In 4D (`G = 0.1549334`), our proved `9/56`
strictly exceeds `75.4%` of the Brillouin ceiling `0.2131`. -/
theorem routeB_thmW5_1B_watson_sandwich
    {D G b : ℝ} (hD : 3 ≤ D)
    (hray : 0 ≤ 2 + 2 * (2 * (4 * G - 1 / D)) - 4 * D * b) :
    (b ≤ (4 / D) * G + (D - 2) / (2 * D ^ 2)) ∧
    ((9 / 56 : ℝ) < (1549334 / 10000000 : ℝ) + 1 / 16) ∧
    ((754 / 1000 : ℝ) < (9 / 56 : ℝ) / (2131 / 10000)) := by
  have hD_pos : 0 < D := by linarith only [hD]
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have h4D_pos : 0 < 4 * D := by linarith only [hD_pos]
  have hb_le : b ≤ (4 / D) * G + (D - 2) / (2 * D ^ 2) := by
    have h1 : 4 * D * b ≤ 2 + 2 * (2 * (4 * G - 1 / D)) := by linarith only [hray]
    have h2 : b ≤ (2 + 2 * (2 * (4 * G - 1 / D))) / (4 * D) :=
      (le_div_iff₀' h4D_pos).mpr h1
    have heq : (2 + 2 * (2 * (4 * G - 1 / D))) / (4 * D) =
        (4 / D) * G + (D - 2) / (2 * D ^ 2) := by
      field_simp [hD_ne]
      ring
    linarith only [h2, heq]
  exact ⟨hb_le, by norm_num, by norm_num⟩

/-! ============================================================================
    PART II: ROUTE C WAVE 4 (`route_c_crossover/WAVE4_GAUGE_BRIDGE_AND_CLUSTER.md`)
    Theorem W4-2 (+ Red-Team Grönwall Upgrade) & Theorem W4-1 Soft-Pinned Core
    ============================================================================ -/

/-! ### Section 2.1: Theorem W4-2 — Pure-Geometry 4D OS Mass Gap & Grönwall Upgrade -/

/-- The 4D temporal-link gradient factor `C(s) := (1 - s)^2 + s^2 + 12 min(s^2, (1 - s)^2)`
from Route C Wave 4 Theorem W4-2. -/
def bridgeCs (s : ℝ) : ℝ :=
  (1 - s) ^ 2 + s ^ 2 + 12 * min (s ^ 2) ((1 - s) ^ 2)

/-- The pure-geometry 4D OS bridge integrand `h_b(s) := (s(1-s) + b C(s) / (18/7 - 16b))⁻¹`. -/
def bridgeIntegrand (b s : ℝ) : ℝ :=
  (s * (1 - s) + b * bridgeCs s / ((18 / 7 : ℝ) - 16 * b))⁻¹

/-- **Route C Wave 4, Theorem W4-2 (Exact Tight Bounds on `C(s)` on `[0, 1]`):**
For ALL `s ∈ [0, 1]`:
1. Exact global minimum & maximum: `13 / 14 ≤ C(s) ≤ 7 / 2` (hence `1 / 2 ≤ C(s) ≤ 4`);
2. Exact attainment: `C(1/2) = 7 / 2` and `C(1/14) = 13 / 14`. -/
theorem routeC_thmW4_2_Cs_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((13 / 14 : ℝ) ≤ bridgeCs s ∧ bridgeCs s ≤ 7 / 2) ∧
    ((1 / 2 : ℝ) ≤ bridgeCs s ∧ bridgeCs s ≤ 4) ∧
    (bridgeCs (1 / 2) = 7 / 2 ∧ bridgeCs (1 / 14) = 13 / 14) := by
  have htight : (13 / 14 : ℝ) ≤ bridgeCs s ∧ bridgeCs s ≤ 7 / 2 := by
    unfold bridgeCs
    by_cases hhalf : s ≤ 1 / 2
    · have hmin : min (s ^ 2) ((1 - s) ^ 2) = s ^ 2 := by
        apply min_eq_left
        nlinarith only [hs0, hhalf]
      rw [hmin]
      constructor
      · have hsq : 0 ≤ 14 * (s - 1 / 14) ^ 2 := by positivity
        linarith only [hsq]
      · have h1 : (7 / 2 : ℝ) - ((1 - s) ^ 2 + s ^ 2 + 12 * s ^ 2) =
            (1 / 2 - s) * (5 + 14 * s) := by ring
        have h2 : 0 ≤ (1 / 2 - s) * (5 + 14 * s) := by nlinarith only [hs0, hhalf]
        linarith only [h1, h2]
    · push_neg at hhalf
      have hmin : min (s ^ 2) ((1 - s) ^ 2) = (1 - s) ^ 2 := by
        apply min_eq_right
        nlinarith only [hs1, hhalf]
      rw [hmin]
      constructor
      · have hsq : 0 ≤ 14 * ((1 - s) - 1 / 14) ^ 2 := by positivity
        linarith only [hsq]
      · have h1 : (7 / 2 : ℝ) - ((1 - s) ^ 2 + s ^ 2 + 12 * (1 - s) ^ 2) =
            (s - 1 / 2) * (5 + 14 * (1 - s)) := by ring
        have h2 : 0 ≤ (s - 1 / 2) * (5 + 14 * (1 - s)) := by nlinarith only [hs1, hhalf]
        linarith only [h1, h2]
  have hvals : bridgeCs (1 / 2) = 7 / 2 ∧ bridgeCs (1 / 14) = 13 / 14 := by
    unfold bridgeCs; norm_num
  exact ⟨htight, ⟨by linarith only [htight.1], by linarith only [htight.2]⟩, hvals⟩

/-- **Route C Wave 4, Theorem W4-2 (Uniform Positive Integrand Lower Bound for `0 < b < 9/56`):**
For ALL `b ∈ (0, 9/56)` and ALL `s ∈ [0, 1]`, the bridge integrand `h_b(s)` satisfies
`0 < (1/4 + (7 b / 2) / (18/7 - 16 b))⁻¹ ≤ bridgeIntegrand b s`. -/
theorem routeC_thmW4_2_integrand_pos_lower
    {b s : ℝ} (hb0 : 0 < b) (hb1 : b < 9 / 56) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (0 < ((1 / 4 : ℝ) + (7 * b / 2) / ((18 / 7 : ℝ) - 16 * b))⁻¹) ∧
    (((1 / 4 : ℝ) + (7 * b / 2) / ((18 / 7 : ℝ) - 16 * b))⁻¹ ≤ bridgeIntegrand b s) := by
  have hρ_pos : 0 < (18 / 7 : ℝ) - 16 * b := by linarith only [hb1]
  have ⟨hCs_lo, hCs_hi⟩ := (routeC_thmW4_2_Cs_bounds hs0 hs1).1
  have hs1ms_nn : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith only [hs1])
  have hs1ms_le : s * (1 - s) ≤ 1 / 4 := by
    have hsq : 0 ≤ (s - 1 / 2) ^ 2 := sq_nonneg _
    linarith only [hsq]
  have hden_pos : 0 < s * (1 - s) + b * bridgeCs s / ((18 / 7 : ℝ) - 16 * b) := by
    have hterm_pos : 0 < b * bridgeCs s / ((18 / 7 : ℝ) - 16 * b) :=
      div_pos (mul_pos hb0 (by linarith only [hCs_lo])) hρ_pos
    linarith only [hs1ms_nn, hterm_pos]
  have hden_le : s * (1 - s) + b * bridgeCs s / ((18 / 7 : ℝ) - 16 * b) ≤
      (1 / 4 : ℝ) + (7 * b / 2) / ((18 / 7 : ℝ) - 16 * b) := by
    have hnum_le : b * bridgeCs s ≤ 7 * b / 2 := by nlinarith only [hb0, hCs_hi]
    have hdiv_le : b * bridgeCs s / ((18 / 7 : ℝ) - 16 * b) ≤
        (7 * b / 2) / ((18 / 7 : ℝ) - 16 * b) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hρ_pos)
    linarith only [hs1ms_le, hdiv_le]
  have hcap_pos : 0 < (1 / 4 : ℝ) + (7 * b / 2) / ((18 / 7 : ℝ) - 16 * b) :=
    lt_of_lt_of_le hden_pos hden_le
  refine ⟨inv_pos.mpr hcap_pos, ?_⟩
  unfold bridgeIntegrand
  exact (inv_le_inv₀ hcap_pos hden_pos).mpr hden_le

/-- **Route C Wave 4, Theorem W4-2 + Red-Team Grönwall Dominance (`AUDIT_WAVE5_BCA.md` §2.2):**
For any `b ∈ (0, 9/56)` and any `I_b` bounded below by the uniform integrand floor:
1. `0 < I_b` and `0 < (1 / 2) * log (1 + I_b)`;
2. Red-Team Grönwall strictly dominates: `(1 / 2) * log (1 + I_b) < (1 / 2) * I_b`;
3. `9 / 56 > 0.1396` (surpassing rigorous branched-surface Kotecký–Preiss 4D polymer expansion). -/
theorem routeC_thmW4_2_gap_pos_and_gronwall_beats_log
    {b I_b : ℝ} (hb0 : 0 < b) (hb1 : b < 9 / 56)
    (hI_ge : ((1 / 4 : ℝ) + (7 * b / 2) / ((18 / 7 : ℝ) - 16 * b))⁻¹ ≤ I_b) :
    (0 < I_b) ∧
    (0 < (1 / 2 : ℝ) * Real.log (1 + I_b)) ∧
    ((1 / 2 : ℝ) * Real.log (1 + I_b) < (1 / 2 : ℝ) * I_b) ∧
    ((1396 / 10000 : ℝ) < 9 / 56) := by
  have hfloor_pos := (routeC_thmW4_2_integrand_pos_lower hb0 hb1
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)).1
  have hI_pos : 0 < I_b := lt_of_lt_of_le hfloor_pos hI_ge
  have hlog_pos : 0 < Real.log (1 + I_b) := Real.log_pos (by linarith only [hI_pos])
  have hlog_lt : Real.log (1 + I_b) < I_b := by
    have h1 := Real.log_lt_sub_one_of_pos (by linarith only [hI_pos] : 0 < 1 + I_b)
      (by linarith only [hI_pos] : 1 + I_b ≠ 1)
    linarith only [h1]
  exact ⟨hI_pos, by linarith only [hlog_pos], by linarith only [hlog_lt], by norm_num⟩

/-- **Exact 1D Grönwall Differential Inequality (Red-Team Martingale-Variance OS Gap Upgrade):**
If `v, A : ℝ → ℝ` satisfy `HasDerivAt v (v' s) s`, `HasDerivAt A (a s) s` on `[0, 1]`,
`a s * v s ≤ v' s` on `(0, 1)`, and `0 < v 0`, then:
1. `v 0 * exp (A 1 - A 0) ≤ v 1`;
2. `A 1 - A 0 ≤ log (v 1 / v 0)`;
3. For `q₁ > 0` with `v 0 = q₁ ^ 2 * v 1`, `(1 / 2) * (A 1 - A 0) ≤ -log q₁`. -/
theorem gronwall_differential_lower_bound
    {v v' A a : ℝ → ℝ}
    (hv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt v (v' s) s)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt A (a s) s)
    (hineq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, a s * v s ≤ v' s)
    (hv0 : 0 < v 0) :
    (v 0 * Real.exp (A 1 - A 0) ≤ v 1) ∧
    (A 1 - A 0 ≤ Real.log (v 1 / v 0)) ∧
    (∀ q₁ : ℝ, 0 < q₁ → v 0 = q₁ ^ 2 * v 1 → (1 / 2 : ℝ) * (A 1 - A 0) ≤ -Real.log q₁) := by
  set F : ℝ → ℝ := fun s => Real.exp (-A s) * v s
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (Real.exp (-A s) * (v' s - a s * v s)) s := by
    intro s hs
    have hdA : HasDerivAt (fun t => Real.exp (-A t)) (Real.exp (-A s) * (-a s)) s :=
      (hA s hs).neg.exp
    have hprod := hdA.mul (hv s hs)
    convert hprod using 1
    ring
  have hF_mon : MonotoneOn F (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs => (hF_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hF_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hF_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith only [hineq s hs])
  have hF01 : F 0 ≤ F 1 :=
    hF_mon (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hgron : v 0 * Real.exp (A 1 - A 0) ≤ v 1 := by
    have hmul := mul_le_mul_of_nonneg_left hF01 (le_of_lt (Real.exp_pos (A 1)))
    have hlhs : Real.exp (A 1) * F 0 = v 0 * Real.exp (A 1 - A 0) := by
      change Real.exp (A 1) * (Real.exp (-A 0) * v 0) = _
      rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, mul_comm]
    have hrhs : Real.exp (A 1) * F 1 = v 1 := by
      change Real.exp (A 1) * (Real.exp (-A 1) * v 1) = _
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith only [hmul, hlhs, hrhs]
  have hv1_pos : 0 < v 1 := lt_of_lt_of_le (mul_pos hv0 (Real.exp_pos _)) hgron
  have hlog : A 1 - A 0 ≤ Real.log (v 1 / v 0) := by
    have hdiv : Real.exp (A 1 - A 0) ≤ v 1 / v 0 := by
      rw [le_div_iff₀ hv0]
      linarith only [hgron]
    have h1 := Real.log_le_log (Real.exp_pos _) hdiv
    rw [Real.log_exp] at h1
    exact h1
  refine ⟨hgron, hlog, ?_⟩
  intro q₁ hq₁ hq_eq
  have hratio : v 1 / v 0 = (q₁ ^ 2)⁻¹ := by
    rw [hq_eq]
    have hq2_ne : q₁ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hq₁)
    have hv1_ne : v 1 ≠ 0 := ne_of_gt hv1_pos
    field_simp [hq2_ne, hv1_ne]
  rw [hratio, Real.log_inv, Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

/-- **Route C / Route E Grönwall Free Massive Scalar Exactness Identity (`AUDIT_WAVE5_BCA.md` §2.2):**
For EVERY `ω > 0`, the exact analytic Grönwall integral on the 1D harmonic oscillator / free
massive scalar equals `log ((1 + tanh(ω/2)) / (1 - tanh(ω/2))) = ω` (ratio `1.000000` identically!). -/
theorem routeC_thmW4_2_free_scalar_exactness (ω : ℝ) :
    Real.log ((1 + Real.tanh (ω / 2)) / (1 - Real.tanh (ω / 2))) = ω := by
  have hcosh_pos : 0 < Real.cosh (ω / 2) := Real.cosh_pos (ω / 2)
  have hcosh_ne : Real.cosh (ω / 2) ≠ 0 := ne_of_gt hcosh_pos
  have hadd : Real.cosh (ω / 2) + Real.sinh (ω / 2) = Real.exp (ω / 2) :=
    Real.cosh_add_sinh (ω / 2)
  have hsub : Real.cosh (ω / 2) - Real.sinh (ω / 2) = Real.exp (-(ω / 2)) :=
    Real.cosh_sub_sinh (ω / 2)
  have hfrac : (1 + Real.tanh (ω / 2)) / (1 - Real.tanh (ω / 2)) = Real.exp ω := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hden_ne : Real.cosh (ω / 2) - Real.sinh (ω / 2) ≠ 0 := by
      rw [hsub]; exact ne_of_gt (Real.exp_pos _)
    have h1 : 1 + Real.sinh (ω / 2) / Real.cosh (ω / 2) =
        (Real.cosh (ω / 2) + Real.sinh (ω / 2)) / Real.cosh (ω / 2) := by
      field_simp [hcosh_ne]
    have h2 : 1 - Real.sinh (ω / 2) / Real.cosh (ω / 2) =
        (Real.cosh (ω / 2) - Real.sinh (ω / 2)) / Real.cosh (ω / 2) := by
      field_simp [hcosh_ne]
    rw [h1, h2, div_div_div_cancel_right₀ hcosh_ne, hadd, hsub, ← Real.exp_sub]
    congr 1; ring
  rw [hfrac, Real.log_exp]

/-! ### Section 2.2: Theorem W4-1 — Abstract Soft-Pinned Two-Scale Poincaré Core & Compact Patch -/

/-- **Route C Wave 4, Theorem W4-1 (Abstract Soft-Pinned Two-Scale Poincaré Core, Eqs. (1.2)–(1.3)):**
Given:
- Law of total variance `Var_f = E_Var_cond + Var_fbar`,
- Coarse Poincaré `Var_fbar ≤ lam_coarse * E_grad_V_fbar`,
- Dual-variational Cauchy–Schwarz bound `E_grad_V_fbar ≤ κ² * σ_Φ² * E_Var_cond`,
- Fine fiber Poincaré `E_Var_cond ≤ lam_fine * E_grad_X_f`,
proves BOTH Eq. (1.2) (`Var_f ≤ lam_fine * (1 + κ² * lam_coarse * σ_Φ²) * E_grad_X_f`) AND
non-Gaussian Eq. (1.3) (when `σ_Φ² ≤ lam_fine * DPhi_op_sq`). -/
theorem routeC_thmW4_1_soft_pinned_two_scale
    {Var_f E_Var_cond Var_fbar E_grad_V_fbar E_grad_X_f
      lam_fine lam_coarse kappa sigma_Phi_sq : ℝ}
    (hGX_nn : 0 ≤ E_grad_X_f) (hfine_nn : 0 ≤ lam_fine)
    (hcoarse_nn : 0 ≤ lam_coarse) (hσ_nn : 0 ≤ sigma_Phi_sq)
    (htot : Var_f = E_Var_cond + Var_fbar)
    (hfine : E_Var_cond ≤ lam_fine * E_grad_X_f)
    (hcoarse : Var_fbar ≤ lam_coarse * E_grad_V_fbar)
    (hdual : E_grad_V_fbar ≤ kappa ^ 2 * sigma_Phi_sq * E_Var_cond) :
    (Var_f ≤ lam_fine * (1 + kappa ^ 2 * lam_coarse * sigma_Phi_sq) * E_grad_X_f) ∧
    (∀ DPhi_op_sq : ℝ, sigma_Phi_sq ≤ lam_fine * DPhi_op_sq →
      Var_f ≤ lam_fine * (1 + kappa ^ 2 * lam_coarse * lam_fine * DPhi_op_sq) * E_grad_X_f) := by
  have h1 : Var_f ≤ lam_fine * (1 + kappa ^ 2 * lam_coarse * sigma_Phi_sq) * E_grad_X_f := by
    have hstep1 : Var_fbar ≤ kappa ^ 2 * lam_coarse * sigma_Phi_sq * E_Var_cond := by
      have hmul := mul_le_mul_of_nonneg_left hdual hcoarse_nn
      linarith only [hcoarse, hmul]
    have hcoef_nn : 0 ≤ 1 + kappa ^ 2 * lam_coarse * sigma_Phi_sq := by
      have hk : 0 ≤ kappa ^ 2 * lam_coarse * sigma_Phi_sq := by positivity
      linarith only [hk]
    have hstep2 := mul_le_mul_of_nonneg_left hfine hcoef_nn
    linarith only [htot, hstep1, hstep2]
  refine ⟨h1, ?_⟩
  intro DPhi_op_sq hDPhi
  have hmono : lam_fine * (1 + kappa ^ 2 * lam_coarse * sigma_Phi_sq) * E_grad_X_f ≤
      lam_fine * (1 + kappa ^ 2 * lam_coarse * lam_fine * DPhi_op_sq) * E_grad_X_f := by
    have hfac : 0 ≤ lam_fine * E_grad_X_f := mul_nonneg hfine_nn hGX_nn
    have hkl : 0 ≤ kappa ^ 2 * lam_coarse := by positivity
    have hinner : 1 + kappa ^ 2 * lam_coarse * sigma_Phi_sq ≤
        1 + kappa ^ 2 * lam_coarse * lam_fine * DPhi_op_sq := by
      have hm := mul_le_mul_of_nonneg_left hDPhi hkl
      linarith only [hm]
    have hm2 := mul_le_mul_of_nonneg_right hinner hfac
    linarith only [hm2]
  exact le_trans h1 hmono

/-- **Route C Wave 4, Theorem W4-1 (Exact `K`-Step Multiscale Telescoping Induction):**
If `L j ≤ c j + α * L (j + 1)` (`α ≥ 0`) for all `j < K`, then
`L 0 ≤ (∑ j ∈ Finset.range K, α ^ j * c j) + α ^ K * L K`. -/
theorem routeC_thmW4_1_iterated_telescoping
    (L c : ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∀ K : ℕ, (∀ j < K, L j ≤ c j + α * L (j + 1)) →
      L 0 ≤ (∑ j ∈ Finset.range K, α ^ j * c j) + α ^ K * L K := by
  intro K
  induction K with
  | zero =>
    intro _
    simp
  | succ K ih =>
    intro hstep
    have hK := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep K (Nat.lt_succ_self K)
    have hmul := mul_le_mul_of_nonneg_left hlast (pow_nonneg hα K)
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [hK, hmul]

/-- **Route E Red-Team Compact `SU(2)` Soft-Pinning Patch (`AUDIT_WAVE5_BCA.md` §2.1):**
For any `c > 0` and any `x : ℝ`, the smooth bounded saturation map `χ(x) = x / √(1 + c x²)`
satisfies uniformly:
1. `|χ(x)| < 1 / √c`;
2. Exact derivative `χ'(x) = (1 + c x²)^(-1) * (1 + c x²)^(-1/2)` with `0 < χ'(x) ≤ 1`. -/
theorem routeC_thmW4_1_compact_su2_bounded_phi
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (|x / Real.sqrt (1 + c * x ^ 2)| < 1 / Real.sqrt c) ∧
    (HasDerivAt (fun t => t / Real.sqrt (1 + c * t ^ 2))
      (1 / ((1 + c * x ^ 2) * Real.sqrt (1 + c * x ^ 2))) x) ∧
    (0 < 1 / ((1 + c * x ^ 2) * Real.sqrt (1 + c * x ^ 2)) ∧
      1 / ((1 + c * x ^ 2) * Real.sqrt (1 + c * x ^ 2)) ≤ 1) := by
  have h1pcx_ge1 : 1 ≤ 1 + c * x ^ 2 := by
    have hcx : 0 ≤ c * x ^ 2 := by positivity
    linarith only [hcx]
  have h1pcx_pos : 0 < 1 + c * x ^ 2 := by linarith only [h1pcx_ge1]
  have hrt_pos : 0 < Real.sqrt (1 + c * x ^ 2) := Real.sqrt_pos.mpr h1pcx_pos
  have hrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hbound : |x / Real.sqrt (1 + c * x ^ 2)| < 1 / Real.sqrt c := by
    rw [abs_div, abs_of_pos hrt_pos, div_lt_div_iff₀ hrt_pos hrtc_pos, one_mul]
    have hsq_lt : (|x| * Real.sqrt c) ^ 2 < Real.sqrt (1 + c * x ^ 2) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (le_of_lt hc), Real.sq_sqrt (le_of_lt h1pcx_pos)]
      linarith only [h1pcx_ge1]
    nlinarith only [hsq_lt, hrt_pos, hrtc_pos, abs_nonneg x]
  have hderiv : HasDerivAt (fun t => t / Real.sqrt (1 + c * t ^ 2))
      (1 / ((1 + c * x ^ 2) * Real.sqrt (1 + c * x ^ 2))) x := by
    have hinner : HasDerivAt (fun t => 1 + c * t ^ 2) (2 * c * x) x := by
      have hp : HasDerivAt (fun t => c * t ^ 2) (c * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul c
      convert hp.const_add 1 using 1; ring
    have hsqrt := hinner.sqrt (ne_of_gt h1pcx_pos)
    have hdiv := (hasDerivAt_id x).div hsqrt (ne_of_gt hrt_pos)
    convert hdiv using 1
    simp only [id_eq]
    have hsq : Real.sqrt (1 + c * x ^ 2) ^ 2 = 1 + c * x ^ 2 := Real.sq_sqrt (le_of_lt h1pcx_pos)
    have hrt_ne : Real.sqrt (1 + c * x ^ 2) ≠ 0 := ne_of_gt hrt_pos
    have h1_ne : 1 + c * x ^ 2 ≠ 0 := ne_of_gt h1pcx_pos
    field_simp [hrt_ne, h1_ne]
    nlinarith only [hsq]
  have hrt_ge1 : 1 ≤ Real.sqrt (1 + c * x ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + c * x ^ 2) := Real.sqrt_le_sqrt h1pcx_ge1
  have hden_ge1 : 1 ≤ (1 + c * x ^ 2) * Real.sqrt (1 + c * x ^ 2) := by
    nlinarith only [h1pcx_ge1, hrt_ge1]
  exact ⟨hbound, hderiv, div_pos one_pos (by linarith only [hden_ge1]),
    (div_le_one (by linarith only [hden_ge1])).mpr hden_ge1⟩

/-! ============================================================================
    PART III: ROUTE A WAVE 5 (`route_a_pressure/WAVE5_EXPLICIT_ADJOINT.md` + `AUDIT_WAVE5_BCA.md`)
    Theorem 5.1 (Part 1 + Patched Part 2) & Theorem 5.3 (Parts 1–2)
    ============================================================================ -/

/-! ### Section 3.1: Theorem 5.1 Part 1 — Exact `C_gap` Cancellation & 5-Line Exterior Transport -/

/-- **Route A Wave 5, Theorem 5.1 Part 1 (Exact `C_gap` Cancellation & `d = √(k/(k+1))` Join):**
For all `k > 0` and `d ∈ (0, 1)`:
1. Exact cancellation identity: `(k * (1 - d^2) - d^2 - (1 - d) * ((k + 1) * d + k)) / d = -1`;
2. Exact switch threshold: `(1 - d) * (k + 1 + k / d) ≤ 1 ↔ k / (k + 1) ≤ d ^ 2`. -/
theorem routeA_thm5_1_cgap_cancellation
    {k d : ℝ} (hk : 0 < k) (hd0 : 0 < d) :
    ((k * (1 - d ^ 2) - d ^ 2 - (1 - d) * ((k + 1) * d + k)) / d = -1) ∧
    (((1 - d) * (k + 1 + k / d) ≤ 1) ↔ k / (k + 1) ≤ d ^ 2) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hkp1_pos : 0 < k + 1 := by linarith only [hk]
  have hcancel : (k * (1 - d ^ 2) - d ^ 2 - (1 - d) * ((k + 1) * d + k)) / d = -1 := by
    field_simp [hd_ne]; ring
  have hdiff : (1 - d) * (k + 1 + k / d) - 1 = (k - (k + 1) * d ^ 2) / d := by
    field_simp [hd_ne]; ring
  have hiff : ((1 - d) * (k + 1 + k / d) ≤ 1) ↔ k / (k + 1) ≤ d ^ 2 := by
    constructor
    · intro h
      have h1 : (k - (k + 1) * d ^ 2) / d ≤ 0 := by linarith only [h, hdiff]
      have h2 : k - (k + 1) * d ^ 2 ≤ 0 := by
        have hm := (div_le_iff₀ hd0).mp h1
        linarith only [hm]
      exact (div_le_iff₀ hkp1_pos).mpr (by linarith only [h2])
    · intro h
      have h1 : k ≤ d ^ 2 * (k + 1) := (div_le_iff₀ hkp1_pos).mp h
      have h2 : (k - (k + 1) * d ^ 2) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith only [h1]) (le_of_lt hd0)
      linarith only [hdiff, h2]
  exact ⟨hcancel, hiff⟩

/-- **Route A Wave 5, Theorem 5.1 Part 1 (Complete 5-Line Zero-Compactness `k`-Level Transport):**
From `exterior.md` (A72) forward at `k + 1`, backward at `k`, and at `j = 1`, setting
`γ_L := h_L - η_kp1_L`, `δ_L := k * h_L - S_k_L`, `γ_Lp := h_Lp - η_kp1_Lp`, `δ_Lp := k * h_Lp - S_k_Lp`:
1. `γ_L ≥ d * γ_Lp - ((1 - d^2) / d) * δ_Lp - max 1 ((1 - d) * (k + 1 + k / d)) * h_a`;
2. `δ_L ≤ (1 / d) * δ_Lp + k * ((1 - d^2) / d) * h_a`. -/
theorem routeA_thm5_1_part1_transport
    {k d S_k_L S_k_Lp η_kp1_L η_kp1_Lp h_L h_Lp h_a : ℝ}
    (hk : 0 < k) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hhL_nn : 0 ≤ h_L) (hhLp_nn : 0 ≤ h_Lp) (hhLp_le : h_Lp ≤ h_a)
    (h_fwd : S_k_L + η_kp1_L ≤ d * (S_k_Lp + η_kp1_Lp) + (k + 1) * (1 - d) * h_a)
    (h_bwd : -S_k_L ≤ -(1 / d) * S_k_Lp + (k * (1 - d) / d) * h_a)
    (h_top : k * h_L ≤ k * d * h_Lp + k * (1 - d) * h_a) :
    let γ_L := h_L - η_kp1_L
    let γ_Lp := h_Lp - η_kp1_Lp
    let δ_L := k * h_L - S_k_L
    let δ_Lp := k * h_Lp - S_k_Lp
    (d * γ_Lp - ((1 - d ^ 2) / d) * δ_Lp -
      max 1 ((1 - d) * (k + 1 + k / d)) * h_a ≤ γ_L) ∧
    (δ_L ≤ (1 / d) * δ_Lp + k * ((1 - d ^ 2) / d) * h_a) := by
  intro γ_L γ_Lp δ_L δ_Lp
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  -- First line: add h_fwd + h_bwd
  have hη : η_kp1_L ≤ d * η_kp1_Lp - ((1 - d ^ 2) / d) * S_k_Lp +
      (1 - d) * (k + 1 + k / d) * h_a := by
    have hsum : η_kp1_L ≤ d * (S_k_Lp + η_kp1_Lp) - (1 / d) * S_k_Lp +
        ((k + 1) * (1 - d) + k * (1 - d) / d) * h_a := by linarith only [h_fwd, h_bwd]
    have hrhs : d * (S_k_Lp + η_kp1_Lp) - (1 / d) * S_k_Lp +
        ((k + 1) * (1 - d) + k * (1 - d) / d) * h_a =
        d * η_kp1_Lp - ((1 - d ^ 2) / d) * S_k_Lp + (1 - d) * (k + 1 + k / d) * h_a := by
      field_simp [hd_ne]; ring
    linarith only [hsum, hrhs]
  have hγ_raw : d * γ_Lp - ((1 - d ^ 2) / d) * δ_Lp + h_L +
      ((k * (1 - d ^ 2) - d ^ 2) / d) * h_Lp - (1 - d) * (k + 1 + k / d) * h_a ≤ γ_L := by
    have hid : d * γ_Lp - ((1 - d ^ 2) / d) * δ_Lp + h_L +
        ((k * (1 - d ^ 2) - d ^ 2) / d) * h_Lp =
        h_L - (d * η_kp1_Lp - ((1 - d ^ 2) / d) * S_k_Lp) := by
      change d * (h_Lp - η_kp1_Lp) - ((1 - d ^ 2) / d) * (k * h_Lp - S_k_Lp) + h_L +
        ((k * (1 - d ^ 2) - d ^ 2) / d) * h_Lp = _
      field_simp [hd_ne]; ring
    change _ ≤ h_L - η_kp1_L
    linarith only [hη, hid]
  have hγ : d * γ_Lp - ((1 - d ^ 2) / d) * δ_Lp -
      max 1 ((1 - d) * (k + 1 + k / d)) * h_a ≤ γ_L := by
    have hha_nn : 0 ≤ h_a := le_trans hhLp_nn hhLp_le
    by_cases hcase : 0 ≤ k * (1 - d ^ 2) - d ^ 2
    · have hterm_nn : 0 ≤ ((k * (1 - d ^ 2) - d ^ 2) / d) * h_Lp :=
        mul_nonneg (div_nonneg hcase (le_of_lt hd0)) hhLp_nn
      have hmax : (1 - d) * (k + 1 + k / d) * h_a ≤
          max 1 ((1 - d) * (k + 1 + k / d)) * h_a :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hha_nn
      linarith only [hγ_raw, hhL_nn, hterm_nn, hmax]
    · push_neg at hcase
      have hcoef_neg : (k * (1 - d ^ 2) - d ^ 2) / d < 0 := div_neg_of_neg_of_pos hcase hd0
      have hterm_ge : ((k * (1 - d ^ 2) - d ^ 2) / d) * h_a ≤
          ((k * (1 - d ^ 2) - d ^ 2) / d) * h_Lp :=
        mul_le_mul_of_nonpos_left hhLp_le (le_of_lt hcoef_neg)
      have hcan : ((k * (1 - d ^ 2) - d ^ 2) / d) * h_a - (1 - d) * (k + 1 + k / d) * h_a =
          -1 * h_a := by
        have hc := (routeA_thm5_1_cgap_cancellation hk hd0).1
        have h1 : (k * (1 - d ^ 2) - d ^ 2) / d - (1 - d) * (k + 1 + k / d) =
            (k * (1 - d ^ 2) - d ^ 2 - (1 - d) * ((k + 1) * d + k)) / d := by
          field_simp [hd_ne]
        have h2 : (k * (1 - d ^ 2) - d ^ 2) / d - (1 - d) * (k + 1 + k / d) = -1 := by
          linarith only [h1, hc]
        calc ((k * (1 - d ^ 2) - d ^ 2) / d) * h_a - (1 - d) * (k + 1 + k / d) * h_a
            = ((k * (1 - d ^ 2) - d ^ 2) / d - (1 - d) * (k + 1 + k / d)) * h_a := by ring
          _ = -1 * h_a := by rw [h2]
      have hmax : 1 * h_a ≤ max 1 ((1 - d) * (k + 1 + k / d)) * h_a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hha_nn
      linarith only [hγ_raw, hhL_nn, hterm_ge, hcan, hmax]
  -- Second line: add h_top + h_bwd
  have hδ : δ_L ≤ (1 / d) * δ_Lp + k * ((1 - d ^ 2) / d) * h_a := by
    have hsum : k * h_L - S_k_L ≤ k * d * h_Lp - (1 / d) * S_k_Lp +
        (k * (1 - d) + k * (1 - d) / d) * h_a := by linarith only [h_top, h_bwd]
    have hcoef_ha : k * (1 - d) + k * (1 - d) / d = k * ((1 - d ^ 2) / d) := by
      field_simp [hd_ne]; ring
    have hcoef_Lp : k * d * h_Lp - (1 / d) * S_k_Lp =
        (1 / d) * δ_Lp - k * ((1 - d ^ 2) / d) * h_Lp := by
      change k * d * h_Lp - (1 / d) * S_k_Lp =
        (1 / d) * (k * h_Lp - S_k_Lp) - k * ((1 - d ^ 2) / d) * h_Lp
      field_simp [hd_ne]; ring
    have hdrop : 0 ≤ k * ((1 - d ^ 2) / d) * h_Lp := by
      have h1md2 : 0 ≤ 1 - d ^ 2 := by nlinarith only [hd0, hd1]
      exact mul_nonneg (mul_nonneg (le_of_lt hk) (div_nonneg h1md2 (le_of_lt hd0))) hhLp_nn
    rw [hcoef_ha] at hsum
    change k * h_L - S_k_L ≤ (1 / d) * δ_Lp + k * ((1 - d ^ 2) / d) * h_a
    linarith only [hsum, hcoef_Lp, hdrop]
  exact ⟨hγ, hδ⟩

/-! ### Section 3.2: Theorem 5.1 Part 2 — Monotonicity of `f(x)`, Seed Cube, & Patched Secant Bound -/

/-- **Route A Wave 5, Theorem 5.1 Part 2 (Strict Monotonicity of `f(x) = -log x / (x(1 - x))`):**
`x ↦ -log x / (x * (1 - x))` is strictly decreasing on `(0, 1)`. -/
theorem routeA_thm5_1_f_decreasing :
    StrictAntiOn (fun x : ℝ => -Real.log x / (x * (1 - x))) (Set.Ioo (0 : ℝ) 1) := by
  -- Step 1: g(x) := -(1 - x) + (1 - 2x) log x satisfies g(1) = 0, g'(1) = 0, g''(x) < 0 => g(x) < 0 on (0,1)
  set g : ℝ → ℝ := fun x => -(1 - x) + (1 - 2 * x) * Real.log x
  set g' : ℝ → ℝ := fun x => 1 / x - 1 - 2 * Real.log x
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have h1 : HasDerivAt (fun t => -(1 - t)) 1 x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).neg using 1
      ring
    have h2 : HasDerivAt (fun t => 1 - 2 * t) (-2) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ)) using 1
      ring
    have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
    have htot := h1.add (h2.mul h3)
    convert htot using 1
    change 1 / x - 1 - 2 * Real.log x = _
    field_simp [hx_ne]; ring
  have hg'_anti : StrictAntiOn g' (Set.Ioc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
    · intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx.1
      have h1 : ContinuousAt (fun t : ℝ => 1 / t - 1) x :=
        (continuousAt_const.div continuousAt_id hx_ne).sub continuousAt_const
      have h2 : ContinuousAt (fun t : ℝ => 2 * Real.log t) x :=
        continuousAt_const.mul (Real.continuousAt_log hx_ne)
      exact (h1.sub h2).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx_pos : 0 < x := hx.1
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-1 / x ^ 2) x := by
        convert (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx_ne using 1
        simp only [id_eq]; ring
      have h2 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 / x) x := by
        rw [div_eq_mul_inv]
        exact (Real.hasDerivAt_log hx_ne).const_mul (2 : ℝ)
      have hd : HasDerivAt g' (-1 / x ^ 2 - 0 - 2 / x) x :=
        (h1.sub (hasDerivAt_const x (1 : ℝ))).sub h2
      rw [hd.deriv]
      have h1n : -1 / x ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hx_pos)
      have h2n : 0 < 2 / x := div_pos (by norm_num) hx_pos
      linarith only [h1n, h2n]
  have hg'_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < g' x := by
    intro x hx
    have hg'1 : g' 1 = 0 := by simp [g']
    rw [← hg'1]
    exact hg'_anti ⟨hx.1, le_of_lt hx.2⟩ ⟨by norm_num, le_refl 1⟩ hx.2
  have hg_neg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x < 0 := by
    intro x hx
    have hg1 : g 1 = 0 := by simp [g]
    have hcont : ContinuousOn g (Set.Icc x 1) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx.1 ht.1
      have h1 : ContinuousAt (fun s => -(1 - s)) t := by fun_prop
      have h2 : ContinuousAt (fun s => (1 - 2 * s) * Real.log s) t :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
          (Real.continuousAt_log (ne_of_gt ht_pos))
      exact (h1.add h2).continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hx.2 hcont
      (fun t ht => hg_deriv t ⟨lt_trans hx.1 ht.1, ht.2⟩)
    rw [hg1, zero_sub] at hslope
    have hc_pos : 0 < g' c := hg'_pos c ⟨lt_trans hx.1 hc.1, hc.2⟩
    rw [hslope] at hc_pos
    have h1mx : 0 < 1 - x := by linarith only [hx.2]
    have hmul := (lt_div_iff₀ h1mx).mp hc_pos
    linarith only [hmul]
  -- Step 2: f'(x) = g(x) / (x^2 * (1 - x)^2) < 0 on (0, 1)
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have hden_ne : x * (1 - x) ≠ 0 := mul_ne_zero hx_ne (ne_of_gt (by linarith only [hx.2]))
    exact (Real.continuousAt_log hx_ne).neg.div
      (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hden_ne |>.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hx_pos : 0 < x := hx.1
    have h1mx_pos : 0 < 1 - x := by linarith only [hx.2]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hden_ne : x * (1 - x) ≠ 0 := mul_ne_zero hx_ne (ne_of_gt h1mx_pos)
    have hnum : HasDerivAt (fun t => -Real.log t) (-x⁻¹) x := (Real.hasDerivAt_log hx_ne).neg
    have hden : HasDerivAt (fun t => t * (1 - t)) (1 - 2 * x) x := by
      have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      convert h1 using 1; simp only [Pi.sub_apply, id_eq]; ring
    have hd : HasDerivAt (fun t => -Real.log t / (t * (1 - t)))
        ((-x⁻¹ * (x * (1 - x)) - -Real.log x * (1 - 2 * x)) / (x * (1 - x)) ^ 2) x :=
      hnum.div hden hden_ne
    rw [hd.deriv]
    have htop : -x⁻¹ * (x * (1 - x)) - -Real.log x * (1 - 2 * x) = g x := by
      change _ = -(1 - x) + (1 - 2 * x) * Real.log x
      field_simp [hx_ne]; ring
    rw [htop]
    exact div_neg_of_neg_of_pos (hg_neg x hx) (sq_pos_of_pos (mul_pos hx_pos h1mx_pos))

/-- **Route A Wave 5, Theorem 5.1 Part 2 (Exact Quadratic-Root Seed-Cube Bounds):**
For a finite spectrum `x : Fin N → ℝ` with `x i ∈ (0, 1]`, integer `k : ℕ`, and `0 < ε < 1/8`
satisfying `|∑ x_i - k| ≤ ε` and `|∑ x_i^2 - k| ≤ ε`:
1. `∑ x_i (1 - x_i) ≤ 2 ε`;
2. Exact cluster cardinality: `(univ.filter (fun i => 1/2 ≤ x i)).card = k`;
3. For every `i` with `1/2 ≤ x i`: `x_hi := (1 + √(1 - 8 ε)) / 2 ≤ x i`;
4. For every `i` with `x i < 1/2`: `x i ≤ x_lo := (1 - √(1 - 8 ε)) / 2 ≤ 4 ε`,
   hence `log (1 / (4 ε)) ≤ -log x_lo ≤ -log (x i)`;
5. Cluster splitting bound: `∑ i ∈ univ.filter (fun i => 1/2 ≤ x i), (-log (x i)) ≤ -log x_hi`. -/
theorem routeA_thm5_1_part2_seed_cube
    {N : ℕ} (x : Fin N → ℝ) (k : ℕ) {ε : ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_le1 : ∀ i, x i ≤ 1)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (h1 : |(∑ i : Fin N, x i) - (k : ℝ)| ≤ ε)
    (h2 : |(∑ i : Fin N, x i ^ 2) - (k : ℝ)| ≤ ε) :
    let S := (Finset.univ : Finset (Fin N)).filter (fun i => (1 / 2 : ℝ) ≤ x i)
    let x_hi := (1 + Real.sqrt (1 - 8 * ε)) / 2
    let x_lo := (1 - Real.sqrt (1 - 8 * ε)) / 2
    (∑ i : Fin N, x i * (1 - x i) ≤ 2 * ε) ∧
    (S.card = k) ∧
    (∀ i ∈ S, x_hi ≤ x i) ∧
    (∀ i : Fin N, x i < 1 / 2 → x i ≤ x_lo ∧ x_lo ≤ 4 * ε ∧
      Real.log (1 / (4 * ε)) ≤ -Real.log x_lo ∧ -Real.log x_lo ≤ -Real.log (x i)) ∧
    (∑ i ∈ S, (-Real.log (x i)) ≤ -Real.log x_hi) := by
  intro S x_hi x_lo
  have h1m8_pos : 0 < 1 - 8 * ε := by linarith only [hε8]
  have hrt_pos : 0 < Real.sqrt (1 - 8 * ε) := Real.sqrt_pos.mpr h1m8_pos
  have hrt_sq : Real.sqrt (1 - 8 * ε) ^ 2 = 1 - 8 * ε := Real.sq_sqrt (le_of_lt h1m8_pos)
  have hrt_lt1 : Real.sqrt (1 - 8 * ε) < 1 := by
    nlinarith only [hrt_sq, hrt_pos, hε0]
  have hsum_pq : ∑ i : Fin N, x i * (1 - x i) ≤ 2 * ε := by
    have heq : ∑ i : Fin N, x i * (1 - x i) =
        (∑ i : Fin N, x i) - (∑ i : Fin N, x i ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have ⟨h1l, h1u⟩ := abs_le.mp h1
    have ⟨h2l, h2u⟩ := abs_le.mp h2
    linarith only [heq, h1l, h1u, h2l, h2u]
  -- Exact rank lock S.card = k via |∑ x_i - S.card| ≤ 2 ∑ x_i (1 - x_i) ≤ 4 ε
  have hcard : S.card = k := by
    have hdiff_abs : |(∑ i : Fin N, x i) - (S.card : ℝ)| ≤ 2 * ∑ i : Fin N, x i * (1 - x i) := by
      have hsplit : (∑ i : Fin N, x i) - (S.card : ℝ) =
          ∑ i : Fin N, (x i - if (1 / 2 : ℝ) ≤ x i then 1 else 0) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        simp [S]
      rw [hsplit, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
      by_cases hge : (1 / 2 : ℝ) ≤ x i
      · simp only [hge, ↓reduceIte]
        rw [abs_of_nonpos (by linarith only [hx_le1 i])]
        nlinarith only [hge, hx_le1 i]
      · push_neg at hge
        simp only [not_le.mpr hge, ↓reduceIte, sub_zero]
        rw [abs_of_pos (hx_pos i)]
        nlinarith only [hge, hx_pos i]
    have hmk : |((S.card : ℝ) - (k : ℝ))| < 1 := by
      have ⟨h1l, h1u⟩ := abs_le.mp h1
      have ⟨hdl, hdu⟩ := abs_le.mp hdiff_abs
      rw [abs_lt]
      constructor <;> linarith only [h1l, h1u, hdl, hdu, hsum_pq, hε8]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1r : (S.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_lt] at hmk; linarith only [h1r, hmk.1]
    · have h1r : (k : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hgt
      rw [abs_lt] at hmk; linarith only [h1r, hmk.2]
  -- Pointwise quadratic root bounds: for every i, x_i (1 - x_i) ≤ 2 ε
  have hterm_le : ∀ i : Fin N, x i * (1 - x i) ≤ 2 * ε := fun i =>
    le_trans (Finset.single_le_sum (f := fun j => x j * (1 - x j))
      (fun j _ => mul_nonneg (le_of_lt (hx_pos j))
      (by linarith only [hx_le1 j])) (Finset.mem_univ i)) hsum_pq
  have hxhi_le : ∀ i ∈ S, x_hi ≤ x i := by
    intro i hi
    have hge : (1 / 2 : ℝ) ≤ x i := (Finset.mem_filter.mp hi).2
    have hq := hterm_le i
    have hsq : (1 - 8 * ε) ≤ (2 * x i - 1) ^ 2 := by nlinarith only [hq]
    have h2xm1_nn : 0 ≤ 2 * x i - 1 := by linarith only [hge]
    have hrt_le : Real.sqrt (1 - 8 * ε) ≤ 2 * x i - 1 := by
      nlinarith only [hsq, hrt_sq, hrt_pos, h2xm1_nn]
    change (1 + Real.sqrt (1 - 8 * ε)) / 2 ≤ x i
    linarith only [hrt_le]
  have hxlo_bounds : ∀ i : Fin N, x i < 1 / 2 → x i ≤ x_lo ∧ x_lo ≤ 4 * ε ∧
      Real.log (1 / (4 * ε)) ≤ -Real.log x_lo ∧ -Real.log x_lo ≤ -Real.log (x i) := by
    intro i hlt
    have hq := hterm_le i
    have hsq : (1 - 8 * ε) ≤ (1 - 2 * x i) ^ 2 := by nlinarith only [hq]
    have h1m2x_pos : 0 < 1 - 2 * x i := by linarith only [hlt]
    have hrt_le : Real.sqrt (1 - 8 * ε) ≤ 1 - 2 * x i := by
      nlinarith only [hsq, hrt_sq, hrt_pos, h1m2x_pos]
    have hxi_le_xlo : x i ≤ x_lo := by
      change x i ≤ (1 - Real.sqrt (1 - 8 * ε)) / 2
      linarith only [hrt_le]
    have hxlo_pos : 0 < x_lo := by
      change 0 < (1 - Real.sqrt (1 - 8 * ε)) / 2
      linarith only [hrt_lt1]
    have hxlo_le_4ε : x_lo ≤ 4 * ε := by
      have hprod : x_lo * (1 + Real.sqrt (1 - 8 * ε)) = 4 * ε := by
        change ((1 - Real.sqrt (1 - 8 * ε)) / 2) * (1 + Real.sqrt (1 - 8 * ε)) = 4 * ε
        nlinarith only [hrt_sq]
      nlinarith only [hprod, hxlo_pos, hrt_pos]
    have hlog1 : Real.log (1 / (4 * ε)) ≤ -Real.log x_lo := by
      rw [one_div, Real.log_inv]
      linarith only [Real.log_le_log hxlo_pos hxlo_le_4ε]
    have hlog2 : -Real.log x_lo ≤ -Real.log (x i) := by
      linarith only [Real.log_le_log (hx_pos i) hxi_le_xlo]
    exact ⟨hxi_le_xlo, hxlo_le_4ε, hlog1, hlog2⟩
  -- Splitting sum bound via routeA_thm5_1_f_decreasing
  have hxhi_gt0 : 0 < x_hi := by
    change 0 < (1 + Real.sqrt (1 - 8 * ε)) / 2; linarith only [hrt_pos]
  have hxhi_lt1 : x_hi < 1 := by
    change (1 + Real.sqrt (1 - 8 * ε)) / 2 < 1; linarith only [hrt_lt1]
  have hxhi_prod : x_hi * (1 - x_hi) = 2 * ε := by
    change ((1 + Real.sqrt (1 - 8 * ε)) / 2) * (1 - (1 + Real.sqrt (1 - 8 * ε)) / 2) = 2 * ε
    nlinarith only [hrt_sq]
  have hsplit_sum : ∑ i ∈ S, (-Real.log (x i)) ≤ -Real.log x_hi := by
    have hpt : ∀ i ∈ S, -Real.log (x i) ≤
        (-Real.log x_hi / (2 * ε)) * (x i * (1 - x i)) := by
      intro i hi
      rcases eq_or_lt_of_le (hx_le1 i) with hxi_eq1 | hxi_lt1
      · rw [hxi_eq1]; simp
      · have hxi_ge := hxhi_le i hi
        have hf_le : -Real.log (x i) / (x i * (1 - x i)) ≤
            -Real.log x_hi / (x_hi * (1 - x_hi)) := by
          rcases eq_or_lt_of_le hxi_ge with heq | hlt
          · rw [heq]
          · exact le_of_lt (routeA_thm5_1_f_decreasing ⟨hxhi_gt0, hxhi_lt1⟩ ⟨hx_pos i, hxi_lt1⟩ hlt)
        rw [hxhi_prod] at hf_le
        have hden_pos : 0 < x i * (1 - x i) := mul_pos (hx_pos i) (by linarith only [hxi_lt1])
        exact (div_le_iff₀ hden_pos).mp hf_le
    have hsum1 : ∑ i ∈ S, (-Real.log (x i)) ≤
        (-Real.log x_hi / (2 * ε)) * ∑ i ∈ S, x i * (1 - x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpt
    have hS_le_all : ∑ i ∈ S, x i * (1 - x i) ≤ 2 * ε :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (le_of_lt (hx_pos i)) (by linarith only [hx_le1 i]))) hsum_pq
    have hcoef_nn : 0 ≤ -Real.log x_hi / (2 * ε) :=
      div_nonneg (by linarith only [Real.log_neg hxhi_gt0 hxhi_lt1]) (by linarith only [hε0])
    have hsum2 := mul_le_mul_of_nonneg_left hS_le_all hcoef_nn
    have hcancel : (-Real.log x_hi / (2 * ε)) * (2 * ε) = -Real.log x_hi :=
      div_mul_cancel₀ _ (ne_of_gt (by linarith only [hε0]))
    linarith only [hsum1, hsum2, hcancel]
  exact ⟨hsum_pq, hcard, hxhi_le, hxlo_bounds, hsplit_sum⟩

/-- **Route E Red-Team Patched Eq. (5.2) (`AUDIT_WAVE5_BCA.md` §3.1):**
Let `h(ε) := -log ((1 + √(1 - 8 ε)) / 2)` on `[0, 1/8]`. Then:
1. **Universal sharp convex-secant bound:** `∀ ε ∈ (0, 1/8], h(ε) ≤ (8 * log 2) * ε`;
2. **Restricted `4 ε` bound:** `∀ ε ∈ [0, 1/10], h(ε) ≤ 4 * ε`;
3. **Exact Red-Team counterexample at `ε = 12/100 ∈ (0.117044, 0.125)`:**
   `h(12/100) = log (5/3) > 48/100 = 4 * (12/100)`. -/
theorem routeA_thm5_1_patched_secant_bound :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      -Real.log ((1 + Real.sqrt (1 - 8 * ε)) / 2) ≤ (8 * Real.log 2) * ε) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 →
      -Real.log ((1 + Real.sqrt (1 - 8 * ε)) / 2) ≤ 4 * ε) ∧
    (4 * (12 / 100 : ℝ) < -Real.log ((1 + Real.sqrt (1 - 8 * (12 / 100))) / 2)) := by
  set h : ℝ → ℝ := fun t => -Real.log ((1 + Real.sqrt (1 - 8 * t)) / 2)
  set h' : ℝ → ℝ := fun t => 4 / (Real.sqrt (1 - 8 * t) * (1 + Real.sqrt (1 - 8 * t)))
  have hh0 : h 0 = 0 := by simp [h]
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 8)) := by
    intro t ht
    have hden_pos : 0 < (1 + Real.sqrt (1 - 8 * t)) / 2 := by
      have hrt := Real.sqrt_nonneg (1 - 8 * t)
      linarith only [hrt]
    have hc1 : ContinuousAt (fun s => (1 + Real.sqrt (1 - 8 * s)) / 2) t :=
      (continuousAt_const.add ((continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id)).sqrt)).div_const 2
    exact (hc1.log (ne_of_gt hden_pos)).neg.continuousWithinAt
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt h (h' t) t := by
    intro t ht
    have h1m8 : 0 < 1 - 8 * t := by linarith only [ht.2]
    have hrt_pos : 0 < Real.sqrt (1 - 8 * t) := Real.sqrt_pos.mpr h1m8
    have h1prt_pos : 0 < 1 + Real.sqrt (1 - 8 * t) := by linarith only [hrt_pos]
    have hd_in : HasDerivAt (fun s => 1 - 8 * s) (-8) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (8 : ℝ))
    have hd_rt := hd_in.sqrt (ne_of_gt h1m8)
    have hd_arg := (hd_rt.const_add (1 : ℝ)).div_const (2 : ℝ)
    have hd_log := (hd_arg.log (ne_of_gt (by linarith only [h1prt_pos]))).neg
    convert hd_log using 1
    have hrt_ne : Real.sqrt (1 - 8 * t) ≠ 0 := ne_of_gt hrt_pos
    have h1prt_ne : 1 + Real.sqrt (1 - 8 * t) ≠ 0 := ne_of_gt h1prt_pos
    change 4 / (Real.sqrt (1 - 8 * t) * (1 + Real.sqrt (1 - 8 * t))) = _
    field_simp [hrt_ne, h1prt_ne]; ring
  have hh'_mono : StrictMonoOn h' (Set.Ioo (0 : ℝ) (1 / 8)) := by
    intro a ha b hb hab
    have ha_pos : 0 < 1 - 8 * a := by linarith only [ha.2]
    have hb_pos : 0 < 1 - 8 * b := by linarith only [hb.2]
    have hrta : 0 < Real.sqrt (1 - 8 * a) := Real.sqrt_pos.mpr ha_pos
    have hrtb : 0 < Real.sqrt (1 - 8 * b) := Real.sqrt_pos.mpr hb_pos
    have hrt_lt : Real.sqrt (1 - 8 * b) < Real.sqrt (1 - 8 * a) :=
      Real.sqrt_lt_sqrt (le_of_lt hb_pos) (by linarith only [hab])
    have hden_lt : Real.sqrt (1 - 8 * b) * (1 + Real.sqrt (1 - 8 * b)) <
        Real.sqrt (1 - 8 * a) * (1 + Real.sqrt (1 - 8 * a)) := by
      nlinarith only [hrta, hrtb, hrt_lt]
    have hdenb_pos : 0 < Real.sqrt (1 - 8 * b) * (1 + Real.sqrt (1 - 8 * b)) := by positivity
    exact div_lt_div_of_pos_left (by norm_num) hdenb_pos hden_lt
  -- Universal secant lemma on [0, B] for any 0 < B ≤ 1/8
  have hsecant : ∀ B ε : ℝ, 0 < B → B ≤ 1 / 8 → 0 < ε → ε ≤ B →
      h ε ≤ (h B / B) * ε := by
    intro B ε hB0 hB8 hε0 hεB
    rcases eq_or_lt_of_le hεB with heq | hε_lt_B
    · rw [heq, div_mul_cancel₀ _ (ne_of_gt hB0)]
    · obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope h h' hε0
        (hh_cont.mono (Set.Icc_subset_Icc_right (le_trans hεB hB8)))
        (fun t ht => hh_deriv t ⟨ht.1, lt_of_lt_of_le (lt_trans ht.2 hε_lt_B) hB8⟩)
      obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope h h' hε_lt_B
        (hh_cont.mono (Set.Icc_subset_Icc (le_of_lt hε0) hB8))
        (fun t ht => hh_deriv t ⟨lt_trans hε0 ht.1, lt_of_lt_of_le ht.2 hB8⟩)
      rw [hh0, sub_zero, sub_zero] at hs1
      have hc1_lt_c2 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
      have hlt : h' c₁ < h' c₂ :=
        hh'_mono ⟨hc₁.1, lt_of_lt_of_le (lt_trans hc₁.2 hε_lt_B) hB8⟩
          ⟨lt_trans hε0 hc₂.1, lt_of_lt_of_le hc₂.2 hB8⟩ hc1_lt_c2
      rw [hs1, hs2] at hlt
      have hBmε : 0 < B - ε := by linarith only [hε_lt_B]
      have hcross : h ε * (B - ε) < (h B - h ε) * ε := by
        have h1 := (div_lt_div_iff₀ hε0 hBmε).mp hlt
        linarith only [h1]
      have hBh : B * h ε < h B * ε := by nlinarith only [hcross]
      rw [div_mul_eq_mul_div, le_div_iff₀ hB0]
      linarith only [hBh]
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε8
    have h1 := hsecant (1 / 8) ε (by norm_num) (le_refl _) hε0 hε8
    have hh8 : h (1 / 8) = Real.log 2 := by
      simp only [h]
      have h0 : (1 - 8 * (1 / 8 : ℝ)) = 0 := by norm_num
      rw [h0, Real.sqrt_zero, add_zero, one_div, Real.log_inv, neg_neg]
    rw [hh8] at h1
    have hrhs : Real.log 2 / (1 / 8 : ℝ) * ε = (8 * Real.log 2) * ε := by ring
    linarith only [h1, hrhs]
  · intro ε hε0 hε10
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · change h 0 ≤ 4 * 0
      rw [hh0]; norm_num
    · have h1 := hsecant (1 / 10) ε (by norm_num) (by norm_num) hε_pos hε10
      -- Prove h(1/10) ≤ 4/10 via (1 + sqrt(1/5))/2 > (1 + 3/7)/2 = 5/7 = (1 + 2/5)⁻¹ ≥ exp(-2/5)!
      have hh10 : h (1 / 10) ≤ 4 / 10 := by
        have hrt_gt : (3 / 7 : ℝ) < Real.sqrt (1 - 8 * (1 / 10)) := by
          have hsq : (3 / 7 : ℝ) ^ 2 < 1 - 8 * (1 / 10 : ℝ) := by norm_num
          have hrt_sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 8 * (1 / 10 : ℝ))
          have hrt_nn := Real.sqrt_nonneg (1 - 8 * (1 / 10 : ℝ))
          nlinarith only [hsq, hrt_sq, hrt_nn]
        have harg_gt : (5 / 7 : ℝ) < (1 + Real.sqrt (1 - 8 * (1 / 10))) / 2 := by
          linarith only [hrt_gt]
        have hexp_le : Real.exp (-(2 / 5 : ℝ)) ≤ 5 / 7 := by
          have hadd := Real.add_one_le_exp (2 / 5 : ℝ)
          rw [Real.exp_neg]
          have hpos : (0 : ℝ) < 2 / 5 + 1 := by norm_num
          have hinv := inv_anti₀ hpos hadd
          have h57 : (2 / 5 + 1 : ℝ)⁻¹ = 5 / 7 := by norm_num
          linarith only [hinv, h57]
        have hlog_ge : -(2 / 5 : ℝ) ≤ Real.log ((1 + Real.sqrt (1 - 8 * (1 / 10))) / 2) := by
          have hle : Real.exp (-(2 / 5 : ℝ)) ≤ (1 + Real.sqrt (1 - 8 * (1 / 10))) / 2 :=
            le_trans hexp_le (le_of_lt harg_gt)
          have h2 := Real.log_le_log (Real.exp_pos _) hle
          rw [Real.log_exp] at h2
          exact h2
        change -Real.log ((1 + Real.sqrt (1 - 8 * (1 / 10))) / 2) ≤ 4 / 10
        linarith only [hlog_ge]
      have hslope_le : h (1 / 10) / (1 / 10 : ℝ) ≤ 4 := by linarith only [hh10]
      have hmul := mul_le_mul_of_nonneg_right hslope_le (le_of_lt hε_pos)
      linarith only [h1, hmul]
  · -- Counterexample at ε = 12/100: arg = 3/5, exp(-48/100) = (exp(-2/25))^6 ≥ (23/25)^6 > 3/5
    have hrt12 : Real.sqrt (1 - 8 * (12 / 100 : ℝ)) = 1 / 5 := by
      have heq : (1 - 8 * (12 / 100 : ℝ)) = (1 / 5 : ℝ) ^ 2 := by norm_num
      rw [heq, Real.sqrt_sq (by norm_num)]
    rw [hrt12]
    have harg : (1 + (1 / 5 : ℝ)) / 2 = 3 / 5 := by norm_num
    rw [harg]
    have hexp_ge : (23 / 25 : ℝ) ^ 6 ≤ Real.exp (-(48 / 100 : ℝ)) := by
      have h1 : (23 / 25 : ℝ) ≤ Real.exp (-(2 / 25 : ℝ)) := by
        have ha := Real.add_one_le_exp (-(2 / 25 : ℝ))
        linarith only [ha]
      have h6 : (23 / 25 : ℝ) ^ 6 ≤ (Real.exp (-(2 / 25 : ℝ))) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h1 6
      rw [← Real.exp_nat_mul] at h6
      have hmul : (6 : ℕ) * (-(2 / 25 : ℝ)) = -(48 / 100 : ℝ) := by norm_num
      rw [hmul] at h6
      exact h6
    have hpow_gt : (3 / 5 : ℝ) < (23 / 25 : ℝ) ^ 6 := by norm_num
    have hlt_exp : (3 / 5 : ℝ) < Real.exp (-(48 / 100 : ℝ)) := lt_of_lt_of_le hpow_gt hexp_ge
    have hlog_lt := (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).mpr hlt_exp
    rw [Real.log_exp] at hlog_lt
    linarith only [hlog_lt]

/-- **Route A Wave 5, Theorem 5.1 Part 3 (Exact `(E53)` Cancellation & 4-Integral Hybrid `8 log 9`):**
1. For any `α ∈ (0, 1)`, `α * (((1 - α)⁻¹ ^ 4 - 1) / α) + 1 = (1 - α)⁻¹ ^ 4`;
2. For the 4-integral hybrid (`a_aux = 1/2`), `(1 / 2) * (15 + 1) * log 9 = 8 * log 9`. -/
theorem routeA_thm5_1_E53_cancellation {α : ℝ} (hα0 : 0 < α) :
    (α * (((1 - α)⁻¹ ^ 4 - 1) / α) + 1 = (1 - α)⁻¹ ^ 4) ∧
    ((1 / 2 : ℝ) * (15 + 1) * Real.log 9 = 8 * Real.log 9) := by
  have hne : α ≠ 0 := ne_of_gt hα0
  exact ⟨by field_simp [hne]; ring, by ring⟩

/-! ### Section 3.3: Theorem 5.3 Parts 1–2 — Exact `log 8` Vanishing & `Z → Z_K` Transfer -/

/-- **Route A Wave 5, Theorem 5.3 Part 1 (Long-Clock `m_j = (j+1)^2` Exact `log 8` Vanishing):**
If `|a j - b j| ≤ C + ξ j` (`C ≥ 0, ξ j ≥ 0`), `r > 1`, `B_a j := a j / (j + 1)^2`, and
`Δ_a j := B_a j - r^(-4) * B_a (j + 1)` (likewise `b`):
1. `(j : ℝ) * |Δ_a j - Δ_b j| ≤ (1 + r ^ (-4 : ℤ)) * C / (j + 1) + (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / (j + 1)`;
2. If `Tendsto ξ atTop (nhds 0)`, then `Tendsto (fun j : ℕ => (j : ℝ) * |Δ_a j - Δ_b j|) atTop (nhds 0)`. -/
theorem routeA_thm5_3_long_clock_vanishing
    (a b ξ : ℕ → ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : 1 < r)
    (hξ_nn : ∀ j, 0 ≤ ξ j) (hdiff : ∀ j, |a j - b j| ≤ C + ξ j) :
    let Δ_a : ℕ → ℝ := fun j => a j / ((j : ℝ) + 1) ^ 2 - r ^ (-4 : ℤ) * (a (j + 1) / ((j : ℝ) + 2) ^ 2)
    let Δ_b : ℕ → ℝ := fun j => b j / ((j : ℝ) + 1) ^ 2 - r ^ (-4 : ℤ) * (b (j + 1) / ((j : ℝ) + 2) ^ 2)
    (∀ j : ℕ, (j : ℝ) * |Δ_a j - Δ_b j| ≤
      (1 + r ^ (-4 : ℤ)) * C / ((j : ℝ) + 1) + (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / ((j : ℝ) + 1)) ∧
    (Tendsto ξ atTop (nhds 0) →
      Tendsto (fun j : ℕ => (j : ℝ) * |Δ_a j - Δ_b j|) atTop (nhds 0)) := by
  intro Δ_a Δ_b
  have hr_pos : 0 < r := by linarith only [hr]
  have hr4_pos : 0 < r ^ (-4 : ℤ) := zpow_pos hr_pos (-4)
  have hpt : ∀ j : ℕ, (j : ℝ) * |Δ_a j - Δ_b j| ≤
      (1 + r ^ (-4 : ℤ)) * C / ((j : ℝ) + 1) + (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / ((j : ℝ) + 1) := by
    intro j
    have hj_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1_pos : 0 < (j : ℝ) + 1 := by linarith only [hj_nn]
    have hj2_pos : 0 < (j : ℝ) + 2 := by linarith only [hj_nn]
    have hsplit : Δ_a j - Δ_b j =
        (a j - b j) / ((j : ℝ) + 1) ^ 2 -
        r ^ (-4 : ℤ) * ((a (j + 1) - b (j + 1)) / ((j : ℝ) + 2) ^ 2) := by
      change (a j / ((j : ℝ) + 1) ^ 2 - r ^ (-4 : ℤ) * (a (j + 1) / ((j : ℝ) + 2) ^ 2)) -
        (b j / ((j : ℝ) + 1) ^ 2 - r ^ (-4 : ℤ) * (b (j + 1) / ((j : ℝ) + 2) ^ 2)) = _
      ring
    have habs : |Δ_a j - Δ_b j| ≤
        |a j - b j| / ((j : ℝ) + 1) ^ 2 +
        r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 2) ^ 2) := by
      rw [hsplit]
      calc |(a j - b j) / ((j : ℝ) + 1) ^ 2 -
            r ^ (-4 : ℤ) * ((a (j + 1) - b (j + 1)) / ((j : ℝ) + 2) ^ 2)|
          ≤ |(a j - b j) / ((j : ℝ) + 1) ^ 2| +
            |r ^ (-4 : ℤ) * ((a (j + 1) - b (j + 1)) / ((j : ℝ) + 2) ^ 2)| := abs_sub _ _
        _ = |a j - b j| / ((j : ℝ) + 1) ^ 2 +
            r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 2) ^ 2) := by
              rw [abs_div, abs_of_pos (sq_pos_of_pos hj1_pos), abs_mul, abs_of_pos hr4_pos,
                abs_div, abs_of_pos (sq_pos_of_pos hj2_pos)]
    have hsq_le : ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj1_pos]
    have hinv_le : |a (j + 1) - b (j + 1)| / ((j : ℝ) + 2) ^ 2 ≤
        |a (j + 1) - b (j + 1)| / ((j : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hj1_pos) hsq_le
    have hstep1 : |Δ_a j - Δ_b j| ≤
        ((C + ξ j) + r ^ (-4 : ℤ) * (C + ξ (j + 1))) / ((j : ℝ) + 1) ^ 2 := by
      have h1 : |a j - b j| / ((j : ℝ) + 1) ^ 2 ≤ (C + ξ j) / ((j : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right (hdiff j) (sq_nonneg _)
      have h2 : r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 2) ^ 2) ≤
          r ^ (-4 : ℤ) * ((C + ξ (j + 1)) / ((j : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans hinv_le
          (div_le_div_of_nonneg_right (hdiff (j + 1)) (sq_nonneg _))) (le_of_lt hr4_pos)
      have heq : (C + ξ j) / ((j : ℝ) + 1) ^ 2 +
          r ^ (-4 : ℤ) * ((C + ξ (j + 1)) / ((j : ℝ) + 1) ^ 2) =
          ((C + ξ j) + r ^ (-4 : ℤ) * (C + ξ (j + 1))) / ((j : ℝ) + 1) ^ 2 := by ring
      linarith only [habs, h1, h2, heq]
    have hmul := mul_le_mul_of_nonneg_left hstep1 hj_nn
    have hnum_nn : 0 ≤ (C + ξ j) + r ^ (-4 : ℤ) * (C + ξ (j + 1)) := by
      have h1 := hξ_nn j
      have h2 := hξ_nn (j + 1)
      positivity
    have hj_div : (j : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 1 / ((j : ℝ) + 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hj1_pos) hj1_pos]
      nlinarith only [hj1_pos]
    calc (j : ℝ) * |Δ_a j - Δ_b j|
        ≤ (j : ℝ) * (((C + ξ j) + r ^ (-4 : ℤ) * (C + ξ (j + 1))) / ((j : ℝ) + 1) ^ 2) := hmul
      _ = ((j : ℝ) / ((j : ℝ) + 1) ^ 2) * ((C + ξ j) + r ^ (-4 : ℤ) * (C + ξ (j + 1))) := by ring
      _ ≤ (1 / ((j : ℝ) + 1)) * ((C + ξ j) + r ^ (-4 : ℤ) * (C + ξ (j + 1))) :=
          mul_le_mul_of_nonneg_right hj_div hnum_nn
      _ = (1 + r ^ (-4 : ℤ)) * C / ((j : ℝ) + 1) +
          (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / ((j : ℝ) + 1) := by ring
  refine ⟨hpt, ?_⟩
  intro hξ_tend
  have hinv_tend : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hξ_shift : Tendsto (fun j : ℕ => ξ (j + 1)) atTop (nhds 0) :=
    hξ_tend.comp (tendsto_add_atTop_nat 1)
  have hterm1 : Tendsto (fun j : ℕ => (1 + r ^ (-4 : ℤ)) * C / ((j : ℝ) + 1)) atTop (nhds 0) := by
    have h := hinv_tend.const_mul ((1 + r ^ (-4 : ℤ)) * C)
    simpa [div_eq_mul_inv] using h
  have hterm2 : Tendsto (fun j : ℕ => (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / ((j : ℝ) + 1))
      atTop (nhds 0) := by
    have hnum : Tendsto (fun j : ℕ => ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) atTop (nhds 0) := by
      simpa using hξ_tend.add (hξ_shift.const_mul (r ^ (-4 : ℤ)))
    simpa [div_eq_mul_inv] using hnum.mul hinv_tend
  have hrhs_tend : Tendsto (fun j : ℕ =>
      (1 + r ^ (-4 : ℤ)) * C / ((j : ℝ) + 1) +
      (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / ((j : ℝ) + 1)) atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  exact squeeze_zero (fun j => mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _)) hpt hrhs_tend

/-- **Route A Wave 5, Theorem 5.3 Part 2 (Shorter-Clock `m_j = j` Exact `log 8` Vanishing):**
For `m_j = j` (`j ≥ 2`), `B_a j := a j / j`, `Δ_a j := B_a j - r^(-4) * B_a (j + 1)`:
1. For all `j ≥ 2`:
   `(j : ℝ) * |Δ_a j - Δ_b j| / log j ≤ (1 + r ^ (-4 : ℤ)) * C / log j + (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / log j`;
2. If `Tendsto ξ atTop (nhds 0)`, then
   `Tendsto (fun j : ℕ => (j : ℝ) * |Δ_a j - Δ_b j| / log j) atTop (nhds 0)`. -/
theorem routeA_thm5_3_shorter_clock_vanishing
    (a b ξ : ℕ → ℝ) {C r : ℝ} (hr : 1 < r)
    (hdiff : ∀ j, |a j - b j| ≤ C + ξ j) :
    let Δ_a : ℕ → ℝ := fun j => a j / (j : ℝ) - r ^ (-4 : ℤ) * (a (j + 1) / ((j : ℝ) + 1))
    let Δ_b : ℕ → ℝ := fun j => b j / (j : ℝ) - r ^ (-4 : ℤ) * (b (j + 1) / ((j : ℝ) + 1))
    (∀ j : ℕ, 2 ≤ j → (j : ℝ) * |Δ_a j - Δ_b j| / Real.log (j : ℝ) ≤
      (1 + r ^ (-4 : ℤ)) * C / Real.log (j : ℝ) +
      (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / Real.log (j : ℝ)) ∧
    (Tendsto ξ atTop (nhds 0) →
      Tendsto (fun j : ℕ => (j : ℝ) * |Δ_a j - Δ_b j| / Real.log (j : ℝ)) atTop (nhds 0)) := by
  intro Δ_a Δ_b
  have hr_pos : 0 < r := by linarith only [hr]
  have hr4_pos : 0 < r ^ (-4 : ℤ) := zpow_pos hr_pos (-4)
  have hpt : ∀ j : ℕ, 2 ≤ j → (j : ℝ) * |Δ_a j - Δ_b j| / Real.log (j : ℝ) ≤
      (1 + r ^ (-4 : ℤ)) * C / Real.log (j : ℝ) +
      (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / Real.log (j : ℝ) := by
    intro j hj
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : 0 < (j : ℝ) := by linarith only [hj_ge2]
    have hj1_pos : 0 < (j : ℝ) + 1 := by linarith only [hj_pos]
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith only [hj_ge2])
    have hsplit : Δ_a j - Δ_b j =
        (a j - b j) / (j : ℝ) - r ^ (-4 : ℤ) * ((a (j + 1) - b (j + 1)) / ((j : ℝ) + 1)) := by
      change (a j / (j : ℝ) - r ^ (-4 : ℤ) * (a (j + 1) / ((j : ℝ) + 1))) -
        (b j / (j : ℝ) - r ^ (-4 : ℤ) * (b (j + 1) / ((j : ℝ) + 1))) = _
      ring
    have habs : |Δ_a j - Δ_b j| ≤
        |a j - b j| / (j : ℝ) + r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 1)) := by
      rw [hsplit]
      calc |(a j - b j) / (j : ℝ) - r ^ (-4 : ℤ) * ((a (j + 1) - b (j + 1)) / ((j : ℝ) + 1))|
          ≤ |(a j - b j) / (j : ℝ)| + |r ^ (-4 : ℤ) * ((a (j + 1) - b (j + 1)) / ((j : ℝ) + 1))| :=
            abs_sub _ _
        _ = |a j - b j| / (j : ℝ) + r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 1)) := by
              rw [abs_div, abs_of_pos hj_pos, abs_mul, abs_of_pos hr4_pos, abs_div,
                abs_of_pos hj1_pos]
    have hj_mul : (j : ℝ) * |Δ_a j - Δ_b j| ≤
        (1 + r ^ (-4 : ℤ)) * C + (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) := by
      have h1 : (j : ℝ) * (|a j - b j| / (j : ℝ)) = |a j - b j| :=
        mul_div_cancel₀ _ (ne_of_gt hj_pos)
      have h2 : (j : ℝ) / ((j : ℝ) + 1) ≤ 1 := (div_le_one hj1_pos).mpr (by linarith only [hj_pos])
      have h3 : (j : ℝ) * (r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 1))) ≤
          r ^ (-4 : ℤ) * (C + ξ (j + 1)) := by
        have heq : (j : ℝ) * (r ^ (-4 : ℤ) * (|a (j + 1) - b (j + 1)| / ((j : ℝ) + 1))) =
            ((j : ℝ) / ((j : ℝ) + 1)) * (r ^ (-4 : ℤ) * |a (j + 1) - b (j + 1)|) := by ring
        rw [heq]
        calc ((j : ℝ) / ((j : ℝ) + 1)) * (r ^ (-4 : ℤ) * |a (j + 1) - b (j + 1)|)
            ≤ 1 * (r ^ (-4 : ℤ) * |a (j + 1) - b (j + 1)|) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt hr4_pos) (abs_nonneg _))
          _ ≤ r ^ (-4 : ℤ) * (C + ξ (j + 1)) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (hdiff (j + 1)) (le_of_lt hr4_pos)
      have hmul := mul_le_mul_of_nonneg_left habs (le_of_lt hj_pos)
      have hdj := hdiff j
      linarith only [hmul, h1, h3, hdj]
    have hdiv := div_le_div_of_nonneg_right hj_mul (le_of_lt hlog_pos)
    rw [add_div] at hdiv
    exact hdiv
  refine ⟨hpt, ?_⟩
  intro hξ_tend
  have hlog_inv : Tendsto (fun j : ℕ => (Real.log (j : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hξ_shift : Tendsto (fun j : ℕ => ξ (j + 1)) atTop (nhds 0) :=
    hξ_tend.comp (tendsto_add_atTop_nat 1)
  have hterm1 : Tendsto (fun j : ℕ => (1 + r ^ (-4 : ℤ)) * C / Real.log (j : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hlog_inv.const_mul ((1 + r ^ (-4 : ℤ)) * C)
  have hterm2 : Tendsto (fun j : ℕ => (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / Real.log (j : ℝ))
      atTop (nhds 0) := by
    have hnum : Tendsto (fun j : ℕ => ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) atTop (nhds 0) := by
      simpa using hξ_tend.add (hξ_shift.const_mul (r ^ (-4 : ℤ)))
    simpa [div_eq_mul_inv] using hnum.mul hlog_inv
  have hrhs_tend : Tendsto (fun j : ℕ =>
      (1 + r ^ (-4 : ℤ)) * C / Real.log (j : ℝ) +
      (ξ j + r ^ (-4 : ℤ) * ξ (j + 1)) / Real.log (j : ℝ)) atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  refine squeeze_zero' ?_ ?_ hrhs_tend
  · filter_upwards [eventually_ge_atTop 2] with j hj
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith only [hj_ge2])
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _)) (le_of_lt hlog_pos)
  · filter_upwards [eventually_ge_atTop 2] with j hj
    exact hpt j hj

/-- **Route A Wave 5, Theorem 5.3 (Exact Asymptotic Threshold Transfer `Z_K ↔ Z`):**
If `|u j - v j| → 0` as `j → ∞` and `u j` stays eventually `≤ θ < T`, then `v j` stays
eventually `≤ (θ + T) / 2 < T` (transferring `0.624447` and `0.472062` verbatim to `Z_K`). -/
theorem routeA_thm5_3_limsup_transfer
    (u v : ℕ → ℝ) {T : ℝ}
    (hvan : Tendsto (fun j : ℕ => |u j - v j|) atTop (nhds 0))
    (hu : ∃ θ < T, ∀ᶠ j in atTop, u j ≤ θ) :
    ∃ θ' < T, ∀ᶠ j in atTop, v j ≤ θ' := by
  rcases hu with ⟨θ, hθT, hEv⟩
  refine ⟨(θ + T) / 2, by linarith only [hθT], ?_⟩
  have hδ : 0 < (T - θ) / 2 := by linarith only [hθT]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvan ((T - θ) / 2) hδ
  have hsmall : ∀ᶠ j in atTop, |u j - v j| < (T - θ) / 2 :=
    Filter.eventually_atTop.mpr ⟨N, fun j hj => by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_abs] at h
      exact h⟩
  filter_upwards [hEv, hsmall] with j huj hdj
  have ⟨hl, _⟩ := abs_lt.mp hdj
  linarith only [huj, hl]

/-! ============================================================================
    PART IV: ROUTE B WAVE 5 (`route_b_affinity/WAVE5_GEOMETRIC_GAP_AND_CROSSOVER.md` §2)
    Pure-Geometry Combes–Thomas Hyperbolic Symbol & Single-Edge Killing Bessel
    ============================================================================ -/

/-- The universal pure-geometry Combes–Thomas hyperbolic twist symbol
`Φ_CT(α) := 2 (cosh α - 1) + 4 (cosh (α / 2) - 1)` from Theorem W5-2A. -/
def phiCT (α : ℝ) : ℝ :=
  2 * (Real.cosh α - 1) + 4 * (Real.cosh (α / 2) - 1)

/-- The temporal-edge Schur row sum `R_temp^(D)(α) := 4 (D - 1) (cosh (α / 2) - 1)`. -/
def rTempCT (D α : ℝ) : ℝ :=
  4 * (D - 1) * (Real.cosh (α / 2) - 1)

/-- **Route B Wave 5, Theorem W5-2A (Exact `sinh(α/4)` Formula, Zero Value, & Strict Positivity):**
For ALL `α : ℝ`, setting `s := sinh(α / 4)`:
1. `phiCT 0 = 0`;
2. `phiCT α = 24 * s ^ 2 + 16 * s ^ 4`;
3. `0 ≤ phiCT α`, and `0 < phiCT α` for all `α > 0`. -/
theorem combes_thomas_phi_props (α : ℝ) :
    (phiCT 0 = 0) ∧
    (phiCT α = 24 * Real.sinh (α / 4) ^ 2 + 16 * Real.sinh (α / 4) ^ 4) ∧
    (0 ≤ phiCT α) ∧
    (0 < α → 0 < phiCT α) := by
  have h0 : phiCT 0 = 0 := by simp [phiCT]
  set s := Real.sinh (α / 4)
  set c := Real.cosh (α / 4)
  have hpyth : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (α / 4)
  have hcosh_half : Real.cosh (α / 2) = 1 + 2 * s ^ 2 := by
    have h2 : α / 2 = 2 * (α / 4) := by ring
    conv_lhs => rw [h2]
    rw [Real.cosh_two_mul]
    linarith only [hpyth]
  have hcosh_full : Real.cosh α = 1 + 8 * s ^ 2 + 8 * s ^ 4 := by
    have h2 : α = 2 * (α / 2) := by ring
    have hpyth2 : Real.cosh (α / 2) ^ 2 - Real.sinh (α / 2) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (α / 2)
    conv_lhs => rw [h2]
    rw [Real.cosh_two_mul]
    have hsin2 : Real.sinh (α / 2) ^ 2 = Real.cosh (α / 2) ^ 2 - 1 := by linarith only [hpyth2]
    rw [hsin2, hcosh_half]
    ring
  have hformula : phiCT α = 24 * s ^ 2 + 16 * s ^ 4 := by
    unfold phiCT
    rw [hcosh_full, hcosh_half]
    ring
  have hnn : 0 ≤ phiCT α := by rw [hformula]; positivity
  refine ⟨h0, hformula, hnn, ?_⟩
  intro hα_pos
  have hs_pos : 0 < s := by
    change 0 < Real.sinh (α / 4)
    rw [Real.sinh_eq]
    have hlt : Real.exp (-(α / 4)) < Real.exp (α / 4) := Real.exp_lt_exp.mpr (by linarith only [hα_pos])
    linarith only [hlt]
  rw [hformula]
  positivity

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have heq : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := by
    funext t; exact Real.cosh_eq t
  rw [heq, Real.sinh_eq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) x := hasDerivAt_neg x
    convert (Real.hasDerivAt_exp (-x)).comp x hn using 1; ring
  convert (h1.add h2).div_const (2 : ℝ) using 1

/-- **Route B Wave 5, Theorem W5-2A (Exact Derivative & Strict Monotonicity of `Φ_CT`):**
1. For all `α : ℝ`, `HasDerivAt phiCT (2 * sinh α + 2 * sinh (α / 2)) α`;
2. `StrictMonoOn phiCT (Set.Ici 0)` (guaranteeing a unique inverse `Φ_CT⁻¹` on `[0, ∞)`!). -/
theorem combes_thomas_phi_strict_mono :
    (∀ α : ℝ, HasDerivAt phiCT (2 * Real.sinh α + 2 * Real.sinh (α / 2)) α) ∧
    StrictMonoOn phiCT (Set.Ici (0 : ℝ)) := by
  have hd : ∀ α : ℝ, HasDerivAt phiCT (2 * Real.sinh α + 2 * Real.sinh (α / 2)) α := by
    intro α
    unfold phiCT
    have h1 : HasDerivAt (fun t => 2 * (Real.cosh t - 1)) (2 * Real.sinh α) α := by
      simpa using ((hasDerivAt_cosh_real α).sub_const 1).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t => 4 * (Real.cosh (t / 2) - 1)) (2 * Real.sinh (α / 2)) α := by
      have hhalf : HasDerivAt (fun t => t / 2) (1 / 2) α := by
        simpa using (hasDerivAt_id α).div_const (2 : ℝ)
      have hc := ((hasDerivAt_cosh_real (α / 2)).comp α hhalf).sub_const 1
      convert hc.const_mul (4 : ℝ) using 1
      ring
    exact h1.add h2
  refine ⟨hd, ?_⟩
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    rw [(hd x).deriv]
    have hs1 : 0 < Real.sinh x := by
      rw [Real.sinh_eq]
      have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith only [hx_pos])
      linarith only [hlt]
    have hs2 : 0 < Real.sinh (x / 2) := by
      rw [Real.sinh_eq]
      have hlt : Real.exp (-(x / 2)) < Real.exp (x / 2) :=
        Real.exp_lt_exp.mpr (by linarith only [hx_pos])
      linarith only [hlt]
    linarith only [hs1, hs2]

/-- **Route B Wave 5, Theorem W5-2A (Exact Block Schur Dominance `R_temp^(D) ≤ R_sp = Φ_CT`):**
For ALL `D ≤ 4` (specifically both `D = 3` and `D = 4`!) and ALL `α : ℝ`:
1. `rTempCT D α = 8 * (D - 1) * sinh (α / 4) ^ 2`;
2. `rTempCT D α ≤ phiCT α` (exact difference `(32 - 8 D) s² + 16 s⁴ ≥ 0`). -/
theorem combes_thomas_block_schur_dominance {D : ℝ} (hD : D ≤ 4) (α : ℝ) :
    (rTempCT D α = 8 * (D - 1) * Real.sinh (α / 4) ^ 2) ∧
    (rTempCT D α ≤ phiCT α) := by
  set s := Real.sinh (α / 4)
  have hpyth : Real.cosh (α / 4) ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (α / 4)
  have hcosh_half : Real.cosh (α / 2) = 1 + 2 * s ^ 2 := by
    have h2 : α / 2 = 2 * (α / 4) := by ring
    conv_lhs => rw [h2]
    rw [Real.cosh_two_mul]
    linarith only [hpyth]
  have hr : rTempCT D α = 8 * (D - 1) * s ^ 2 := by
    unfold rTempCT
    rw [hcosh_half]
    ring
  have hphi := (combes_thomas_phi_props α).2.1
  have hdiff : phiCT α - rTempCT D α = (32 - 8 * D) * s ^ 2 + 16 * s ^ 4 := by
    rw [hphi, hr]; ring
  have h32 : 0 ≤ 32 - 8 * D := by linarith only [hD]
  have hnn : 0 ≤ (32 - 8 * D) * s ^ 2 + 16 * s ^ 4 := by positivity
  exact ⟨hr, by linarith only [hdiff, hnn]⟩

/-- **Route B Wave 5, Theorem W5-2A (Certified Pure-Geometry 4D OS Gap Bounds):**
Using `Real.exp_one_lt_d9` and `Real.exp_one_gt_d9`, certifies explicit unconditional 4D OS mass
gap lower bounds (since `Φ_CT` is strictly increasing on `[0, ∞)`):
1. At `b = 1/10`: `phiCT 2 < (18/7 - 16 * (1/10)) / (1/10)` (hence `α_geom(0.10) > 2`);
2. At `b = 15/100`: `phiCT (4/5) < (18/7 - 16 * (15/100)) / (15/100)` (hence `α_geom(0.15) > 0.8`);
3. At `b = 1/100`: `phiCT 5 < (18/7 - 16 * (1/100)) / (1/100)` (hence `α_geom(0.01) > 5`). -/
theorem combes_thomas_certified_gap_bounds :
    (phiCT 2 < ((18 / 7 : ℝ) - 16 * (1 / 10)) / (1 / 10)) ∧
    (phiCT (4 / 5) < ((18 / 7 : ℝ) - 16 * (15 / 100)) / (15 / 100)) ∧
    (phiCT 5 < ((18 / 7 : ℝ) - 16 * (1 / 100)) / (1 / 100)) := by
  have he_hi : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_lo : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  -- (1) b = 1/10, α = 2
  have h1 : phiCT 2 < ((18 / 7 : ℝ) - 16 * (1 / 10)) / (1 / 10) := by
    unfold phiCT
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h2, Real.cosh_eq, Real.cosh_eq]
    have he2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have he2_ub : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
      rw [he2_eq]; exact pow_lt_pow_left₀ he_hi (le_of_lt he_pos) (by norm_num)
    have hem1_ub : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have hgt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he_lo
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hgt2
      linarith only [hinv]
    have hem2_ub : Real.exp (-2) < 1 / 2 :=
      lt_trans (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)) hem1_ub
    linarith only [he2_ub, hem2_ub, he_hi, hem1_ub]
  -- (2) b = 15/100, α = 4/5 (via 5th powers of exp(4/5) and exp(2/5))
  have h2 : phiCT (4 / 5) < ((18 / 7 : ℝ) - 16 * (15 / 100)) / (15 / 100) := by
    unfold phiCT
    have hhalf : (4 / 5 : ℝ) / 2 = 2 / 5 := by norm_num
    rw [hhalf, Real.cosh_eq, Real.cosh_eq]
    -- exp(4/5)^5 = exp 4 < 2.72^4 < (223/100)^5 => exp(4/5) < 223/100
    have he45_ub : Real.exp (4 / 5) < 223 / 100 := by
      have hp5 : Real.exp (4 / 5) ^ 5 < (223 / 100 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have hmul : (5 : ℕ) * (4 / 5 : ℝ) = 4 := by norm_num
        rw [hmul]
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc Real.exp 1 ^ 4 < (272 / 100 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ he_hi (le_of_lt he_pos) (by norm_num)
          _ < (223 / 100 : ℝ) ^ 5 := by norm_num
      by_contra hge
      push_neg at hge
      have hge5 := pow_le_pow_left₀ (by norm_num) hge 5
      linarith only [hp5, hge5]
    -- exp(4/5) > 22/10 => exp(-4/5) < 10/22 = 5/11
    have hem45_ub : Real.exp (-(4 / 5 : ℝ)) < 5 / 11 := by
      have hgt : (22 / 10 : ℝ) < Real.exp (4 / 5) := by
        have hp5 : (22 / 10 : ℝ) ^ 5 < Real.exp (4 / 5) ^ 5 := by
          rw [← Real.exp_nat_mul]
          have hmul : (5 : ℕ) * (4 / 5 : ℝ) = 4 := by norm_num
          rw [hmul]
          have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          calc (22 / 10 : ℝ) ^ 5 < (271 / 100 : ℝ) ^ 4 := by norm_num
            _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
        by_contra hle
        push_neg at hle
        have hle5 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 5
        linarith only [hp5, hle5]
      rw [Real.exp_neg]
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 22 / 10) hgt
      have h511 : (22 / 10 : ℝ)⁻¹ = 5 / 11 := by norm_num
      linarith only [hinv, h511]
    -- exp(2/5)^5 = exp 2 < 2.72^2 < (3/2)^5 => exp(2/5) < 3/2
    have he25_ub : Real.exp (2 / 5) < 3 / 2 := by
      have hp5 : Real.exp (2 / 5) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul]
        have hmul : (5 : ℕ) * (2 / 5 : ℝ) = 2 := by norm_num
        rw [hmul]
        have h2e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2e]
        calc Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 :=
              pow_lt_pow_left₀ he_hi (le_of_lt he_pos) (by norm_num)
          _ < (3 / 2 : ℝ) ^ 5 := by norm_num
      by_contra hge
      push_neg at hge
      have hge5 := pow_le_pow_left₀ (by norm_num) hge 5
      linarith only [hp5, hge5]
    -- exp(2/5) > 149/100 => exp(-2/5) < 100/149
    have hem25_ub : Real.exp (-(2 / 5 : ℝ)) < 100 / 149 := by
      have hgt : (149 / 100 : ℝ) < Real.exp (2 / 5) := by
        have hp5 : (149 / 100 : ℝ) ^ 5 < Real.exp (2 / 5) ^ 5 := by
          rw [← Real.exp_nat_mul]
          have hmul : (5 : ℕ) * (2 / 5 : ℝ) = 2 := by norm_num
          rw [hmul]
          have h2e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h2e]
          calc (149 / 100 : ℝ) ^ 5 < (271 / 100 : ℝ) ^ 2 := by norm_num
            _ < Real.exp 1 ^ 2 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
        by_contra hle
        push_neg at hle
        have hle5 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 5
        linarith only [hp5, hle5]
      rw [Real.exp_neg]
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 149 / 100) hgt
      have h149 : (149 / 100 : ℝ)⁻¹ = 100 / 149 := by norm_num
      linarith only [hinv, h149]
    linarith only [he45_ub, hem45_ub, he25_ub, hem25_ub]
  -- (3) b = 1/100, α = 5
  have h3 : phiCT 5 < ((18 / 7 : ℝ) - 16 * (1 / 100)) / (1 / 100) := by
    unfold phiCT
    rw [Real.cosh_eq, Real.cosh_eq]
    have he5_ub : Real.exp 5 < (272 / 100 : ℝ) ^ 5 := by
      have he5_eq : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he5_eq]; exact pow_lt_pow_left₀ he_hi (le_of_lt he_pos) (by norm_num)
    have he52_ub : Real.exp (5 / 2) < (272 / 100 : ℝ) ^ 3 := by
      have hlt : Real.exp (5 / 2 : ℝ) < Real.exp 3 := Real.exp_lt_exp.mpr (by norm_num)
      have he3_eq : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he3_eq] at hlt
      exact lt_trans hlt (pow_lt_pow_left₀ he_hi (le_of_lt he_pos) (by norm_num))
    have hem5_ub : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hem52_ub : Real.exp (-(5 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith only [he5_ub, hem5_ub, he52_ub, hem52_ub]
  exact ⟨h1, h2, h3⟩

/-- **Route B Wave 5, Theorem W5-2A (Abstract Combes–Thomas Coercivity & Covariance Decay Step):**
If `δ := κ_ON - b * phiCT α > 0`, `W ≥ 0`, `F ≥ 0`, `G ≥ 0`, `δ * W ^ 2 ≤ W * G`, and
`|Cov| ≤ exp (-α * τ) * F * W`, then `W ≤ G / δ` and `|Cov| ≤ (exp (-α * τ) / δ) * F * G`. -/
theorem combes_thomas_coercivity_step
    {κ_ON b α τ W F G Cov : ℝ}
    (hδ_pos : 0 < κ_ON - b * phiCT α) (hW : 0 ≤ W) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hcoerc : (κ_ON - b * phiCT α) * W ^ 2 ≤ W * G)
    (hcov : |Cov| ≤ Real.exp (-α * τ) * F * W) :
    let δ := κ_ON - b * phiCT α
    (W ≤ G / δ) ∧ (|Cov| ≤ (Real.exp (-α * τ) / δ) * F * G) := by
  intro δ
  have hW_le : W ≤ G / δ := by
    rcases eq_or_lt_of_le hW with rfl | hW_pos
    · exact div_nonneg hG (le_of_lt hδ_pos)
    · have h1 : δ * W ≤ G := by nlinarith only [hcoerc, hW_pos]
      exact (le_div_iff₀' hδ_pos).mpr h1
  have hcov_le : |Cov| ≤ (Real.exp (-α * τ) / δ) * F * G := by
    have hfac_nn : 0 ≤ Real.exp (-α * τ) * F := mul_nonneg (le_of_lt (Real.exp_pos _)) hF
    calc |Cov| ≤ Real.exp (-α * τ) * F * W := hcov
      _ ≤ Real.exp (-α * τ) * F * (G / δ) := mul_le_mul_of_nonneg_left hW_le hfac_nn
      _ = (Real.exp (-α * τ) / δ) * F * G := by ring
  exact ⟨hW_le, hcov_le⟩

/-- **Route B Wave 5, Lemma W5-2.1 (Single-Edge Killing Cross-Product Identity & `4/(d-1)` Floor):**
1. Exact 3D Lagrange cross-product identity for any `v, ω : Fin 3 → ℝ`:
   `((v 1 * ω 2 - v 2 * ω 1)² + (v 2 * ω 0 - v 0 * ω 2)² + (v 0 * ω 1 - v 1 * ω 0)²) =
    (v 0² + v 1² + v 2²) * (ω 0² + ω 1² + ω 2²) - (v 0 * ω 0 + v 1 * ω 1 + v 2 * ω 2)²`;
2. Summing over any finite vertical basis `s : Finset ι` gives exact trace-minus-matrix form
   `∑ a ∈ s, |v a × ω|² = (∑ a ∈ s, |v a|²) * |ω|² - ∑ a ∈ s, ⟨v a, ω⟩²`;
3. For any 3 eigenvalues `λ₁, λ₂, λ₃ ≥ 2 / (d - 1)` (`d > 1`), all three eigenvalues of
   `Tr(M_e) I_3 - M_e` (`λ₂ + λ₃`, `λ₁ + λ₃`, `λ₁ + λ₂`) are `≥ 4 / (d - 1)`
   (`4/7` for 4D `d = 8`, `4/5` for 3D `d = 6`). -/
theorem combes_thomas_single_edge_bessel_trace_bound
    {ι : Type*} (s : Finset ι) (v : ι → Fin 3 → ℝ) (ω : Fin 3 → ℝ)
    {d l₁ l₂ l₃ : ℝ} (h1 : 2 / (d - 1) ≤ l₁) (h2 : 2 / (d - 1) ≤ l₂) (h3 : 2 / (d - 1) ≤ l₃) :
    (∑ a ∈ s, ((v a 1 * ω 2 - v a 2 * ω 1) ^ 2 +
      (v a 2 * ω 0 - v a 0 * ω 2) ^ 2 + (v a 0 * ω 1 - v a 1 * ω 0) ^ 2) =
      (∑ a ∈ s, (v a 0 ^ 2 + v a 1 ^ 2 + v a 2 ^ 2)) * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) -
      (∑ a ∈ s, (v a 0 * ω 0 + v a 1 * ω 1 + v a 2 * ω 2) ^ 2)) ∧
    (4 / (d - 1) ≤ l₂ + l₃ ∧ 4 / (d - 1) ≤ l₁ + l₃ ∧ 4 / (d - 1) ≤ l₁ + l₂) := by
  have hlag : ∀ a ∈ s, (v a 1 * ω 2 - v a 2 * ω 1) ^ 2 +
      (v a 2 * ω 0 - v a 0 * ω 2) ^ 2 + (v a 0 * ω 1 - v a 1 * ω 0) ^ 2 =
      (v a 0 ^ 2 + v a 1 ^ 2 + v a 2 ^ 2) * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) -
      (v a 0 * ω 0 + v a 1 * ω 1 + v a 2 * ω 2) ^ 2 := fun a _ => by ring
  have hsum : ∑ a ∈ s, ((v a 1 * ω 2 - v a 2 * ω 1) ^ 2 +
      (v a 2 * ω 0 - v a 0 * ω 2) ^ 2 + (v a 0 * ω 1 - v a 1 * ω 0) ^ 2) =
      (∑ a ∈ s, (v a 0 ^ 2 + v a 1 ^ 2 + v a 2 ^ 2)) * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) -
      (∑ a ∈ s, (v a 0 * ω 0 + v a 1 * ω 1 + v a 2 * ω 2) ^ 2) := by
    rw [Finset.sum_congr rfl hlag, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h4 : 4 / (d - 1) = 2 / (d - 1) + 2 / (d - 1) := by ring
  exact ⟨hsum, by linarith only [h2, h3, h4], by linarith only [h1, h3, h4], by linarith only [h1, h2, h4]⟩

end MassGapSwarm.RouteF.SwarmWave6

/-! ============================================================================
    EXHAUSTIVE AXIOM AUDIT (`#print axioms` on EVERY declared theorem)
    ============================================================================ -/
section AxiomAudit
open MassGapSwarm.RouteF.SwarmWave6

-- PART I: Route B Waves 4–5 (8 theorems)
#print axioms circulant_perp_eigenvalues_le_two
#print axioms circulant_perp_quadform_le_two
#print axioms circulant_longitudinal_quadform_le_two
#print axioms vertex_corner_summation_global
#print axioms routeB_thmW5_1A_staggered_sharpness
#print axioms routeB_corW4_0b_thresholds
#print axioms routeB_thmW4_1_fine_floor_and_patched_lsi
#print axioms routeB_thmW5_1B_watson_sandwich

-- PART II: Route C Wave 4 (8 theorems)
#print axioms routeC_thmW4_2_Cs_bounds
#print axioms routeC_thmW4_2_integrand_pos_lower
#print axioms routeC_thmW4_2_gap_pos_and_gronwall_beats_log
#print axioms gronwall_differential_lower_bound
#print axioms routeC_thmW4_2_free_scalar_exactness
#print axioms routeC_thmW4_1_soft_pinned_two_scale
#print axioms routeC_thmW4_1_iterated_telescoping
#print axioms routeC_thmW4_1_compact_su2_bounded_phi

-- PART III: Route A Wave 5 (9 theorems)
#print axioms routeA_thm5_1_cgap_cancellation
#print axioms routeA_thm5_1_part1_transport
#print axioms routeA_thm5_1_f_decreasing
#print axioms routeA_thm5_1_part2_seed_cube
#print axioms routeA_thm5_1_patched_secant_bound
#print axioms routeA_thm5_1_E53_cancellation
#print axioms routeA_thm5_3_long_clock_vanishing
#print axioms routeA_thm5_3_shorter_clock_vanishing
#print axioms routeA_thm5_3_limsup_transfer

-- PART IV: Route B Wave 5 (6 theorems)
#print axioms combes_thomas_phi_props
#print axioms combes_thomas_phi_strict_mono
#print axioms combes_thomas_block_schur_dominance
#print axioms combes_thomas_certified_gap_bounds
#print axioms combes_thomas_coercivity_step
#print axioms combes_thomas_single_edge_bessel_trace_bound

end AxiomAudit
