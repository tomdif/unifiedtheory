/-
  SwarmWave32_B18.lean
  Agent 6 (Route F) — Formal Lean 4.28.0 Certification of Route B Wave 18 (`B18-1..B18-8`)
  with Route E Wave 41's exact refinements (`Patch B18-1`, integer `B18-2`, `(13 - √30)/14 > 1/2`).

  Source reports (ALL 8 GREEN-LIT in `AUDIT_WAVE18B_HEAT_KERNEL_0642_HORMANDER.md`):
    - `route_b_affinity/WAVE18_PILLAR4_HEAT_KERNEL_W2_AND_3D_PINNED_SLICE_L1.md` §6
    - `route_e_redteam/AUDIT_WAVE18B_HEAT_KERNEL_0642_HORMANDER.md` (`Patch B18-1`)

  Strict Standards:
    - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings.
    - Every theorem audited via `#print axioms` strictly on `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace SwarmWave32B18

open Real BigOperators

/-- **Core B18-1 (Heat-Kernel Casimir Suppression Ratio):**
    For all `b > 0`, `exp(-1 / (2*b)) / exp(-3 / (2*b)) = exp(1 / b) > 1`;
    at `b = 642/1000`, `1/b = 500/321 > 3/2`, and `exp(1/b) > exp(3/2) > 4`. -/
theorem routeB_w18_casimir_suppression_ratio :
    (∀ b : ℝ, 0 < b →
      Real.exp (-1 / (2 * b)) / Real.exp (-3 / (2 * b)) = Real.exp (1 / b) ∧
      1 < Real.exp (1 / b)) ∧
    ((1 : ℚ) / (642 / 1000) = 500 / 321) ∧
    ((3 : ℚ) / 2 < 500 / 321) ∧
    ((4 : ℝ) < Real.exp (1 / ((642 : ℝ) / 1000))) := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · intro b hb
    have hdiv : Real.exp (-1 / (2 * b)) / Real.exp (-3 / (2 * b)) = Real.exp (1 / b) := by
      rw [← Real.exp_sub]
      congr 1
      field_simp [ne_of_gt hb]
      ring
    exact ⟨hdiv, Real.one_lt_exp_iff.mpr (div_pos one_pos hb)⟩
  · have h32 : (3 / 2 : ℝ) < 1 / ((642 : ℝ) / 1000) := by norm_num
    have hsum : (∑ i ∈ Finset.range 5, (3 / 2 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp (3 / 2 : ℝ) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 5
    have hnum : (4 : ℝ) < ∑ i ∈ Finset.range 5, (3 / 2 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_trans (lt_of_lt_of_le hnum hsum) (Real.exp_lt_exp.mpr h32)

/-- **Core B18-2 (Exact Peter–Weyl Difference-Laplacian Coercivity & `15` Floor, in `ℤ`):**
    Stated in `ℤ` (avoiding `ℕ` truncated subtraction per Route E W41):
    for all `k₀, k₁, kR : ℤ` with `0 ≤ k₀, 0 ≤ k₁, 0 ≤ kR ≤ k₀ + k₁`,
      `2*k₀*(k₀+2) + 2*k₁*(k₁+2) - kR*(kR+2) ≥ (k₀ - k₁)² + 2*(k₀ + k₁)`,
    and whenever `max k₀ k₁ ≥ 4`, `(k₀ - k₁)² + 2*(k₀ + k₁) ≥ 15`, attained at `(4, 3, 7)` and `(3, 4, 7)`. -/
theorem routeB_w18_peter_weyl_diff_laplacian_floor_15 :
    (∀ k0 k1 kR : ℤ, 0 ≤ k0 → 0 ≤ k1 → 0 ≤ kR → kR ≤ k0 + k1 →
      (k0 - k1) ^ 2 + 2 * (k0 + k1) ≤ 2 * k0 * (k0 + 2) + 2 * k1 * (k1 + 2) - kR * (kR + 2)) ∧
    (∀ k0 k1 : ℤ, 0 ≤ k0 → 0 ≤ k1 → 4 ≤ max k0 k1 →
      15 ≤ (k0 - k1) ^ 2 + 2 * (k0 + k1)) ∧
    (2 * (4 : ℤ) * (4 + 2) + 2 * 3 * (3 + 2) - 7 * (7 + 2) = 15) ∧
    (2 * (3 : ℤ) * (3 + 2) + 2 * 4 * (4 + 2) - 7 * (7 + 2) = 15) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro k0 k1 kR _ _ hkR0 hkRle
    have hsq : kR * (kR + 2) ≤ (k0 + k1) * (k0 + k1 + 2) := by nlinarith
    nlinarith
  · intro k0 k1 _ _ hmax
    rcases le_max_iff.mp hmax with h0 | h1
    · nlinarith [sq_nonneg (k1 - (k0 - 1))]
    · nlinarith [sq_nonneg (k0 - (k1 - 1))]

/-- **Core B18-3 (Exact Unitary Witten Potential Lower Bound on `S³ × S³`):**
    For all `r₀, r₁ ≥ 0` and unit vectors `(U₀₀, U₀₁, U₀₂, U₀₃), (U₁₀, U₁₁, U₁₂, U₁₃) ∈ S³`,
    the Witten difference potential equals `(1/4) |r₀ U⃗₀ - r₁ U⃗₁|² - (3/2)(r₀ U₀₀ + r₁ U₁₀)`
    and is bounded below by `-(3/2)(r₀ + r₁)`. -/
theorem routeB_w18_unitary_witten_potential_lower_bound
    (r0 r1 U00 U01 U02 U03 U10 U11 U12 U13 : ℝ)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (hS0 : U00 ^ 2 + U01 ^ 2 + U02 ^ 2 + U03 ^ 2 = 1)
    (hS1 : U10 ^ 2 + U11 ^ 2 + U12 ^ 2 + U13 ^ 2 = 1) :
    (r0 ^ 2 / 4) * (1 - U00 ^ 2) + (r1 ^ 2 / 4) * (1 - U10 ^ 2)
      - (1 / 2) * r0 * r1 * (U01 * U11 + U02 * U12 + U03 * U13)
      - (3 / 2) * (r0 * U00 + r1 * U10)
    = (1 / 4) * ((r0 * U01 - r1 * U11) ^ 2 + (r0 * U02 - r1 * U12) ^ 2 + (r0 * U03 - r1 * U13) ^ 2)
      - (3 / 2) * (r0 * U00 + r1 * U10) ∧
    -(3 / 2) * (r0 + r1) ≤
      (r0 ^ 2 / 4) * (1 - U00 ^ 2) + (r1 ^ 2 / 4) * (1 - U10 ^ 2)
      - (1 / 2) * r0 * r1 * (U01 * U11 + U02 * U12 + U03 * U13)
      - (3 / 2) * (r0 * U00 + r1 * U10) := by
  have heq :
      (r0 ^ 2 / 4) * (1 - U00 ^ 2) + (r1 ^ 2 / 4) * (1 - U10 ^ 2)
        - (1 / 2) * r0 * r1 * (U01 * U11 + U02 * U12 + U03 * U13)
        - (3 / 2) * (r0 * U00 + r1 * U10)
      = (1 / 4) * ((r0 * U01 - r1 * U11) ^ 2 + (r0 * U02 - r1 * U12) ^ 2 + (r0 * U03 - r1 * U13) ^ 2)
        - (3 / 2) * (r0 * U00 + r1 * U10) := by
    have h0 : 1 - U00 ^ 2 = U01 ^ 2 + U02 ^ 2 + U03 ^ 2 := by linarith
    have h1 : 1 - U10 ^ 2 = U11 ^ 2 + U12 ^ 2 + U13 ^ 2 := by linarith
    rw [h0, h1]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hU00 : U00 ≤ 1 := by nlinarith [sq_nonneg U01, sq_nonneg U02, sq_nonneg U03]
  have hU10 : U10 ≤ 1 := by nlinarith [sq_nonneg U11, sq_nonneg U12, sq_nonneg U13]
  have hsq : 0 ≤ (1 / 4 : ℝ) *
      ((r0 * U01 - r1 * U11) ^ 2 + (r0 * U02 - r1 * U12) ^ 2 + (r0 * U03 - r1 * U13) ^ 2) := by
    positivity
  nlinarith

/-- **Core B18-4 (3-Line Hörmander–WCS Opposite-Pair Convex Splitting — WITH `Patch B18-1`!):**
    Applies Route E Wave 41's exact sharper LHS `M(|a|² + |b|²) - 2⟨a, b⟩ = (M - 1)(|a|² + |b|²) + |a - b|²`
    in arbitrary dimension `n`:
      `M(|a|² + |b|²) - 2⟨a, b⟩`
      `= t|a - b|² + (M - t - (1 - t)γ)|a|² + (M - t - (1 - t)/γ)|b|² + (1 - t)|√γ a - b/√γ|²`
      `≥ t|a - b|² + (M - t - (1 - t)γ)|a|² + (M - t - (1 - t)/γ)|b|²`
    for all `t ∈ [0, 1]`, `γ > 0`, and `M ∈ ℝ`. -/
theorem routeB_w18_hormander_wcs_opposite_pair_splitting
    {n : ℕ} (M t γ : ℝ) (ht1 : t ≤ 1) (hγ : 0 < γ) (a b : Fin n → ℝ) :
    ((M - 1) * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) + ∑ i, (a i - b i) ^ 2 =
      M * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) - 2 * ∑ i, a i * b i) ∧
    (M * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) - 2 * ∑ i, a i * b i =
      t * ∑ i, (a i - b i) ^ 2 +
      (M - t - (1 - t) * γ) * ∑ i, a i ^ 2 +
      (M - t - (1 - t) / γ) * ∑ i, b i ^ 2 +
      (1 - t) * ∑ i, (Real.sqrt γ * a i - b i / Real.sqrt γ) ^ 2) ∧
    (t * ∑ i, (a i - b i) ^ 2 +
      (M - t - (1 - t) * γ) * ∑ i, a i ^ 2 +
      (M - t - (1 - t) / γ) * ∑ i, b i ^ 2 ≤
      M * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) - 2 * ∑ i, a i * b i) := by
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ)
  have hsγ_ne : Real.sqrt γ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hγ)
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hdiff_sum : ∑ i, (a i - b i) ^ 2 = ∑ i, a i ^ 2 + ∑ i, b i ^ 2 - 2 * ∑ i, a i * b i := by
    calc ∑ i, (a i - b i) ^ 2
        = ∑ i, (a i ^ 2 + b i ^ 2 - 2 * (a i * b i)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, a i ^ 2 + ∑ i, b i ^ 2 - 2 * ∑ i, a i * b i := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hid1 : (M - 1) * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) + ∑ i, (a i - b i) ^ 2 =
      M * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) - 2 * ∑ i, a i * b i := by
    rw [hdiff_sum]; ring
  have hsos_sum : ∑ i, (Real.sqrt γ * a i - b i / Real.sqrt γ) ^ 2 =
      γ * ∑ i, a i ^ 2 + (1 / γ) * ∑ i, b i ^ 2 - 2 * ∑ i, a i * b i := by
    have hpt : ∀ i, (Real.sqrt γ * a i - b i / Real.sqrt γ) ^ 2 =
        γ * a i ^ 2 + (1 / γ) * b i ^ 2 - 2 * (a i * b i) := by
      intro i
      field_simp [hsγ_ne, hγ_ne]
      rw [hsqγ]
      ring
    calc ∑ i, (Real.sqrt γ * a i - b i / Real.sqrt γ) ^ 2
        = ∑ i, (γ * a i ^ 2 + (1 / γ) * b i ^ 2 - 2 * (a i * b i)) :=
            Finset.sum_congr rfl fun i _ => hpt i
      _ = γ * ∑ i, a i ^ 2 + (1 / γ) * ∑ i, b i ^ 2 - 2 * ∑ i, a i * b i := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum]
  have hid2 : M * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) - 2 * ∑ i, a i * b i =
      t * ∑ i, (a i - b i) ^ 2 +
      (M - t - (1 - t) * γ) * ∑ i, a i ^ 2 +
      (M - t - (1 - t) / γ) * ∑ i, b i ^ 2 +
      (1 - t) * ∑ i, (Real.sqrt γ * a i - b i / Real.sqrt γ) ^ 2 := by
    rw [hdiff_sum, hsos_sum]
    ring
  refine ⟨hid1, hid2, ?_⟩
  rw [hid2]
  have hrem : 0 ≤ (1 - t) * ∑ i, (Real.sqrt γ * a i - b i / Real.sqrt γ) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

/-- **Core B18-5 (Exact Positive-Kernel Identity & Loewner Quadratic-Form Midpoint Bound):**
    (1) Genuine `HasDerivAt`: for `K, K', K'' : ℝ → ℝ` with `K(x) > 0, K''(x) ≥ 0`,
        `(K'/K)'(x) = K''(x)/K(x) - (K'(x)/K(x))²` and `(K'/K)'(x) + (K'(x)/K(x))² = K''(x)/K(x) ≥ 0`;
    (2) Exact Loewner midpoint symmetrization: if `w_min * q(v) ≤ q_μ(v) ≤ F * q(v)`,
        then `-s_hw * q(v) ≤ q_μ(v) - s_mid * q(v) ≤ s_hw * q(v)` with
        `s_mid = (F + w_min)/2`, `s_hw = (F - w_min)/2`. -/
theorem routeB_w18_positive_kernel_and_loewner_midpoint :
    (∀ (K K' K'' : ℝ → ℝ) (x : ℝ),
      HasDerivAt K (K' x) x → HasDerivAt K' (K'' x) x → 0 < K x → 0 ≤ K'' x →
      HasDerivAt (fun s => K' s / K s) (K'' x / K x - (K' x / K x) ^ 2) x ∧
      (K'' x / K x - (K' x / K x) ^ 2) + (K' x / K x) ^ 2 = K'' x / K x ∧
      0 ≤ K'' x / K x) ∧
    (∀ {V : Type*} (q qμ : V → ℝ) (wmin F : ℝ),
      (∀ v, wmin * q v ≤ qμ v ∧ qμ v ≤ F * q v) →
      let smid := (F + wmin) / 2
      let shw  := (F - wmin) / 2
      ∀ v, -shw * q v ≤ qμ v - smid * q v ∧ qμ v - smid * q v ≤ shw * q v) := by
  refine ⟨?_, ?_⟩
  · intro K K' K'' x hK hK' hKpos hK''
    have hKne : K x ≠ 0 := ne_of_gt hKpos
    have hd := hK'.div hK hKne
    have hd' : HasDerivAt (fun s => K' s / K s) (K'' x / K x - (K' x / K x) ^ 2) x := by
      convert hd using 1
      field_simp [hKne]
    exact ⟨hd', by ring, div_nonneg hK'' (le_of_lt hKpos)⟩
  · intro V q qμ wmin F hbound smid shw v
    rcases hbound v with ⟨hlo, hhi⟩
    dsimp only [smid, shw]
    constructor <;> linarith

/-- **Core B18-6 (Exact Symmetric-Frobenius & Rank-1 `T_quad` Algebraic Norm Bounds):**
    For all unit vectors `w, u ∈ ℝ⁴` (`∑ wᵢ² = 1`, `∑ uᵢ² = 1`), with `Mᵢⱼ = (wᵢ uⱼ + uᵢ wⱼ)/2`:
    (1) `‖M‖_F² = (1 + (w · u)²) / 2 ≤ 1`;
    (2) Off-block Frobenius `‖M_odd‖_F² = 2 ((M 0 2)² + (M 0 3)² + (M 1 2)² + (M 1 3)²) ≤ 1/2`;
    (3) 4-vector bound `w₀² u₀² + (1/2)(w₀ u₁ + w₁ u₀)² + w₁² u₁² + (w₂ u₂ + w₃ u₃)² ≤ 1`. -/
theorem routeB_w18_symm_frobenius_and_rank1_tquad_norms
    (w0 w1 w2 w3 u0 u1 u2 u3 : ℝ)
    (hw : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1) :
    let m := fun (a b c d : ℝ) => (a * d + c * b) / 2
    (m w0 w0 u0 u0 ^ 2 + m w0 w1 u0 u1 ^ 2 + m w0 w2 u0 u2 ^ 2 + m w0 w3 u0 u3 ^ 2 +
     m w1 w0 u1 u0 ^ 2 + m w1 w1 u1 u1 ^ 2 + m w1 w2 u1 u2 ^ 2 + m w1 w3 u1 u3 ^ 2 +
     m w2 w0 u2 u0 ^ 2 + m w2 w1 u2 u1 ^ 2 + m w2 w2 u2 u2 ^ 2 + m w2 w3 u2 u3 ^ 2 +
     m w3 w0 u3 u0 ^ 2 + m w3 w1 u3 u1 ^ 2 + m w3 w2 u3 u2 ^ 2 + m w3 w3 u3 u3 ^ 2 =
       (1 + (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ 2) / 2) ∧
    ((1 + (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ 2) / 2 ≤ 1) ∧
    (2 * (m w0 w2 u0 u2 ^ 2 + m w0 w3 u0 u3 ^ 2 + m w1 w2 u1 u2 ^ 2 + m w1 w3 u1 u3 ^ 2) ≤ 1 / 2) ∧
    (w0 ^ 2 * u0 ^ 2 + (1 / 2) * (w0 * u1 + w1 * u0) ^ 2 + w1 ^ 2 * u1 ^ 2 + (w2 * u2 + w3 * u3) ^ 2 ≤ 1) := by
  dsimp only
  have hid :
      ((w0 * u0 + u0 * w0) / 2) ^ 2 + ((w0 * u1 + u0 * w1) / 2) ^ 2 +
      ((w0 * u2 + u0 * w2) / 2) ^ 2 + ((w0 * u3 + u0 * w3) / 2) ^ 2 +
      ((w1 * u0 + u1 * w0) / 2) ^ 2 + ((w1 * u1 + u1 * w1) / 2) ^ 2 +
      ((w1 * u2 + u1 * w2) / 2) ^ 2 + ((w1 * u3 + u1 * w3) / 2) ^ 2 +
      ((w2 * u0 + u2 * w0) / 2) ^ 2 + ((w2 * u1 + u2 * w1) / 2) ^ 2 +
      ((w2 * u2 + u2 * w2) / 2) ^ 2 + ((w2 * u3 + u2 * w3) / 2) ^ 2 +
      ((w3 * u0 + u3 * w0) / 2) ^ 2 + ((w3 * u1 + u3 * w1) / 2) ^ 2 +
      ((w3 * u2 + u3 * w2) / 2) ^ 2 + ((w3 * u3 + u3 * w3) / 2) ^ 2 =
      (1 + (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ 2) / 2 := by
    have hprod : (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = 1 := by
      rw [hw, hu]; norm_num
    linear_combination (1 / 2 : ℝ) * hprod
  have hcs_full : (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ 2 ≤ 1 := by
    have hlag :
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2)
        - (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ 2 =
        (w0 * u1 - w1 * u0) ^ 2 + (w0 * u2 - w2 * u0) ^ 2 + (w0 * u3 - w3 * u0) ^ 2 +
        (w1 * u2 - w2 * u1) ^ 2 + (w1 * u3 - w3 * u1) ^ 2 + (w2 * u3 - w3 * u2) ^ 2 := by ring
    rw [hw, hu] at hlag
    linarith only [hlag, sq_nonneg (w0 * u1 - w1 * u0), sq_nonneg (w0 * u2 - w2 * u0),
               sq_nonneg (w0 * u3 - w3 * u0), sq_nonneg (w1 * u2 - w2 * u1),
               sq_nonneg (w1 * u3 - w3 * u1), sq_nonneg (w2 * u3 - w3 * u2)]
  have hodd : 2 * (((w0 * u2 + u0 * w2) / 2) ^ 2 + ((w0 * u3 + u0 * w3) / 2) ^ 2 +
      ((w1 * u2 + u1 * w2) / 2) ^ 2 + ((w1 * u3 + u1 * w3) / 2) ^ 2) ≤ 1 / 2 := by
    set a := Real.sqrt (w0 ^ 2 + w1 ^ 2)
    set b := Real.sqrt (w2 ^ 2 + w3 ^ 2)
    set c := Real.sqrt (u0 ^ 2 + u1 ^ 2)
    set d := Real.sqrt (u2 ^ 2 + u3 ^ 2)
    have ha2 : a ^ 2 = w0 ^ 2 + w1 ^ 2 := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = w2 ^ 2 + w3 ^ 2 := Real.sq_sqrt (by positivity)
    have hc2 : c ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt (by positivity)
    have hd2 : d ^ 2 = u2 ^ 2 + u3 ^ 2 := Real.sq_sqrt (by positivity)
    have hcs1 : (w0 * u0 + w1 * u1) ^ 2 ≤ (a * c) ^ 2 := by
      rw [mul_pow, ha2, hc2]
      have h1 : (w0 ^ 2 + w1 ^ 2) * (u0 ^ 2 + u1 ^ 2) - (w0 * u0 + w1 * u1) ^ 2 =
          (w0 * u1 - w1 * u0) ^ 2 := by ring
      linarith only [h1, sq_nonneg (w0 * u1 - w1 * u0)]
    have hcs2 : (w2 * u2 + w3 * u3) ^ 2 ≤ (b * d) ^ 2 := by
      rw [mul_pow, hb2, hd2]
      have h2 : (w2 ^ 2 + w3 ^ 2) * (u2 ^ 2 + u3 ^ 2) - (w2 * u2 + w3 * u3) ^ 2 =
          (w2 * u3 - w3 * u2) ^ 2 := by ring
      linarith only [h2, sq_nonneg (w2 * u3 - w3 * u2)]
    have hcross : (w0 * u0 + w1 * u1) * (w2 * u2 + w3 * u3) ≤ a * b * c * d := by
      have h1 : |w0 * u0 + w1 * u1| ≤ a * c := by
        rw [← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        exact sq_le_sq.mp hcs1
      have h2 : |w2 * u2 + w3 * u3| ≤ b * d := by
        rw [← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        exact sq_le_sq.mp hcs2
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have habs : (w0 * u0 + w1 * u1) * (w2 * u2 + w3 * u3) ≤
          |(w0 * u0 + w1 * u1) * (w2 * u2 + w3 * u3)| := le_abs_self _
      rw [abs_mul] at habs
      have hmul' : a * c * (b * d) = a * b * c * d := by ring
      linarith only [hmul, habs, hmul']
    have h_exp : 2 * (((w0 * u2 + u0 * w2) / 2) ^ 2 + ((w0 * u3 + u0 * w3) / 2) ^ 2 +
        ((w1 * u2 + u1 * w2) / 2) ^ 2 + ((w1 * u3 + u1 * w3) / 2) ^ 2) =
        (1 / 2) * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + 2 * (w0 * u0 + w1 * u1) * (w2 * u2 + w3 * u3)) := by
      rw [ha2, hb2, hc2, hd2]; ring
    rw [h_exp]
    have hab : a ^ 2 + b ^ 2 = 1 := by linarith only [ha2, hb2, hw]
    have hcd : c ^ 2 + d ^ 2 = 1 := by linarith only [hc2, hd2, hu]
    have hadbc : (a * d + b * c) ^ 2 ≤ 1 := by
      have hlag : (a ^ 2 + b ^ 2) * (d ^ 2 + c ^ 2) - (a * d + b * c) ^ 2 = (a * c - b * d) ^ 2 := by ring
      have hprod : (a ^ 2 + b ^ 2) * (d ^ 2 + c ^ 2) = 1 := by rw [hab]; linarith only [hcd]
      linarith only [hlag, hprod, sq_nonneg (a * c - b * d)]
    have hsq_exp : a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + 2 * (a * b * c * d) = (a * d + b * c) ^ 2 := by ring
    linarith only [hcross, hadbc, hsq_exp]
  have h4vec : w0 ^ 2 * u0 ^ 2 + (1 / 2) * (w0 * u1 + w1 * u0) ^ 2 +
      w1 ^ 2 * u1 ^ 2 + (w2 * u2 + w3 * u3) ^ 2 ≤ 1 := by
    have h1 : (1 / 2 : ℝ) * (w0 * u1 + w1 * u0) ^ 2 ≤ w0 ^ 2 * u1 ^ 2 + w1 ^ 2 * u0 ^ 2 := by
      have hd : w0 ^ 2 * u1 ^ 2 + w1 ^ 2 * u0 ^ 2 - (1 / 2 : ℝ) * (w0 * u1 + w1 * u0) ^ 2 =
          (1 / 2 : ℝ) * (w0 * u1 - w1 * u0) ^ 2 := by ring
      linarith only [hd, sq_nonneg (w0 * u1 - w1 * u0)]
    have h2 : (w2 * u2 + w3 * u3) ^ 2 ≤ (w2 ^ 2 + w3 ^ 2) * (u2 ^ 2 + u3 ^ 2) := by
      have hd : (w2 ^ 2 + w3 ^ 2) * (u2 ^ 2 + u3 ^ 2) - (w2 * u2 + w3 * u3) ^ 2 =
          (w2 * u3 - w3 * u2) ^ 2 := by ring
      linarith only [hd, sq_nonneg (w2 * u3 - w3 * u2)]
    have h3 : (w0 ^ 2 + w1 ^ 2) * (u0 ^ 2 + u1 ^ 2) + (w2 ^ 2 + w3 ^ 2) * (u2 ^ 2 + u3 ^ 2) ≤
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by
      have hdiff : (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) -
          ((w0 ^ 2 + w1 ^ 2) * (u0 ^ 2 + u1 ^ 2) + (w2 ^ 2 + w3 ^ 2) * (u2 ^ 2 + u3 ^ 2)) =
          (w0 ^ 2 + w1 ^ 2) * (u2 ^ 2 + u3 ^ 2) + (w2 ^ 2 + w3 ^ 2) * (u0 ^ 2 + u1 ^ 2) := by ring
      have hnn : 0 ≤ (w0 ^ 2 + w1 ^ 2) * (u2 ^ 2 + u3 ^ 2) + (w2 ^ 2 + w3 ^ 2) * (u0 ^ 2 + u1 ^ 2) := by
        positivity
      linarith only [hdiff, hnn]
    rw [hw, hu] at h3
    have hsum : w0 ^ 2 * u0 ^ 2 + (w0 ^ 2 * u1 ^ 2 + w1 ^ 2 * u0 ^ 2) + w1 ^ 2 * u1 ^ 2 =
        (w0 ^ 2 + w1 ^ 2) * (u0 ^ 2 + u1 ^ 2) := by ring
    linarith only [h1, h2, h3, hsum]
  exact ⟨hid, by linarith only [hcs_full], hodd, h4vec⟩

/-- **Core B18-7 (Rank-Free Courant–Fischer `λ₂(S) > 0` Inertia Lemma):**
    If `S ∈ ℝ^{m×m}` and `Q ∈ ℝ^{m×(m-1)}` (`m ≥ 1`) satisfy `yᵀ Qᵀ S Q y > 0` for all `y ≠ 0`,
    then:
    (1) `Q.mulVec` is injective (full column rank `m - 1`);
    (2) Every 2-dimensional subspace `W ≤ ℝᵐ` (`finrank W ≥ 2`) contains a nonzero vector `w ∈ W`
        with `wᵀ S w > 0` (hence `S` has at most ONE non-positive eigenvalue: `λ₂(S) > 0`!). -/
theorem routeB_w18_rank_free_courant_fischer_lambda2_pos
    {m : ℕ} (hm : 1 ≤ m)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (hpd : ∀ y : Fin (m - 1) → ℝ, y ≠ 0 → 0 < dotProduct (Q.mulVec y) (S.mulVec (Q.mulVec y))) :
    Function.Injective Q.mulVec ∧
    (∀ W : Submodule ℝ (Fin m → ℝ), 2 ≤ Module.finrank ℝ W →
      ∃ w ∈ W, w ≠ 0 ∧ 0 < dotProduct w (S.mulVec w)) := by
  let f : (Fin (m - 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' Q
  have hinj_f : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hy0
    have hpos := hpd y hy0
    have hq0 : Q.mulVec y = 0 := hy
    rw [hq0] at hpos
    simp at hpos
  refine ⟨hinj_f, ?_⟩
  intro W hW
  have hrank_R : Module.finrank ℝ (LinearMap.range f) = m - 1 := by
    rw [LinearMap.finrank_range_of_inj hinj_f, Module.finrank_fin_fun]
  have hsup_le : Module.finrank ℝ ↥(LinearMap.range f ⊔ W) ≤ m := by
    have hle := Submodule.finrank_le (LinearMap.range f ⊔ W)
    simpa [Module.finrank_fin_fun] using hle
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) W
  have hinf_pos : 0 < Module.finrank ℝ ↥(LinearMap.range f ⊓ W) := by omega
  have hne_bot : LinearMap.range f ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hw_mem with ⟨⟨y, hy_eq⟩, hwW⟩
  have hy0 : y ≠ 0 := by
    intro h0
    apply hw0
    rw [← hy_eq, h0, map_zero]
  refine ⟨w, hwW, hw0, ?_⟩
  have hw_eq : w = Q.mulVec y := hy_eq.symm
  rw [hw_eq]
  exact hpd y hy0

/-- **Core B18-8 (Obstruction W18-3A & 3D `K₆` Algebraic Identities):**
    Certifies:
    (1) Exact triple partition `6³ = 36 + 60 + 120` (linear + 2-spin + 3-spin on `N(e)`);
    (2) At `g = 1/8, w₇ = 1 / (1 - g) = 8/7, a = 1 - 3 * g * w₇ = 4/7`:
        exact algebraic closed form `l_inv = (13 - √30) / 14`,
        strict domination `l_inv > 1/2 = 2*(1 - 6g)` (`↔ 36 > 30`),
        and `l_inv / (1 - 6g) > 2149 / 1000` (`> 2.149×` 4-pair block-Glauber!). -/
theorem routeB_w18_obstruction_w18_3a_and_k6_algebra :
    ((6 : ℕ) ^ 3 = 36 + 60 + 120) ∧
    (let g : ℝ := 1 / 8
     let w7 : ℝ := 1 / (1 - g)
     let a : ℝ := 1 - 3 * g * w7
     let linv : ℝ := 1 - 6 * g - 6 * w7 * g ^ 2 +
       (1 / 2) * (1 + a - Real.sqrt ((1 - a) ^ 2 + 24 * w7 * g ^ 2))
     linv = (13 - Real.sqrt 30) / 14 ∧
     (1 / 2 : ℝ) < linv ∧
     (2 * (1 - 6 * g) = 1 / 2) ∧
     ((2149 : ℝ) / 1000 < linv / (1 - 6 * g))) := by
  refine ⟨by norm_num, ?_⟩
  dsimp only
  have hsqrt30_eq : Real.sqrt ((1 - (1 - 3 * (1 / 8 : ℝ) * (1 / (1 - 1 / 8)))) ^ 2 +
      24 * (1 / (1 - 1 / 8)) * (1 / 8) ^ 2) = Real.sqrt 30 / 7 := by
    have harg : (1 - (1 - 3 * (1 / 8 : ℝ) * (1 / (1 - 1 / 8)))) ^ 2 +
        24 * (1 / (1 - 1 / 8)) * (1 / 8) ^ 2 = (30 : ℝ) / 49 := by norm_num
    rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 30)]
    have h49 : Real.sqrt (49 : ℝ) = 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h49]
  have hlinv :
      1 - 6 * (1 / 8 : ℝ) - 6 * (1 / (1 - 1 / 8)) * (1 / 8) ^ 2 +
        (1 / 2) * (1 + (1 - 3 * (1 / 8) * (1 / (1 - 1 / 8))) -
          Real.sqrt ((1 - (1 - 3 * (1 / 8) * (1 / (1 - 1 / 8)))) ^ 2 +
            24 * (1 / (1 - 1 / 8)) * (1 / 8) ^ 2)) = (13 - Real.sqrt 30) / 14 := by
    rw [hsqrt30_eq]
    ring
  have hsq30_lt6 : Real.sqrt 30 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq30_tight : Real.sqrt 30 < 5478 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hlinv, ?_, by norm_num, ?_⟩
  · rw [hlinv]; linarith
  · rw [hlinv]
    have hdiv : ((13 - Real.sqrt 30) / 14) / (1 - 6 * (1 / 8 : ℝ)) = 2 * (13 - Real.sqrt 30) / 7 := by
      ring
    rw [hdiv]
    linarith

#print axioms routeB_w18_casimir_suppression_ratio
#print axioms routeB_w18_peter_weyl_diff_laplacian_floor_15
#print axioms routeB_w18_unitary_witten_potential_lower_bound
#print axioms routeB_w18_hormander_wcs_opposite_pair_splitting
#print axioms routeB_w18_positive_kernel_and_loewner_midpoint
#print axioms routeB_w18_symm_frobenius_and_rank1_tquad_norms
#print axioms routeB_w18_rank_free_courant_fischer_lambda2_pos
#print axioms routeB_w18_obstruction_w18_3a_and_k6_algebra

end SwarmWave32B18
