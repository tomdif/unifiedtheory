import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import UnifiedTheory.Audit.YangMillsSchwingerDysonVariational
import UnifiedTheory.Audit.YangMillsHaarSmallFieldBound

/-!
# Exact Gauge-Covariant Complementary-Sublattice Flows, Measure-Preserving Strang Splitting & Multiscale RG Telescope

Formalizes the exact differential-geometric and RG mechanism behind our 2-color complementary-sublattice
background-Landau Schwinger–Dyson flows on 4D `SU(2)` Yang–Mills:

1. **Exact `SU(2)` Gauge Covariance of Complementary-Landau Adjoint Pullback (`qmul_assoc`,
   `qmul_qconj_right`, `su2_landau_covariant_pullback`)**:
   Under ANY local `SU(2)` gauge transformation `U_e ↦ g_x U_e g_y†` with Landau gauge fixer
   transforming as `h_x ↦ h_x g_x†`, proves unconditionally:
   - The Landau-aligned link `h_x U_e h_y†` is **100% gauge-invariant**;
   - The pulled-back right-multiplication step `U_e ↦ U_e · (h_y† · E · h_y)` is **100% gauge-covariant**:
     `(U_e^g)(ε) = g_x · U_e(ε) · g_y†`!
2. **Exact Complementary-Sublattice Bipartite Gibbs IBP Theorem (`bipartite_complementary_ibp_identities`)**:
   On the 2D product torus `[0, 2π]²` with arbitrary coupled periodic action `S(x, y)` and
   observable `J(x, y)`, proves that a velocity field `v = ξ(y) ∂_x` moving `x` with amplitude
   `ξ(y)` depending ONLY on the complementary coordinate `y` satisfies ALL THREE exact
   Schwinger–Dyson integration-by-parts identities unconditionally:
   - `∬ ξ(y) ∂_x S e^{-S} dx dy = 0`;
   - `∬ J · ξ(y) ∂_x S e^{-S} dx dy = ∬ ξ(y) ∂_x J e^{-S} dx dy`;
   - `∬ (ξ(y) ∂_x S)² e^{-S} dx dy = ∬ ξ(y)² ∂_x² S e^{-S} dx dy`!
3. **Exact Global Measure Preservation of Symmetric Strang Splitting (`strang_measure_preserving_composition`)**:
   On ANY measure space `(Ω, μ)` (such as Haar measure on `SU(2)^E`), if two 1-parameter flows
   `Φ₀, Φ₁ : ℝ → Ω → Ω` are measure-preserving for every `t : ℝ`, then their symmetric Strang
   composition `Ψ ε := Φ₀ (ε / 2) ∘ Φ₁ ε ∘ Φ₀ (ε / 2)` is **EXACTLY measure-preserving for every
   finite `ε : ℝ`** (zero volume-error discretization!) and preserves expectations `∫ f (Ψ ε x) ∂μ = ∫ f x ∂μ`.
4. **Exact Multiscale Uniform-Per-Octave RG Telescope (`multiscale_uniform_sd_drop_reaches_strong_coupling`)**:
   Proves that if a scale-uniform covariant Schwinger–Dyson bound guarantees a uniform per-octave
   stiffness reduction `β (k + 1) ≤ β k - c` (`c > 0`) whenever `β k > β_sc`, then from EVERY
   arbitrarily weak initial coupling `β 0`, the flow reaches the strong-coupling regime `β K ≤ β_sc`
   in finitely many dyadic doublings `K : ℕ`!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.YangMillsCovariantBipartiteFlow

noncomputable section

open Real MeasureTheory
open UnifiedTheory.Audit.YangMillsSchwingerDysonVariational
open UnifiedTheory.Audit.YangMillsHaarSmallFieldBound

/-! ## Part 1: Exact `SU(2)` Quaternion Group Laws & Gauge Covariance of Adjoint Pullback -/

/-- Unit identity quaternion `1 = (1, 0, 0, 0) ∈ SU(2)`. -/
def qOne : Fin 4 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0

/-- Quaternion conjugate `u† = (u₀, -u₁, -u₂, -u₃)` (exact inverse on `SU(2) ≅ S³`). -/
def qconj (u : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => u 0
  | 1 => -u 1
  | 2 => -u 2
  | 3 => -u 3

theorem qmul_assoc (a b c : Fin 4 → ℝ) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  funext k
  match k with
  | 0 => simp only [qmul]; ring
  | 1 => simp only [qmul]; ring
  | 2 => simp only [qmul]; ring
  | 3 => simp only [qmul]; ring

theorem qmul_one_right (a : Fin 4 → ℝ) : qmul a qOne = a := by
  funext k
  match k with
  | 0 => simp only [qmul, qOne]; ring
  | 1 => simp only [qmul, qOne]; ring
  | 2 => simp only [qmul, qOne]; ring
  | 3 => simp only [qmul, qOne]; ring

theorem qmul_one_left (a : Fin 4 → ℝ) : qmul qOne a = a := by
  funext k
  match k with
  | 0 => simp only [qmul, qOne]; ring
  | 1 => simp only [qmul, qOne]; ring
  | 2 => simp only [qmul, qOne]; ring
  | 3 => simp only [qmul, qOne]; ring

theorem qconj_qmul (a b : Fin 4 → ℝ) :
    qconj (qmul a b) = qmul (qconj b) (qconj a) := by
  funext k
  match k with
  | 0 => simp only [qconj, qmul]; ring
  | 1 => simp only [qconj, qmul]; ring
  | 2 => simp only [qconj, qmul]; ring
  | 3 => simp only [qconj, qmul]; ring

theorem qconj_qconj (a : Fin 4 → ℝ) : qconj (qconj a) = a := by
  funext k
  match k with
  | 0 => simp only [qconj]
  | 1 => simp only [qconj, neg_neg]
  | 2 => simp only [qconj, neg_neg]
  | 3 => simp only [qconj, neg_neg]

theorem qmul_qconj_right {g : Fin 4 → ℝ} (hg : qnormSq g = 1) :
    qmul g (qconj g) = qOne := by
  simp only [qnormSq] at hg
  funext k
  match k with
  | 0 => simp only [qmul, qconj, qOne]; linarith
  | 1 => simp only [qmul, qconj, qOne]; ring
  | 2 => simp only [qmul, qconj, qOne]; ring
  | 3 => simp only [qmul, qconj, qOne]; ring

theorem qmul_qconj_left {g : Fin 4 → ℝ} (hg : qnormSq g = 1) :
    qmul (qconj g) g = qOne := by
  simp only [qnormSq] at hg
  funext k
  match k with
  | 0 => simp only [qmul, qconj, qOne]; linarith
  | 1 => simp only [qmul, qconj, qOne]; ring
  | 2 => simp only [qmul, qconj, qOne]; ring
  | 3 => simp only [qmul, qconj, qOne]; ring

/-- **Exact `SU(2)` Gauge Invariance & Covariance of Complementary-Landau Adjoint Pullback**:
Let `U` be a gauge link from site `x` to site `y`, let `h_x, h_y ∈ SU(2)` be the complementary
Landau gauge-fixing matrices at `x, y`, and let `E ∈ SU(2)` be any exponential flow step computed
in the Landau-aligned frame. Under ANY local `SU(2)` gauge transformation `(g_x, g_y)` with
`U' = g_x · U · g_y†`, `h_x' = h_x · g_x†`, `h_y' = h_y · g_y†`:
1. **Exact Gauge Invariance of Landau-Aligned Links**: `h_x' · U' · (h_y')† = h_x · U · h_y†`;
2. **Exact Gauge Covariance of the Pulled-Back Flow Step**:
   `U' · ((h_y')† · E · h_y') = g_x · (U · (h_y† · E · h_y)) · g_y†`! -/
theorem su2_landau_covariant_pullback
    {U g_x g_y h_x h_y E : Fin 4 → ℝ}
    (hgx : qnormSq g_x = 1) (hgy : qnormSq g_y = 1) :
    let U' := qmul (qmul g_x U) (qconj g_y)
    let hx' := qmul h_x (qconj g_x)
    let hy' := qmul h_y (qconj g_y)
    qmul (qmul hx' U') (qconj hy') = qmul (qmul h_x U) (qconj h_y) ∧
    qmul U' (qmul (qmul (qconj hy') E) hy') =
      qmul (qmul g_x (qmul U (qmul (qmul (qconj h_y) E) h_y))) (qconj g_y) := by
  dsimp only
  have hinv : qmul (qmul (qmul h_x (qconj g_x)) (qmul (qmul g_x U) (qconj g_y)))
      (qconj (qmul h_y (qconj g_y))) = qmul (qmul h_x U) (qconj h_y) := by
    rw [qconj_qmul, qconj_qconj]
    simp only [qmul_assoc]
    have h1 : qmul (qconj g_x) (qmul g_x (qmul U (qmul (qconj g_y) (qmul g_y (qconj h_y))))) =
        qmul U (qconj h_y) := by
      rw [← qmul_assoc (qconj g_y) g_y, qmul_qconj_left hgy, qmul_one_left]
      rw [← qmul_assoc (qconj g_x) g_x, qmul_qconj_left hgx, qmul_one_left]
    rw [h1]
  have hcov : qmul (qmul (qmul g_x U) (qconj g_y))
      (qmul (qmul (qconj (qmul h_y (qconj g_y))) E) (qmul h_y (qconj g_y))) =
      qmul (qmul g_x (qmul U (qmul (qmul (qconj h_y) E) h_y))) (qconj g_y) := by
    rw [qconj_qmul, qconj_qconj]
    simp only [qmul_assoc]
    congr 1
    congr 1
    rw [← qmul_assoc (qconj g_y) g_y, qmul_qconj_left hgy, qmul_one_left]
  exact ⟨hinv, hcov⟩

/-! ## Part 2: Exact Complementary-Sublattice Bipartite Gibbs IBP Theorem -/

/-- **Exact Complementary-Sublattice Bipartite Schwinger–Dyson IBP Theorem**:
On the product compact manifold `[0, 2π] × [0, 2π]` with coupled periodic action `S(x, y)` and
observable `J(x, y)`, let `ξ : ℝ → ℝ` be ANY velocity amplitude depending ONLY on the
complementary coordinate `y` (moving `x` at rate `ξ(y)` while holding `y` fixed!).
Then ALL THREE exact iterated Gibbs Schwinger–Dyson identities hold unconditionally:
1. `∫_0^{2π} (∫_0^{2π} (ξ y * S_x x y) * e^{-S x y} dx) dy = 0`;
2. `∫_0^{2π} (∫_0^{2π} J x y * (ξ y * S_x x y) * e^{-S x y} dx) dy =
    ∫_0^{2π} (∫_0^{2π} (ξ y * J_x x y) * e^{-S x y} dx) dy`;
3. `∫_0^{2π} (∫_0^{2π} (ξ y * S_x x y)² * e^{-S x y} dx) dy =
    ∫_0^{2π} (∫_0^{2π} (ξ y ^ 2 * S_xx x y) * e^{-S x y} dx) dy`! -/
theorem bipartite_complementary_ibp_identities
    {S S_x S_xx J J_x : ℝ → ℝ → ℝ} (ξ : ℝ → ℝ)
    (hS : ∀ y x, HasDerivAt (fun t => S t y) (S_x x y) x)
    (hSx : ∀ y x, HasDerivAt (fun t => S_x t y) (S_xx x y) x)
    (hJ : ∀ y x, HasDerivAt (fun t => J t y) (J_x x y) x)
    (hSxc : ∀ y, Continuous (fun t => S_x t y))
    (hSxxc : ∀ y, Continuous (fun t => S_xx t y))
    (hJxc : ∀ y, Continuous (fun t => J_x t y))
    (hperS : ∀ y, S (2 * Real.pi) y = S 0 y)
    (hperSx : ∀ y, S_x (2 * Real.pi) y = S_x 0 y)
    (hperJ : ∀ y, J (2 * Real.pi) y = J 0 y) :
    (∫ y in (0 : ℝ)..(2 * Real.pi),
      ∫ x in (0 : ℝ)..(2 * Real.pi), (ξ y * S_x x y) * Real.exp (-S x y)) = 0 ∧
    (∫ y in (0 : ℝ)..(2 * Real.pi),
      ∫ x in (0 : ℝ)..(2 * Real.pi), J x y * (ξ y * S_x x y) * Real.exp (-S x y)) =
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        ∫ x in (0 : ℝ)..(2 * Real.pi), (ξ y * J_x x y) * Real.exp (-S x y)) ∧
    (∫ y in (0 : ℝ)..(2 * Real.pi),
      ∫ x in (0 : ℝ)..(2 * Real.pi), (ξ y * S_x x y) ^ 2 * Real.exp (-S x y)) =
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        ∫ x in (0 : ℝ)..(2 * Real.pi), (ξ y ^ 2 * S_xx x y) * Real.exp (-S x y)) := by
  have hibp : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), S_x x y * Real.exp (-S x y)) = 0 ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), J x y * S_x x y * Real.exp (-S x y)) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), J_x x y * Real.exp (-S x y)) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), S_x x y ^ 2 * Real.exp (-S x y)) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), S_xx x y * Real.exp (-S x y)) := fun y =>
    periodic_gibbs_ibp_identities (hS y) (hSx y) (hJ y) (hSxc y) (hSxxc y) (hJxc y)
      (hperS y) (hperSx y) (hperJ y)
  refine ⟨?_, ?_, ?_⟩
  · have hinner : ∀ y : ℝ,
        (∫ x in (0 : ℝ)..(2 * Real.pi), (ξ y * S_x x y) * Real.exp (-S x y)) = 0 := fun y => by
      have hrew : (fun x => (ξ y * S_x x y) * Real.exp (-S x y)) =
          fun x => ξ y * (S_x x y * Real.exp (-S x y)) := funext fun x => by ring
      rw [hrew, intervalIntegral.integral_const_mul, (hibp y).1, mul_zero]
    simp [hinner]
  · congr 1; funext y
    have hrew1 : (fun x => J x y * (ξ y * S_x x y) * Real.exp (-S x y)) =
        fun x => ξ y * (J x y * S_x x y * Real.exp (-S x y)) := funext fun x => by ring
    have hrew2 : (fun x => (ξ y * J_x x y) * Real.exp (-S x y)) =
        fun x => ξ y * (J_x x y * Real.exp (-S x y)) := funext fun x => by ring
    rw [hrew1, hrew2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (hibp y).2.1]
  · congr 1; funext y
    have hrew1 : (fun x => (ξ y * S_x x y) ^ 2 * Real.exp (-S x y)) =
        fun x => ξ y ^ 2 * (S_x x y ^ 2 * Real.exp (-S x y)) := funext fun x => by ring
    have hrew2 : (fun x => (ξ y ^ 2 * S_xx x y) * Real.exp (-S x y)) =
        fun x => ξ y ^ 2 * (S_xx x y * Real.exp (-S x y)) := funext fun x => by ring
    rw [hrew1, hrew2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (hibp y).2.2]

/-! ## Part 3: Exact Global Measure Preservation of Symmetric Strang Splitting -/

/-- **Exact Global Measure Preservation of Symmetric Strang Splitting**:
If `Φ₀, Φ₁ : ℝ → Ω → Ω` are ANY two measure-preserving 1-parameter flows on `(Ω, μ)` (such as
our two complementary 4D checkerboard-color Landau-covariant geodesic flows on `SU(2)^E`!), then
their symmetric Strang splitting `Ψ ε := Φ₀ (ε / 2) ∘ Φ₁ ε ∘ Φ₀ (ε / 2)` is **EXACTLY
measure-preserving for EVERY finite `ε : ℝ`**, and preserves the expectation of every observable! -/
theorem strang_measure_preserving_composition
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Φ₀ Φ₁ : ℝ → Ω → Ω}
    (h0 : ∀ t : ℝ, MeasurePreserving (Φ₀ t) μ μ)
    (h1 : ∀ t : ℝ, MeasurePreserving (Φ₁ t) μ μ) (ε : ℝ) :
    let Ψ : Ω → Ω := Φ₀ (ε / 2) ∘ Φ₁ ε ∘ Φ₀ (ε / 2)
    MeasurePreserving Ψ μ μ ∧
    ∀ {f : Ω → ℝ}, AEStronglyMeasurable f μ → (∫ x, f (Ψ x) ∂μ) = ∫ x, f x ∂μ := by
  dsimp only
  have hmp : MeasurePreserving (Φ₀ (ε / 2) ∘ Φ₁ ε ∘ Φ₀ (ε / 2)) μ μ :=
    (h0 (ε / 2)).comp ((h1 ε).comp (h0 (ε / 2)))
  refine ⟨hmp, fun hf => ?_⟩
  have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-! ## Part 4: Exact Multiscale Uniform-Per-Octave RG Stiffness Telescope -/

/-- **Multiscale Uniform-Per-Octave Stiffness Telescope into Strong Coupling**:
Suppose a scale-uniform covariant Schwinger–Dyson bound guarantees a uniform per-octave
stiffness drop `β (k + 1) ≤ β k - c` (`c > 0`) whenever `β k > β_sc` (no `L² / β` dephasing!).
Then from EVERY arbitrarily weak initial bare coupling `β 0`, the dyadic flow unconditionally
enters the strong-coupling polymer regime `β K ≤ β_sc` in finitely many steps `K : ℕ`! -/
theorem multiscale_uniform_sd_drop_reaches_strong_coupling
    {β : ℕ → ℝ} {β_sc c : ℝ} (hc : 0 < c)
    (hstep : ∀ k : ℕ, β_sc < β k → β (k + 1) ≤ β k - c) :
    ∃ K : ℕ, β K ≤ β_sc := by
  by_contra hnever
  push_neg at hnever
  -- By induction, `β k ≤ β 0 - k * c` for all `k : ℕ`!
  have hind : ∀ k : ℕ, β k ≤ β 0 - (k : ℝ) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep k (hnever k)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((β 0 - β_sc) / c)
  have hNc : β 0 - β_sc < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  have hle := hind N
  have hgt := hnever N
  linarith

end
end UnifiedTheory.Audit.YangMillsCovariantBipartiteFlow
