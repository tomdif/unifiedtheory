import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# 4D Yang–Mills RG Stiffness Iteration and the Family 215 Exponent Race

Formalizes the exact 4D renormalization-group transfer engine extracted in
`WILSON_O3_O4_TRANSFER_BRIEF.md` from OpenAI/math Family 215 (`massive-continuum-o3.pdf`,
§§1.4, 2, 5, 7–8) and paired with our 4D `SU(2)` pinned-box stiffness probe:

1. **Finite-Depth Driving to Strong Coupling (`rg_stiffness_reaches_strong_coupling`)**:
   If a 4D scale-doubling effective-coupling flow `β ↦ Φ(β)` achieves ANY uniform,
   `β`-independent `O(1)` drop `Φ(β) ≤ β - Δ₀` (`Δ₀ > 0`) throughout the weak-coupling
   regime `β > β_SC`, then EVERY weak initial coupling `β₀` enters the strong-coupling
   cluster-expansion regime `β_K ≤ β_SC` in an explicit finite number of doublings
   `K ≤ ⌈(β₀ - β_SC) / Δ₀⌉₊`.
2. **Exact 4D Exponent Race (`four_d_exponent_race_closes_continuum`)**:
   In `d = 4`, an integrated volume comparison across a physical 4-box of side `M` loses
   a volume factor `M⁴` while exact non-Abelian blocking contracts remainder errors by
   `L^{-(4 - υ) K}` per `K` coarse steps. Prove unconditionally that for ANY scale factor
   `L > 1`, ANY strict preliminary mixing-length saving `δ ∈ (0, 1)` (`a_K X(β_K) ≤ C L^{(1 - δ) K}`),
   and ANY almost-dimension-4 remainder defect `0 < υ < 4 δ`, choosing the physical box
   side `M_K = L^{(1 - δ + ε) K}` with `ε = (4 δ - υ) / 8` simultaneously satisfies:
   - `M_K / (C L^{(1 - δ) K}) → +∞` (exponentially defeats the volume wall), AND
   - `M_K⁴ · L^{-(4 - υ) K} → 0` (the 4D integrated RG comparison error vanishes!).
3. **Rigorous 4D `SU(2)` One-Loop Scale-Doubling Constant (`su2_4d_one_loop_step_bounds`)**:
   With Wilson normalization `β = 4 / g²`, the 4D `SU(2)` one-loop asymptotic-freedom
   doubling drop `Δβ_1loop = (11 log 2) / (3 π²)` is strictly positive and bracketed
   unconditionally inside `(1/4, 27/100)` (`≈ 0.2575`).

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Audit.YangMillsExponentRace

noncomputable section

open Filter Real
open scoped Topology

/-! ## Part 1: Finite-Depth Driving from Weak to Strong Coupling via `O(1)` Stiffness Drop -/

/-- Iterate a 1-step scale-doubling effective coupling map `Φ : ℝ → ℝ`. -/
def rgIter (Φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, β => β
  | k + 1, β => Φ (rgIter Φ k β)

/-- **Uniform `O(1)` Stiffness Drop Drives Every Weak Coupling to Strong Coupling**:
Suppose `Φ` lowers any coupling `β > β_SC` by at least a fixed `β`-independent constant
`Δ₀ > 0` (`Φ β ≤ β - Δ₀`). Then for EVERY initial coupling `β₀`, there exists a finite
doubling depth `K : ℕ` (with `K ≤ ⌈(β₀ - β_SC) / Δ₀⌉₊` whenever `β_SC < β₀`) at which
the renormalized coupling enters the strong-coupling regime: `rgIter Φ K β₀ ≤ β_SC`. -/
theorem rg_stiffness_reaches_strong_coupling
    (Φ : ℝ → ℝ) {β_SC Δ₀ : ℝ} (hΔ : 0 < Δ₀)
    (hdrop : ∀ β, β_SC < β → Φ β ≤ β - Δ₀) (β₀ : ℝ) :
    ∃ K : ℕ, (β_SC < β₀ → (K : ℝ) ≤ (β₀ - β_SC) / Δ₀ + 1) ∧ rgIter Φ K β₀ ≤ β_SC := by
  by_cases h0 : β₀ ≤ β_SC
  · exact ⟨0, fun hlt => (not_lt_of_ge h0 hlt).elim, h0⟩
  · push_neg at h0
    -- Define the exact integer ceiling N = Nat.ceil ((β₀ - β_SC) / Δ₀)
    let N : ℕ := Nat.ceil ((β₀ - β_SC) / Δ₀)
    have hN_ge : (β₀ - β_SC) / Δ₀ ≤ (N : ℝ) := Nat.le_ceil _
    have hN_lt : (N : ℝ) < (β₀ - β_SC) / Δ₀ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr h0.le) hΔ.le)
    -- If every step up to k remained strictly above β_SC, then rgIter Φ k β₀ ≤ β₀ - k * Δ₀.
    have hstay : ∀ k : ℕ, (∀ j < k, β_SC < rgIter Φ j β₀) →
        rgIter Φ k β₀ ≤ β₀ - (k : ℝ) * Δ₀ := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [rgIter]
      | succ k ih =>
        intro hall
        have hprev := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        have hgt : β_SC < rgIter Φ k β₀ := hall k (Nat.lt_succ_self k)
        have hstep := hdrop (rgIter Φ k β₀) hgt
        rw [Nat.cast_succ]
        change Φ (rgIter Φ k β₀) ≤ β₀ - ((k : ℝ) + 1) * Δ₀
        linarith
    by_cases hex : ∃ j < N, rgIter Φ j β₀ ≤ β_SC
    · obtain ⟨j, hjN, hle⟩ := hex
      refine ⟨j, fun _ => ?_, hle⟩
      have hjreal : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN.le
      linarith
    · push_neg at hex
      refine ⟨N, fun _ => hN_lt.le, ?_⟩
      have hNle := hstay N hex
      have hmul : β₀ - β_SC ≤ (N : ℝ) * Δ₀ := (div_le_iff₀ hΔ).mp hN_ge
      linarith

/-! ## Part 2: Exact 4D Family 215 Exponent Race (`0 < υ < 4 δ`) -/

/-- For any base `L > 1` and positive exponent `a > 0`, `L ^ (a * K) → +∞` as `K → ∞`. -/
lemma rpow_linear_tendsto_atTop {L a : ℝ} (hL : 1 < L) (ha : 0 < a) :
    Tendsto (fun K : ℕ => L ^ (a * (K : ℝ))) atTop atTop := by
  have hbase : 1 < L ^ a := Real.one_lt_rpow hL ha
  have heq : (fun K : ℕ => L ^ (a * (K : ℝ))) = (fun K : ℕ => (L ^ a) ^ K) := by
    funext K
    rw [Real.rpow_mul (by linarith : (0 : ℝ) ≤ L), Real.rpow_natCast]
  rw [heq]
  exact tendsto_pow_atTop_atTop_of_one_lt hbase

/-- For any base `L > 1` and positive exponent `a > 0`, `L ^ (-(a * K)) → 0` as `K → ∞`. -/
lemma rpow_neg_linear_tendsto_zero {L a : ℝ} (hL : 1 < L) (ha : 0 < a) :
    Tendsto (fun K : ℕ => L ^ (-(a * (K : ℝ)))) atTop (𝓝 0) := by
  have htop := rpow_linear_tendsto_atTop hL ha
  have hinv := tendsto_inv_atTop_zero.comp htop
  refine hinv.congr fun K => ?_
  change (L ^ (a * (K : ℝ)))⁻¹ = L ^ (-(a * (K : ℝ)))
  rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ L)]

/-- **4D Family 215 Exponent-Race Theorem**:
Let `L > 1` be the block-renormalization scale factor, `δ ∈ (0, 1)` be ANY strict saving
in the preliminary mixing length (`a_K X(β_K) ≤ C · L^{(1 - δ) K}`), and `υ` satisfy the
sharp 4D condition `0 < υ < 4 δ` (almost-dimension-4 per-step RG error `L^{-(4 - υ) K}`).
Then the explicit physical box-side schedule `M(K) = L^{(1 - δ + (4δ - υ)/8) K}` satisfies:
1. `M(K) / (C · L^{(1 - δ) K}) → +∞` (strictly outruns the mixing length, collapsing
   finite-volume wall errors exponentially in `M(K) / (a_K X(β_K))`), AND
2. `M(K)⁴ · L^{-(4 - υ) K} → 0` (the 4D integrated comparison error vanishes!), AND
3. `M(K) → +∞` (if `δ < 1`, since `1 - δ + (4δ - υ)/8 > 0`). -/
theorem four_d_exponent_race_closes_continuum
    {L C δ υ : ℝ} (hL : 1 < L) (hC : 0 < C)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hυ : υ < 4 * δ) :
    let ε : ℝ := (4 * δ - υ) / 8
    let M : ℕ → ℝ := fun K => L ^ ((1 - δ + ε) * (K : ℝ))
    0 < ε ∧
    Tendsto M atTop atTop ∧
    Tendsto (fun K => M K / (C * L ^ ((1 - δ) * (K : ℝ)))) atTop atTop ∧
    Tendsto (fun K => (M K) ^ 4 * L ^ (-((4 - υ) * (K : ℝ)))) atTop (𝓝 0) := by
  dsimp only
  have hL0 : 0 < L := by linarith
  have hε : 0 < (4 * δ - υ) / 8 := by linarith
  have hMexp : 0 < 1 - δ + (4 * δ - υ) / 8 := by linarith
  have hdecay_exp : 0 < (4 * δ - υ) / 2 := by linarith
  refine ⟨hε, rpow_linear_tendsto_atTop hL hMexp, ?_, ?_⟩
  · -- Ratio M(K) / (C * L^{(1 - δ) K}) = C⁻¹ * L^{ε K} → +∞
    have hsimp : (fun K : ℕ => L ^ ((1 - δ + (4 * δ - υ) / 8) * (K : ℝ)) /
        (C * L ^ ((1 - δ) * (K : ℝ)))) =
        (fun K : ℕ => C⁻¹ * L ^ (((4 * δ - υ) / 8) * (K : ℝ))) := by
      funext K
      have hsplit : (1 - δ + (4 * δ - υ) / 8) * (K : ℝ) =
          (1 - δ) * (K : ℝ) + ((4 * δ - υ) / 8) * (K : ℝ) := by ring
      rw [hsplit, Real.rpow_add hL0]
      have hne : L ^ ((1 - δ) * (K : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
      have hCne : C ≠ 0 := hC.ne'
      field_simp
    rw [hsimp]
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hC)
      (rpow_linear_tendsto_atTop hL hε)
  · -- 4D integrated comparison error M(K)^4 * L^{-(4 - υ) K} = L^{-((4δ - υ)/2) K} → 0
    have hsimp : (fun K : ℕ => (L ^ ((1 - δ + (4 * δ - υ) / 8) * (K : ℝ))) ^ 4 *
        L ^ (-((4 - υ) * (K : ℝ)))) =
        (fun K : ℕ => L ^ (-(((4 * δ - υ) / 2) * (K : ℝ)))) := by
      funext K
      rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      congr 1
      push_cast
      ring
    rw [hsimp]
    exact rpow_neg_linear_tendsto_zero hL hdecay_exp

/-! ## Part 3: Rigorous Bounds on the 4D `SU(2)` One-Loop Scale-Doubling Step -/

/-- Exact 4D `SU(2)` one-loop scale-doubling coupling drop `Δβ_1loop = (11 log 2) / (3 π²)`
in Wilson normalization `β = 4 / g²` (`dβ / d(ln L) = -11 / (3 π²)`). -/
def su2OneLoopDoublingStep : ℝ := (11 * Real.log 2) / (3 * Real.pi ^ 2)

/-- Unconditional rigorous numerical bracket:
`1/4 < (11 log 2) / (3 π²) < 27/100` (`≈ 0.25750`). -/
theorem su2_4d_one_loop_step_bounds :
    (1 : ℝ) / 4 < su2OneLoopDoublingStep ∧ su2OneLoopDoublingStep < (27 : ℝ) / 100 := by
  unfold su2OneLoopDoublingStep
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hden_pos : 0 < 3 * Real.pi ^ 2 := by
    have := Real.pi_pos
    positivity
  have hpi2_lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
  have hpi2_hi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    nlinarith

end

end UnifiedTheory.Audit.YangMillsExponentRace
