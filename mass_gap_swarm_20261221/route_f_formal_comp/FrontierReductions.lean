/-
Formal Lean 4.28.0 certification of the finite mathematical inequalities in the
December 21, 2026 Yang-Mills mass gap frontier notes:
  1. WILSON_CONDITIONAL_AFFINITY.md (Eqs. 1–4, 6; operator-norm monotonicity)
  2. WILSON_COARSE_PRESSURE.md (Schatten channel monotonicity, Eqs. 5–6, 11)
  3. WILSON_ENTROPY_SEED.md (Binary comparison Eq. 4, A41 entropy, ODE Eq. 5, doubling §5)
  4. WILSON_ADJOINT_PRESSURE.md (Flux sandwich Eq. 3, log bounds Eq. 2, Eq. 10)

Standalone audit file (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/).
Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Finset Real

namespace MassGapSwarm.RouteF.FrontierReductions

/-! ## Section 0: Foundational Analytic, Power-Tangent, and KL Lemmas -/

/-- Elementary logarithm upper bound: for `0 ≤ t ≤ 1/2`, `-log(1 - t) ≤ 2 * t`.
Used in both `WILSON_COARSE_PRESSURE.md` Eq. (6) and `WILSON_ADJOINT_PRESSURE.md` §5. -/
theorem neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have hinv : 0 < (1 - t)⁻¹ := inv_pos.mpr h1
  have hlog : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have hrat : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [inv_eq_one_div, div_sub_one h1.ne', div_le_iff₀ h1]
    nlinarith
  linarith

/-- Tangent nonnegativity for negative real powers:
for `z > 0`, `z₀ > 0`, and `α ≤ 0`, `z^α - z₀^α - α * z₀^(α - 1) * (z - z₀) ≥ 0`. -/
theorem rpow_tangent_nonneg {z z₀ α : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) (hα : α ≤ 0) :
    0 ≤ z ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * (z - z₀) := by
  have hratio : 0 < z / z₀ := div_pos hz hz₀
  have hlog : Real.log (z / z₀) ≤ z / z₀ - 1 := Real.log_le_sub_one_of_pos hratio
  have hmul : α * (z / z₀ - 1) ≤ α * Real.log (z / z₀) := mul_le_mul_of_nonpos_left hlog hα
  have hexp : 1 + α * Real.log (z / z₀) ≤ Real.exp (α * Real.log (z / z₀)) := by
    linarith [Real.add_one_le_exp (α * Real.log (z / z₀))]
  have hrpow : (z / z₀) ^ α = Real.exp (α * Real.log (z / z₀)) := by
    rw [Real.rpow_def_of_pos hratio, mul_comm]
  have h1 : 1 + α * (z / z₀ - 1) ≤ (z / z₀) ^ α := by linarith
  have hzα : 0 < z₀ ^ α := Real.rpow_pos_of_pos hz₀ α
  have h2 := mul_le_mul_of_nonneg_left h1 hzα.le
  rw [Real.div_rpow hz.le hz₀.le, mul_div_cancel₀ _ hzα.ne'] at h2
  have hstep : z₀ ^ α * (1 + α * (z / z₀ - 1)) = z₀ ^ α + α * z₀ ^ (α - 1) * (z - z₀) := by
    have hsplit : z₀ ^ α / z₀ = z₀ ^ (α - 1) := by
      rw [Real.rpow_sub hz₀, Real.rpow_one]
    rw [← hsplit]
    field_simp [hz₀.ne']
  linarith

/-- Monotonicity of the negative-power tangent residual on `[z₀, ∞)`:
if `0 < z₀ ≤ z₁ ≤ z₂` and `α ≤ 0`, then
`R(z₁) ≤ R(z₂)` where `R(z) = z^α - z₀^α - α * z₀^(α - 1) * (z - z₀)`. -/
theorem rpow_tangent_mono {z₀ z₁ z₂ α : ℝ} (hz₀ : 0 < z₀) (h01 : z₀ ≤ z₁) (h12 : z₁ ≤ z₂)
    (hα : α ≤ 0) :
    z₁ ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * (z₁ - z₀) ≤
      z₂ ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * (z₂ - z₀) := by
  have hz₁ : 0 < z₁ := lt_of_lt_of_le hz₀ h01
  have hz₂ : 0 < z₂ := lt_of_lt_of_le hz₁ h12
  have htan : 0 ≤ z₂ ^ α - z₁ ^ α - α * z₁ ^ (α - 1) * (z₂ - z₁) :=
    rpow_tangent_nonneg hz₂ hz₁ hα
  have hpow : z₁ ^ (α - 1) ≤ z₀ ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hz₀ h01 (by linarith)
  have hcoef : α * z₀ ^ (α - 1) ≤ α * z₁ ^ (α - 1) :=
    mul_le_mul_of_nonpos_left hpow hα
  have hprod : α * z₀ ^ (α - 1) * (z₂ - z₁) ≤ α * z₁ ^ (α - 1) * (z₂ - z₁) :=
    mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr h12)
  linarith

/-- Strict weighted Young/Bernoulli inequality for `0 < θ < 1` and `u > 0`, `u ≠ 1`:
`u ^ θ < 1 + θ * (u - 1)`. -/
theorem rpow_lt_one_add_mul {u θ : ℝ} (hu : 0 < u) (hne : u ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    u ^ θ < 1 + θ * (u - 1) := by
  set M := 1 + θ * (u - 1)
  have hM : 0 < M := by
    have h1θ : 0 < 1 - θ := by linarith
    have : M = (1 - θ) * 1 + θ * u := by ring
    rw [this]; positivity
  have huM_pos : 0 < u / M := div_pos hu hM
  have h1M_pos : 0 < 1 / M := div_pos one_pos hM
  have hM_ne_1 : M ≠ 1 := by
    intro h
    have : θ * (u - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · linarith
    · exact hne (by linarith)
  have huM_ne : u / M ≠ 1 := by
    intro h
    have huM : u = M := (div_eq_one_iff_eq hM.ne').mp h
    have : (1 - θ) * (u - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · linarith
    · exact hne (by linarith)
  have h1M_ne : 1 / M ≠ 1 := by
    intro h
    exact hM_ne_1 ((div_eq_one_iff_eq hM.ne').mp h).symm
  have hl1 : Real.log (u / M) < u / M - 1 := Real.log_lt_sub_one_of_pos huM_pos huM_ne
  have hl2 : Real.log (1 / M) < 1 / M - 1 := Real.log_lt_sub_one_of_pos h1M_pos h1M_ne
  have hcomb : θ * Real.log (u / M) + (1 - θ) * Real.log (1 / M) <
      θ * (u / M - 1) + (1 - θ) * (1 / M - 1) :=
    add_lt_add (mul_lt_mul_of_pos_left hl1 hθ0) (mul_lt_mul_of_pos_left hl2 (by linarith))
  have hrhs : θ * (u / M - 1) + (1 - θ) * (1 / M - 1) = 0 := by
    have hMdef : θ * u + (1 - θ) * 1 = M := by simp only [M]; ring
    field_simp [hM.ne']
    linarith
  rw [hrhs, Real.log_div hu.ne' hM.ne', Real.log_div one_ne_zero hM.ne', Real.log_one] at hcomb
  have hloglt : θ * Real.log u < Real.log M := by linarith
  have hexp := Real.exp_lt_exp.mpr hloglt
  rw [Real.exp_log hM] at hexp
  rwa [Real.rpow_def_of_pos hu, mul_comm]

/-- Strict Bernoulli inequality for `r > 1`, `t ≥ 0`, `t ≠ 1`: `1 + r * (t - 1) < t ^ r`. -/
theorem one_add_mul_lt_rpow {t r : ℝ} (ht : 0 ≤ t) (hne : t ≠ 1) (hr : 1 < r) :
    1 + r * (t - 1) < t ^ r := by
  by_cases hu : 0 < 1 + r * (t - 1)
  · set u := 1 + r * (t - 1)
    have hu_ne : u ≠ 1 := by
      intro h
      have : r * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · linarith
      · exact hne (by linarith)
    have hr0 : 0 < r := by linarith
    have hinv0 : 0 < r⁻¹ := inv_pos.mpr hr0
    have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    have hlt := rpow_lt_one_add_mul hu hu_ne hinv0 hinv1
    have hsimp : 1 + r⁻¹ * (u - 1) = t := by
      simp only [u]
      field_simp [hr0.ne']
      ring
    rw [hsimp] at hlt
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hu.le _) hlt hr0
    rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hr0.ne', Real.rpow_one] at hpow
    exact hpow
  · push_neg at hu
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have : 1 + r * (0 - 1) < 0 := by linarith
      rw [Real.zero_rpow (by linarith)]
      linarith
    · exact lt_of_le_of_lt hu (Real.rpow_pos_of_pos htpos r)

/-- Strict monotonicity of the symmetric binary `r`-moment `t ↦ t^r + (1 - t)^r` on `[1/2, 1]`. -/
theorem binary_power_strictMono {a b r : ℝ} (hr : 1 < r) (ha : 1 / 2 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    a ^ r + (1 - a) ^ r < b ^ r + (1 - b) ^ r := by
  have ha0 : 0 < a := by linarith
  have h1a0 : 0 < 1 - a := by linarith
  have h1b0 : 0 ≤ 1 - b := by linarith
  have hba_ne : b / a ≠ 1 := by
    intro h; exact hab.ne ((div_eq_one_iff_eq ha0.ne').mp h).symm
  have h1 := one_add_mul_lt_rpow (div_nonneg (by linarith) ha0.le) hba_ne hr
  have h1' := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos ha0 r)
  rw [Real.div_rpow (by linarith) ha0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha0 r).ne'] at h1'
  have hleft : a ^ r + r * a ^ (r - 1) * (b - a) < b ^ r := by
    have hsplit : a ^ r / a = a ^ (r - 1) := by rw [Real.rpow_sub ha0, Real.rpow_one]
    have hrew : a ^ r * (1 + r * (b / a - 1)) = a ^ r + r * a ^ (r - 1) * (b - a) := by
      rw [← hsplit]; field_simp [ha0.ne']
    linarith
  have h1ba_ne : (1 - b) / (1 - a) ≠ 1 := by
    intro h
    have := (div_eq_one_iff_eq h1a0.ne').mp h
    linarith
  have h2 := one_add_mul_lt_rpow (div_nonneg h1b0 h1a0.le) h1ba_ne hr
  have h2' := mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos h1a0 r)
  rw [Real.div_rpow h1b0 h1a0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos h1a0 r).ne'] at h2'
  have hright : (1 - a) ^ r - r * (1 - a) ^ (r - 1) * (b - a) < (1 - b) ^ r := by
    have hsplit : (1 - a) ^ r / (1 - a) = (1 - a) ^ (r - 1) := by
      rw [Real.rpow_sub h1a0, Real.rpow_one]
    have hrew : (1 - a) ^ r * (1 + r * ((1 - b) / (1 - a) - 1)) =
        (1 - a) ^ r - r * (1 - a) ^ (r - 1) * (b - a) := by
      rw [← hsplit]; field_simp [h1a0.ne']; ring
    linarith
  have hpow : (1 - a) ^ (r - 1) ≤ a ^ (r - 1) :=
    Real.rpow_le_rpow h1a0.le (by linarith) (by linarith)
  have hcomp : r * (1 - a) ^ (r - 1) * (b - a) ≤ r * a ^ (r - 1) * (b - a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (by linarith)
  linarith

/-- Superadditivity of `x ↦ x^r` for `r ≥ 1` on nonnegative finite sums:
`∑ i ∈ s, (p i)^r ≤ (∑ i ∈ s, p i)^r`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ) {r : ℝ}
    (hr : 1 ≤ r) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, (p i) ^ r ≤ (∑ i ∈ s, p i) ^ r := by
  set S := ∑ i ∈ s, p i
  have hS : 0 ≤ S := sum_nonneg hp
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have hzero : ∀ i ∈ s, p i = 0 := (sum_eq_zero_iff_of_nonneg hp).mp hS0.symm
    rw [← hS0, Real.zero_rpow (by linarith)]
    exact le_of_eq (sum_eq_zero fun i hi => by rw [hzero i hi, Real.zero_rpow (by linarith)])
  · have hterm : ∀ i ∈ s, (p i) ^ r ≤ p i * S ^ (r - 1) := by
      intro i hi
      rcases eq_or_lt_of_le (hp i hi) with hpi0 | hpipos
      · rw [← hpi0, Real.zero_rpow (by linarith), zero_mul]
      · have hle : p i ≤ S := single_le_sum hp hi
        have hpow : (p i) ^ (r - 1) ≤ S ^ (r - 1) :=
          Real.rpow_le_rpow hpipos.le hle (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hpow hpipos.le
        rwa [← Real.rpow_one_add' hpipos.le (by linarith), add_sub_cancel] at hmul
    calc
      ∑ i ∈ s, (p i) ^ r ≤ ∑ i ∈ s, p i * S ^ (r - 1) := sum_le_sum hterm
      _ = S * S ^ (r - 1) := by rw [← sum_mul]
      _ = S ^ r := by rw [← Real.rpow_one_add' hSpos.le (by linarith), add_sub_cancel]

/-- Finite relative entropy (Kullback-Leibler divergence). -/
def klDiv {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

/-- Gibbs' inequality: `0 ≤ D(p ‖ q)` for strictly positive finite probability laws. -/
theorem kl_nonneg {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hsp : ∑ i ∈ s, p i = 1) (hsq : ∑ i ∈ s, q i = 1) :
    0 ≤ klDiv s p q := by
  unfold klDiv
  have hterm : ∀ i ∈ s, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i hi
    have hqp : 0 < q i / p i := div_pos (hq i hi) (hp i hi)
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 := Real.log_le_sub_one_of_pos hqp
    have hmul := mul_le_mul_of_nonneg_left hlog (hp i hi).le
    have hrhs : p i * (q i / p i - 1) = q i - p i := by
      field_simp [(hp i hi).ne']
    have hneg : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [← Real.log_inv, inv_div]
    rw [hrhs, hneg] at hmul
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, hsp, hsq, sub_self] at hsum
  exact hsum

/-- Chain rule for finite KL divergence on a product `s ×ˢ t`. -/
theorem kl_chain_rule {α β : Type*} (s : Finset α) (t : Finset β)
    (P R : α → β → ℝ) (hP : ∀ a ∈ s, ∀ b ∈ t, 0 < P a b)
    (hR : ∀ a ∈ s, ∀ b ∈ t, 0 < R a b)
    (ht : t.Nonempty) :
    let ρ : α → ℝ := fun a => ∑ b ∈ t, P a b
    let ν : α → ℝ := fun a => ∑ b ∈ t, R a b
    klDiv (s ×ˢ t) (fun x => P x.1 x.2) (fun x => R x.1 x.2) =
      klDiv s ρ ν +
      ∑ a ∈ s, ρ a * klDiv t (fun b => P a b / ρ a) (fun b => R a b / ν a) := by
  intro ρ ν
  unfold klDiv
  rw [sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hρ : 0 < ρ a := sum_pos (fun b hb => hP a ha b hb) ht
  have hν : 0 < ν a := sum_pos (fun b hb => hR a ha b hb) ht
  rw [mul_sum]
  have hfirst : ρ a * Real.log (ρ a / ν a) = ∑ b ∈ t, P a b * Real.log (ρ a / ν a) := by
    rw [← sum_mul]
  rw [hfirst, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hPab := hP a ha b hb
  have hRab := hR a ha b hb
  have hcancel : ρ a * (P a b / ρ a * Real.log ((P a b / ρ a) / (R a b / ν a))) =
      P a b * Real.log ((P a b / R a b) / (ρ a / ν a)) := by
    have hdiv : (P a b / ρ a) / (R a b / ν a) = (P a b / R a b) / (ρ a / ν a) := by
      field_simp [hρ.ne', hν.ne', hRab.ne']
    rw [hdiv, ← mul_assoc, mul_div_cancel₀ _ hρ.ne']
  rw [hcancel, Real.log_div (div_pos hPab hRab).ne' (div_pos hρ hν).ne']
  ring

/-- Affinity KL identity (`WILSON_CONDITIONAL_AFFINITY.md` §2):
for `τ(x) = sqrt(ν(x) * q(x)) / a₀` with `a₀ > 0`,
`D(ρ ‖ ν) + D(ρ ‖ q) = 2 * D(ρ ‖ τ) - 2 * log a₀`. -/
theorem affinity_kl_identity {ι : Type*} (s : Finset ι) (ρ ν q : ι → ℝ) {a₀ : ℝ}
    (hρ : ∀ i ∈ s, 0 < ρ i) (hν : ∀ i ∈ s, 0 < ν i) (hq : ∀ i ∈ s, 0 < q i)
    (hsum : ∑ i ∈ s, ρ i = 1) (ha₀ : 0 < a₀) :
    let τ : ι → ℝ := fun i => Real.sqrt (ν i * q i) / a₀
    klDiv s ρ ν + klDiv s ρ q = 2 * klDiv s ρ τ - 2 * Real.log a₀ := by
  intro τ
  unfold klDiv
  have hterm : ∀ i ∈ s,
      ρ i * Real.log (ρ i / ν i) + ρ i * Real.log (ρ i / q i) =
      2 * (ρ i * Real.log (ρ i / τ i)) - 2 * Real.log a₀ * ρ i := by
    intro i hi
    have hρi := hρ i hi
    have hνi := hν i hi
    have hqi := hq i hi
    have hsq : 0 < Real.sqrt (ν i * q i) := Real.sqrt_pos.mpr (mul_pos hνi hqi)
    have hτi : 0 < τ i := div_pos hsq ha₀
    rw [Real.log_div hρi.ne' hνi.ne', Real.log_div hρi.ne' hqi.ne',
      Real.log_div hρi.ne' hτi.ne']
    have hlogτ : Real.log (τ i) = (Real.log (ν i) + Real.log (q i)) / 2 - Real.log a₀ := by
      simp only [τ]
      rw [Real.log_div hsq.ne' ha₀.ne', Real.log_sqrt (mul_pos hνi hqi).le,
        Real.log_mul hνi.ne' hqi.ne']
    rw [hlogτ]
    ring
  rw [← sum_add_distrib, sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]

/-! ## Section 1: `WILSON_CONDITIONAL_AFFINITY.md` — Eqs. (1)–(4), (6) and Monotonicity -/

/-- Exact algebraic sum of `J`, `D(P ‖ R)`, and `I_P(X; Z)` in `WILSON_CONDITIONAL_AFFINITY.md` §2. -/
theorem three_cut_algebraic_identity (Hr Hru Hsu Hsru Hs Ys Y2r : ℝ) :
    let J := Hr - Hru - Hsu + Hs
    let DPR := -Hr + Hsru + Hs - Hsu - Ys + Y2r
    let IXZ := Hru + Hsru + Ys - 2 * Hs
    let δru := Hsru - Hs
    let δu := Hsu - Hs
    J + DPR + IXZ = Y2r + 2 * (δru - δu) := by
  dsimp
  ring

/-- Exact three-cut remainder identity (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 3),
combining the three-cut log-likelihood expectations, the KL chain rule, and the affinity identity. -/
theorem three_cut_exact_remainder {α β : Type*} (s : Finset α) (t : Finset β)
    (P R : α → β → ℝ) (q : α → ℝ)
    (hP : ∀ a ∈ s, ∀ b ∈ t, 0 < P a b) (hR : ∀ a ∈ s, ∀ b ∈ t, 0 < R a b)
    (hq : ∀ a ∈ s, 0 < q a)
    (hPsum : ∑ a ∈ s, ∑ b ∈ t, P a b = 1) (ht : t.Nonempty)
    {J Y2r δru δu : ℝ}
    (h3 : J + klDiv (s ×ˢ t) (fun x => P x.1 x.2) (fun x => R x.1 x.2) +
          klDiv s (fun a => ∑ b ∈ t, P a b) q = Y2r + 2 * (δru - δu)) :
    let ρ : α → ℝ := fun a => ∑ b ∈ t, P a b
    let ν : α → ℝ := fun a => ∑ b ∈ t, R a b
    let a₀ : ℝ := ∑ a ∈ s, Real.sqrt (ν a * q a)
    let τ : α → ℝ := fun a => Real.sqrt (ν a * q a) / a₀
    let Gμ : ℝ := Y2r + 2 * Real.log a₀
    J = Gμ + 2 * (δru - δu) - 2 * klDiv s ρ τ -
      ∑ a ∈ s, ρ a * klDiv t (fun b => P a b / ρ a) (fun b => R a b / ν a) := by
  intro ρ ν a₀ τ Gμ
  have hρ : ∀ a ∈ s, 0 < ρ a := fun a ha => sum_pos (fun b hb => hP a ha b hb) ht
  have hν : ∀ a ∈ s, 0 < ν a := fun a ha => sum_pos (fun b hb => hR a ha b hb) ht
  have ha₀ : 0 < a₀ := by
    have hs : s.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at hPsum
    exact sum_pos (fun a ha => Real.sqrt_pos.mpr (mul_pos (hν a ha) (hq a ha))) hs
  have hchain := kl_chain_rule s t P R hP hR ht
  have haff := affinity_kl_identity s ρ ν q hρ hν hq hPsum ha₀
  dsimp only [Gμ, τ] at *
  linarith

/-- Equivalence of affinity and quadratic form (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 1):
with `ν(x, z) = B(x, z)^2 / Z₂ᵣ`, `log Z₂ᵣ + 2 * log A(ν, μ ⊗ μ) = 2 * log ⟨√μ, B √μ⟩`. -/
theorem affinity_eq_quadratic_form {α : Type*} (s : Finset α) (B : α → α → ℝ) (μ : α → ℝ)
    {Z2r : ℝ} (hB : ∀ x ∈ s, ∀ z ∈ s, 0 ≤ B x z) (hμ : ∀ x ∈ s, 0 ≤ μ x)
    (hZ : 0 < Z2r) (hqpos : 0 < ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z)) :
    let ν : α → α → ℝ := fun x z => (B x z) ^ 2 / Z2r
    let A : ℝ := ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (ν x z * (μ x * μ z))
    Real.log Z2r + 2 * Real.log A =
      2 * Real.log (∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z)) := by
  intro ν A
  have hA : A = (∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z)) / Real.sqrt Z2r := by
    simp only [A, ν]
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [← div_eq_mul_inv]
    have hmul : (B x z) ^ 2 / Z2r * (μ x * μ z) =
        ((Real.sqrt (μ x) * B x z * Real.sqrt (μ z)) / Real.sqrt Z2r) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hZ.le]
      have hsqx : Real.sqrt (μ x) ^ 2 = μ x := Real.sq_sqrt (hμ x hx)
      have hsqz : Real.sqrt (μ z) ^ 2 = μ z := Real.sq_sqrt (hμ z hz)
      have : (Real.sqrt (μ x) * B x z * Real.sqrt (μ z)) ^ 2 =
          Real.sqrt (μ x) ^ 2 * (B x z) ^ 2 * Real.sqrt (μ z) ^ 2 := by ring
      rw [this, hsqx, hsqz]
      ring
    rw [hmul, Real.sqrt_sq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hB x hx z hz)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hsqZ : 0 < Real.sqrt Z2r := Real.sqrt_pos.mpr hZ
  rw [hA, Real.log_div hqpos.ne' hsqZ.ne', Real.log_sqrt hZ.le]
  ring

/-- Squared L2→L2 operator norm of a finite real kernel `B` on `s`. -/
def opNormSq {α : Type*} (s : Finset α) (B : α → α → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w : α → ℝ, (∑ z ∈ s, (w z) ^ 2 = 1) ∧
    r = ∑ x ∈ s, (∑ z ∈ s, B x z * w z) ^ 2}

/-- Cauchy-Schwarz sandwich for a finite kernel `B` and unit vector `v` (`∑ v² = 1`):
`⟨v, B v⟩^2 ≤ ‖B‖_{2→2}^2 ≤ ‖B‖_{HS}^2`. -/
theorem quadratic_le_opNormSq_le_hs {α : Type*} (s : Finset α) (B : α → α → ℝ) (v : α → ℝ)
    (hv : ∑ x ∈ s, (v x) ^ 2 = 1) :
    (∑ x ∈ s, ∑ z ∈ s, v x * B x z * v z) ^ 2 ≤ opNormSq s B ∧
    opNormSq s B ≤ ∑ x ∈ s, ∑ z ∈ s, (B x z) ^ 2 := by
  set S := {r : ℝ | ∃ w : α → ℝ, (∑ z ∈ s, (w z) ^ 2 = 1) ∧
    r = ∑ x ∈ s, (∑ z ∈ s, B x z * w z) ^ 2}
  have hupper : ∀ r ∈ S, r ≤ ∑ x ∈ s, ∑ z ∈ s, (B x z) ^ 2 := by
    rintro r ⟨w, hw, rfl⟩
    refine sum_le_sum fun x _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun z => B x z) w
    rw [hw, mul_one] at hcs
    exact hcs
  have hbdd : BddAbove S := ⟨∑ x ∈ s, ∑ z ∈ s, (B x z) ^ 2, hupper⟩
  have hmem : (∑ x ∈ s, (∑ z ∈ s, B x z * v z) ^ 2) ∈ S := ⟨v, hv, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  constructor
  · have hquad : (∑ x ∈ s, ∑ z ∈ s, v x * B x z * v z) ^ 2 ≤
        ∑ x ∈ s, (∑ z ∈ s, B x z * v z) ^ 2 := by
      have hrew : ∑ x ∈ s, ∑ z ∈ s, v x * B x z * v z =
          ∑ x ∈ s, v x * (∑ z ∈ s, B x z * v z) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun z _ => by ring
      rw [hrew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s v (fun x => ∑ z ∈ s, B x z * v z)
      rw [hv, one_mul] at hcs
      exact hcs
    exact hquad.trans (le_csSup hbdd hmem)
  · exact csSup_le hne hupper

/-- The complete conditional-affinity sandwich (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 2):
`J - 2 * Δ_{r+u} ≤ G_m ≤ G_μ ≤ G_op ≤ Y(2r)`. -/
theorem conditional_affinity_sandwich {α : Type*} (s : Finset α) (B : α → α → ℝ) (μ : α → ℝ)
    {J Δru δru δu Gm Z2r : ℝ}
    (hμ : ∀ x ∈ s, 0 ≤ μ x)
    (hμsum : ∑ x ∈ s, μ x = 1) (hZ : Z2r = ∑ x ∈ s, ∑ z ∈ s, (B x z) ^ 2)
    (hqpos : 0 < ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z))
    (hδu : 0 ≤ δu) (hδru : δru ≤ Δru)
    (hJGm : J ≤ Gm + 2 * (δru - δu))
    (hGmGμ : Gm ≤ 2 * Real.log (∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z))) :
    let Gμ := 2 * Real.log (∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z))
    let Gop := Real.log (opNormSq s B)
    let Y2r := Real.log Z2r
    J - 2 * Δru ≤ Gm ∧ Gm ≤ Gμ ∧ Gμ ≤ Gop ∧ Gop ≤ Y2r := by
  intro Gμ Gop Y2r
  set q := ∑ x ∈ s, ∑ z ∈ s, Real.sqrt (μ x) * B x z * Real.sqrt (μ z)
  have hv : ∑ x ∈ s, (Real.sqrt (μ x)) ^ 2 = 1 := by
    rw [← hμsum]
    exact sum_congr rfl fun x hx => Real.sq_sqrt (hμ x hx)
  obtain ⟨h1, h2⟩ := quadratic_le_opNormSq_le_hs s B (fun x => Real.sqrt (μ x)) hv
  have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hqpos
  have hoppos : 0 < opNormSq s B := lt_of_lt_of_le hq2pos h1
  refine ⟨by linarith, hGmGμ, ?_, ?_⟩
  · have hlog1 : Real.log (q ^ 2) ≤ Real.log (opNormSq s B) :=
      Real.log_le_log hq2pos h1
    rw [Real.log_pow] at hlog1
    simpa [Gμ, Gop] using hlog1
  · rw [← hZ] at h2
    exact Real.log_le_log hoppos h2

/-- Pointwise Minkowski kernel monotonicity (`WILSON_CONDITIONAL_AFFINITY.md` §2):
`B_{r+r', u}(x, z) ≤ ∑ w, K_{r'}(x, w) * B_{r, u}(w, z)`,
which yields weak monotonicity of `G_op` in `r`. -/
theorem kernel_minkowski_step {α : Type*} (s : Finset α)
    (Kr' Kr : α → α → ℝ) (Lu : α → α → ℝ) (x z : α)
    (hKr' : ∀ w ∈ s, 0 ≤ Kr' x w) (hLu : ∀ y ∈ s, 0 ≤ Lu y z) :
    Real.sqrt (∑ y ∈ s, (∑ w ∈ s, Kr' x w * Kr w y) ^ 2 * Lu y z) ≤
      ∑ w ∈ s, Kr' x w * Real.sqrt (∑ y ∈ s, (Kr w y) ^ 2 * Lu y z) := by
  have hrhs_nn : 0 ≤ ∑ w ∈ s, Kr' x w * Real.sqrt (∑ y ∈ s, (Kr w y) ^ 2 * Lu y z) :=
    sum_nonneg fun w hw => mul_nonneg (hKr' w hw) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hlhs : ∑ y ∈ s, (∑ w ∈ s, Kr' x w * Kr w y) ^ 2 * Lu y z =
      ∑ w₁ ∈ s, ∑ w₂ ∈ s, Kr' x w₁ * Kr' x w₂ * (∑ y ∈ s, (Kr w₁ y * Kr w₂ y) * Lu y z) := by
    calc
      ∑ y ∈ s, (∑ w ∈ s, Kr' x w * Kr w y) ^ 2 * Lu y z
          = ∑ y ∈ s, ∑ w₁ ∈ s, ∑ w₂ ∈ s, (Kr' x w₁ * Kr w₁ y) * (Kr' x w₂ * Kr w₂ y) * Lu y z := by
            refine sum_congr rfl fun y _ => ?_
            rw [sq, sum_mul_sum, sum_mul]
            refine sum_congr rfl fun w₁ _ => ?_
            rw [sum_mul]
      _ = ∑ w₁ ∈ s, ∑ w₂ ∈ s, ∑ y ∈ s, (Kr' x w₁ * Kr w₁ y) * (Kr' x w₂ * Kr w₂ y) * Lu y z := by
            rw [sum_comm]
            refine sum_congr rfl fun w₁ _ => sum_comm
      _ = _ := by
            refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun y _ => by ring
  have hrhs : (∑ w ∈ s, Kr' x w * Real.sqrt (∑ y ∈ s, (Kr w y) ^ 2 * Lu y z)) ^ 2 =
      ∑ w₁ ∈ s, ∑ w₂ ∈ s, Kr' x w₁ * Kr' x w₂ *
        (Real.sqrt (∑ y ∈ s, (Kr w₁ y) ^ 2 * Lu y z) *
         Real.sqrt (∑ y ∈ s, (Kr w₂ y) ^ 2 * Lu y z)) := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => by ring
  rw [hlhs, hrhs]
  refine sum_le_sum fun w₁ hw₁ => sum_le_sum fun w₂ hw₂ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hKr' w₁ hw₁) (hKr' w₂ hw₂))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun y => Kr w₁ y * Real.sqrt (Lu y z))
    (fun y => Kr w₂ y * Real.sqrt (Lu y z))
  have hrew1 : ∑ y ∈ s, (Kr w₁ y * Real.sqrt (Lu y z)) * (Kr w₂ y * Real.sqrt (Lu y z)) =
      ∑ y ∈ s, (Kr w₁ y * Kr w₂ y) * Lu y z := by
    refine sum_congr rfl fun y hy => ?_
    calc
      (Kr w₁ y * Real.sqrt (Lu y z)) * (Kr w₂ y * Real.sqrt (Lu y z))
          = (Kr w₁ y * Kr w₂ y) * (Real.sqrt (Lu y z)) ^ 2 := by ring
      _ = (Kr w₁ y * Kr w₂ y) * Lu y z := by rw [Real.sq_sqrt (hLu y hy)]
  have hrew2 : ∀ w, ∑ y ∈ s, (Kr w y * Real.sqrt (Lu y z)) ^ 2 = ∑ y ∈ s, (Kr w y) ^ 2 * Lu y z := by
    intro w
    refine sum_congr rfl fun y hy => ?_
    rw [mul_pow, Real.sq_sqrt (hLu y hy)]
  rw [hrew1, hrew2 w₁, hrew2 w₂] at hcs
  have hnn1 : 0 ≤ ∑ y ∈ s, (Kr w₁ y) ^ 2 * Lu y z :=
    sum_nonneg fun y hy => mul_nonneg (sq_nonneg _) (hLu y hy)
  rw [← Real.sqrt_mul hnn1]
  exact Real.le_sqrt_of_sq_le hcs

/-- Discrete convexity of a sequence `H : ℕ → ℝ` implies first differences are nondecreasing. -/
theorem discrete_convex_diff_mono {H : ℕ → ℝ}
    (hconv : ∀ j, H (j + 1) - H j ≤ H (j + 2) - H (j + 1)) {i j : ℕ} (hij : i ≤ j) :
    H (i + 1) - H i ≤ H (j + 1) - H j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hconv m)

/-- Step-`D` differences of a discrete convex sequence are nondecreasing, so
`i ↦ H(i * D) - H((i + 1) * D)` is antitone. -/
theorem discrete_convex_step_antitone {H : ℕ → ℝ}
    (hconv : ∀ j, H (j + 1) - H j ≤ H (j + 2) - H (j + 1)) (D : ℕ) {i j : ℕ} (hij : i ≤ j) :
    H ((i + 1) * D) - H (i * D) ≤ H ((j + 1) * D) - H (j * D) := by
  have htel : ∀ k, H ((k + 1) * D) - H (k * D) =
      ∑ m ∈ range D, (H (k * D + m + 1) - H (k * D + m)) := by
    intro k
    have hsum : ∀ n, ∑ m ∈ range n, (H (k * D + m + 1) - H (k * D + m)) =
        H (k * D + n) - H (k * D) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        have : k * D + (n + 1) = k * D + n + 1 := by omega
        rw [this]
        ring
    rw [hsum D, add_mul, one_mul]
  rw [htel i, htel j]
  refine sum_le_sum fun m _ => discrete_convex_diff_mono hconv ?_
  have : i * D ≤ j * D := Nat.mul_le_mul_right D hij
  omega

/-- Clock telescoping identity (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 4):
`∑ i ∈ Icc a q, J(i*D, D) = J(a*D, h*D) + δ_{h*D} - h * δ_D` where `h = q - a + 1`. -/
theorem clock_telescoping_identity (H : ℕ → ℝ) (s D a q : ℕ) (haq : a ≤ q) :
    let h := q - a + 1
    let J := fun r u => H r - H (r + u) - H (s - u) + H s
    let δ := fun v => H (s - v) - H s
    ∑ i ∈ Icc a q, J (i * D) D = J (a * D) (h * D) + δ (h * D) - (h : ℝ) * δ D := by
  intro h J δ
  have hsum_step : ∀ n : ℕ,
      ∑ k ∈ range n, (H ((a + k) * D) - H ((a + k + 1) * D)) =
      H (a * D) - H ((a + n) * D) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have : a + (n + 1) = a + n + 1 := by omega
      rw [this]
      ring
  have hbij : ∑ i ∈ Icc a q, J (i * D) D = ∑ k ∈ range h, J ((a + k) * D) D := by
    refine Finset.sum_bij (fun i _ => i - a) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Icc] at hi
      simp only [mem_range, h]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      simp only [mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      simp only [mem_range, h] at hk
      refine ⟨a + k, ?_, ?_⟩
      · simp only [mem_Icc]
        omega
      · dsimp only; omega
    · intro i hi
      simp only [mem_Icc] at hi
      have : a + (i - a) = i := by omega
      rw [this]
  rw [hbij]
  have hsplit : ∑ k ∈ range h, J ((a + k) * D) D =
      (∑ k ∈ range h, (H ((a + k) * D) - H ((a + k + 1) * D))) -
      (h : ℝ) * (H (s - D) - H s) := by
    have : ∀ k, J ((a + k) * D) D =
        (H ((a + k) * D) - H ((a + k + 1) * D)) - (H (s - D) - H s) := by
      intro k
      simp only [J]
      have hmul : (a + k) * D + D = (a + k + 1) * D := by ring
      rw [hmul]
      ring
    simp_rw [this]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [hsplit, hsum_step h]
  simp only [J, δ]
  have hadd : a * D + h * D = (a + h) * D := by ring
  rw [hadd]
  ring

/-- Discrete convex secant bound (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 4, second line):
if `Y` is discrete convex and `2r ≤ s - v ≤ s` with `2r < s`, then
`Y(s - v) - Y(s) ≤ (v / (s - 2r)) * (Y(2r) - Y(s))`. -/
theorem discrete_convex_secant_bound {Y : ℕ → ℝ}
    (hconv : ∀ j, Y (j + 1) - Y j ≤ Y (j + 2) - Y (j + 1))
    {s r v : ℕ} (h1 : 2 * r ≤ s - v) (h2 : v ≤ s) (h3 : 2 * r < s) :
    Y (s - v) - Y s ≤ ((v : ℝ) / ((s - 2 * r : ℕ) : ℝ)) * (Y (2 * r) - Y s) := by
  have htel : ∀ a b : ℕ, a ≤ b →
      Y b - Y a = ∑ k ∈ range (b - a), (Y (a + k + 1) - Y (a + k)) := by
    intro a b hab
    have haux : ∀ n, ∑ k ∈ range n, (Y (a + k + 1) - Y (a + k)) = Y (a + n) - Y a := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        have : a + (n + 1) = a + n + 1 := by omega
        rw [this]
        ring
    rw [haux, Nat.add_sub_of_le hab]
  set m₁ := s - v - 2 * r
  have hden : 0 < ((s - 2 * r : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < s - 2 * r by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have hs_split : s - 2 * r = m₁ + v := by omega
  have hsum_left : Y (s - v) - Y (2 * r) =
      ∑ k ∈ range m₁, (Y (2 * r + k + 1) - Y (2 * r + k)) := htel (2 * r) (s - v) h1
  have hsum_right : Y s - Y (s - v) =
      ∑ j ∈ range v, (Y ((s - v) + j + 1) - Y ((s - v) + j)) := by
    simpa [Nat.sub_sub_self h2] using htel (s - v) s (Nat.sub_le s v)
  have hcross : (v : ℝ) * (Y (s - v) - Y (2 * r)) ≤ (m₁ : ℝ) * (Y s - Y (s - v)) := by
    rw [hsum_left, hsum_right]
    have hL : (v : ℝ) * ∑ k ∈ range m₁, (Y (2 * r + k + 1) - Y (2 * r + k)) =
        ∑ _j ∈ range v, ∑ k ∈ range m₁, (Y (2 * r + k + 1) - Y (2 * r + k)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    have hR : (m₁ : ℝ) * ∑ j ∈ range v, (Y ((s - v) + j + 1) - Y ((s - v) + j)) =
        ∑ j ∈ range v, ∑ _k ∈ range m₁, (Y ((s - v) + j + 1) - Y ((s - v) + j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [hL, hR]
    refine sum_le_sum fun j _ => sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    exact discrete_convex_diff_mono hconv (by omega)
  have hcast : ((s - 2 * r : ℕ) : ℝ) = (m₁ : ℝ) + (v : ℝ) := by
    exact_mod_cast hs_split
  rw [hcast]
  nlinarith

/-- Ordered-clock bound (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 4):
combining discrete convexity of `H`, telescoping, and the signed remainder bound yields
`h * J(q * D, D) ≤ G_m(r, u) + 2 * Δ_{r+u}`. -/
theorem ordered_clock_bound {H : ℕ → ℝ}
    (hconv : ∀ j, H (j + 1) - H j ≤ H (j + 2) - H (j + 1))
    (s D a q : ℕ) (haq : a ≤ q)
    {Gm Δru : ℝ}
    (hδu : 0 ≤ H (s - (q - a + 1) * D) - H s)
    (hδD : 0 ≤ H (s - D) - H s)
    (hδru : H (s - (a * D + (q - a + 1) * D)) - H s ≤ Δru)
    (hJGm : H (a * D) - H (a * D + (q - a + 1) * D) - H (s - (q - a + 1) * D) + H s ≤
      Gm + 2 * ((H (s - (a * D + (q - a + 1) * D)) - H s) - (H (s - (q - a + 1) * D) - H s))) :
    let h := q - a + 1
    let J := fun r u => H r - H (r + u) - H (s - u) + H s
    (h : ℝ) * J (q * D) D ≤ Gm + 2 * Δru := by
  intro h J
  have hle_sum : (h : ℝ) * J (q * D) D ≤ ∑ i ∈ Icc a q, J (i * D) D := by
    have hcard : (Icc a q).card = h := by simp [h, Nat.card_Icc]; omega
    calc
      (h : ℝ) * J (q * D) D = ∑ _i ∈ Icc a q, J (q * D) D := by
        rw [sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Icc a q, J (i * D) D := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_Icc] at hi
        simp only [J]
        have hstep := discrete_convex_step_antitone hconv D hi.2
        have h1 : q * D + D = (q + 1) * D := by ring
        have h2 : i * D + D = (i + 1) * D := by ring
        rw [h1, h2]
        linarith
  have htel := clock_telescoping_identity H s D a q haq
  dsimp only [J, h] at hle_sum htel ⊢
  have hh0 : (0 : ℝ) ≤ ((q - a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmulD : 0 ≤ ((q - a + 1 : ℕ) : ℝ) * (H (s - D) - H s) := mul_nonneg hh0 hδD
  linarith

/-- Conditional variance identity (`WILSON_CONDITIONAL_AFFINITY.md` Eq. 6):
`0 ≤ 2 * log(1 + T / M₀) - G_μ = -2 * log M₀ ≤ 2 * Δ_r`. -/
theorem conditional_variance_identity {α : Type*} (s : Finset α)
    (μ : α → ℝ) (A B : α → α → ℝ) {M₀ T Gμ Δr : ℝ}
    (hμ : ∀ x ∈ s, 0 ≤ μ x)
    (hA : ∀ x ∈ s, ∀ z ∈ s, 0 ≤ A x z)
    (hAB : ∀ x ∈ s, ∀ z ∈ s, (B x z) ^ 2 ≤ A x z)
    (hpos : ∀ x ∈ s, ∀ z ∈ s, 0 < Real.sqrt (A x z) + B x z)
    (hM₀def : M₀ = ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * B x z)
    (hTdef : T = ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * ((A x z - (B x z) ^ 2) / (Real.sqrt (A x z) + B x z)))
    (hGμdef : Gμ = 2 * Real.log (∑ x ∈ s, ∑ z ∈ s, μ x * μ z * Real.sqrt (A x z)))
    (hM₀pos : 0 < M₀) (hM₀le1 : M₀ ≤ 1) (hM₀low : Real.exp (-Δr) ≤ M₀) :
    0 ≤ 2 * Real.log (1 + T / M₀) - Gμ ∧
    2 * Real.log (1 + T / M₀) - Gμ = -2 * Real.log M₀ ∧
    -2 * Real.log M₀ ≤ 2 * Δr := by
  have hsum : M₀ + T = ∑ x ∈ s, ∑ z ∈ s, μ x * μ z * Real.sqrt (A x z) := by
    rw [hM₀def, hTdef, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    have hden := (hpos x hx z hz).ne'
    have hsq : (Real.sqrt (A x z)) ^ 2 = A x z := Real.sq_sqrt (hA x hx z hz)
    have hfrac : (A x z - (B x z) ^ 2) / (Real.sqrt (A x z) + B x z) =
        Real.sqrt (A x z) - B x z := by
      rw [div_eq_iff hden]
      nlinarith
    rw [hfrac]
    ring
  have hTnn : 0 ≤ T := by
    rw [hTdef]
    refine sum_nonneg fun x hx => sum_nonneg fun z hz => ?_
    exact mul_nonneg (mul_nonneg (hμ x hx) (hμ z hz))
      (div_nonneg (sub_nonneg.mpr (hAB x hx z hz)) (hpos x hx z hz).le)
  have hsum_pos : 0 < M₀ + T := by linarith
  have hratio : 1 + T / M₀ = (M₀ + T) / M₀ := by field_simp [hM₀pos.ne']
  have heq : 2 * Real.log (1 + T / M₀) - Gμ = -2 * Real.log M₀ := by
    rw [hratio, Real.log_div hsum_pos.ne' hM₀pos.ne', hGμdef, ← hsum]
    ring
  have hlogle : Real.log M₀ ≤ 0 := Real.log_nonpos hM₀pos.le hM₀le1
  have hlogge : -Δr ≤ Real.log M₀ := by
    have := Real.log_le_log (Real.exp_pos (-Δr)) hM₀low
    rwa [Real.log_exp] at this
  exact ⟨by linarith, heq, by linarith⟩

/-! ## Section 2: `WILSON_COARSE_PRESSURE.md` — Schatten Channel Monotonicity, Eqs. (5)–(6), (11) -/

/-- Fiberwise Cauchy-Schwarz channel monotonicity for the Gram kernel `M_q^* M_q`
(`WILSON_COARSE_PRESSURE.md` §2):
passing the first record through a stochastic channel `P(x, x')` increases every entry of
`G_q(y₁, y₂) = ∑_x √(q(x, y₁) q(x, y₂))`. -/
theorem gram_channel_entrywise_monotone {α β γ : Type*} (s : Finset α) (s' : Finset β)
    (q : α → γ → ℝ) (P : α → β → ℝ) (y₁ y₂ : γ)
    (hq1 : ∀ x ∈ s, 0 ≤ q x y₁) (hq2 : ∀ x ∈ s, 0 ≤ q x y₂)
    (hP : ∀ x ∈ s, ∀ x' ∈ s', 0 ≤ P x x')
    (hPsum : ∀ x ∈ s, ∑ x' ∈ s', P x x' = 1) :
    let q' : β → γ → ℝ := fun x' y => ∑ x ∈ s, q x y * P x x'
    ∑ x ∈ s, Real.sqrt (q x y₁ * q x y₂) ≤
      ∑ x' ∈ s', Real.sqrt (q' x' y₁ * q' x' y₂) := by
  intro q'
  have hlhs : ∑ x ∈ s, Real.sqrt (q x y₁ * q x y₂) =
      ∑ x' ∈ s', ∑ x ∈ s, Real.sqrt (q x y₁ * P x x') * Real.sqrt (q x y₂ * P x x') := by
    calc
      ∑ x ∈ s, Real.sqrt (q x y₁ * q x y₂)
          = ∑ x ∈ s, (∑ x' ∈ s', P x x') * Real.sqrt (q x y₁ * q x y₂) := by
            refine sum_congr rfl fun x hx => by rw [hPsum x hx, one_mul]
      _ = ∑ x ∈ s, ∑ x' ∈ s', P x x' * Real.sqrt (q x y₁ * q x y₂) := by
            refine sum_congr rfl fun x _ => sum_mul s' _ _
      _ = ∑ x' ∈ s', ∑ x ∈ s, P x x' * Real.sqrt (q x y₁ * q x y₂) := sum_comm
      _ = _ := by
            refine sum_congr rfl fun x' hx' => sum_congr rfl fun x hx => ?_
            have h1 := hq1 x hx
            have h2 := hq2 x hx
            have hp := hP x hx x' hx'
            rw [← Real.sqrt_mul (mul_nonneg h1 hp),
              show q x y₁ * P x x' * (q x y₂ * P x x') = (P x x') ^ 2 * (q x y₁ * q x y₂) by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]
  rw [hlhs]
  refine sum_le_sum fun x' hx' => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun x => Real.sqrt (q x y₁ * P x x'))
    (fun x => Real.sqrt (q x y₂ * P x x'))
  have hsq1 : ∑ x ∈ s, (Real.sqrt (q x y₁ * P x x')) ^ 2 = q' x' y₁ :=
    sum_congr rfl fun x hx => Real.sq_sqrt (mul_nonneg (hq1 x hx) (hP x hx x' hx'))
  have hsq2 : ∑ x ∈ s, (Real.sqrt (q x y₂ * P x x')) ^ 2 = q' x' y₂ :=
    sum_congr rfl fun x hx => Real.sq_sqrt (mul_nonneg (hq2 x hx) (hP x hx x' hx'))
  rw [hsq1, hsq2] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Finite matrix multiplication on index set `t`. -/
def matMul {γ : Type*} (t : Finset γ) (A B : γ → γ → ℝ) : γ → γ → ℝ :=
  fun i k => ∑ j ∈ t, A i j * B j k

/-- Positive matrix powers `A^(n+1)` on index set `t`. -/
def matPowSucc {γ : Type*} (t : Finset γ) (A : γ → γ → ℝ) : ℕ → γ → γ → ℝ
  | 0 => A
  | n + 1 => matMul t (matPowSucc t A n) A

theorem matPowSucc_nonneg {γ : Type*} (t : Finset γ) (A : γ → γ → ℝ)
    (hA : ∀ i ∈ t, ∀ j ∈ t, 0 ≤ A i j) :
    ∀ n, ∀ i ∈ t, ∀ j ∈ t, 0 ≤ matPowSucc t A n i j
  | 0, i, hi, j, hj => hA i hi j hj
  | n + 1, i, hi, j, hj =>
    sum_nonneg fun k hk => mul_nonneg (matPowSucc_nonneg t A hA n i hi k hk) (hA k hk j hj)

/-- Entrywise monotonicity of matrix powers for nonnegative kernels. -/
theorem matPowSucc_mono {γ : Type*} (t : Finset γ) (A B : γ → γ → ℝ)
    (hA : ∀ i ∈ t, ∀ j ∈ t, 0 ≤ A i j)
    (hAB : ∀ i ∈ t, ∀ j ∈ t, A i j ≤ B i j) :
    ∀ n, ∀ i ∈ t, ∀ j ∈ t, matPowSucc t A n i j ≤ matPowSucc t B n i j
  | 0, i, hi, j, hj => hAB i hi j hj
  | n + 1, i, hi, j, hj =>
    sum_le_sum fun k hk =>
      mul_le_mul (matPowSucc_mono t A B hA hAB n i hi k hk) (hAB k hk j hj)
        (hA k hk j hj)
        ((matPowSucc_nonneg t A hA n i hi k hk).trans
          (matPowSucc_mono t A B hA hAB n i hi k hk))

/-- Schatten `2m`-cost channel monotonicity (`WILSON_COARSE_PRESSURE.md` §2):
for every integer `m ≥ 1` (`n + 1`), passing the first record through a stochastic channel
cannot increase the Schatten cost `C_{n+1}(q) = -(log Tr((M_q^* M_q)^{n+1})) / (n + 1)`. -/
theorem schatten_channel_cost_monotone {α β γ : Type*} (s : Finset α) (s' : Finset β)
    (t : Finset γ) (q : α → γ → ℝ) (P : α → β → ℝ) (n : ℕ)
    (hq : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ q x y)
    (hP : ∀ x ∈ s, ∀ x' ∈ s', 0 ≤ P x x')
    (hPsum : ∀ x ∈ s, ∑ x' ∈ s', P x x' = 1)
    (htrpos : 0 < ∑ y ∈ t, matPowSucc t (fun y₁ y₂ => ∑ x ∈ s, Real.sqrt (q x y₁ * q x y₂)) n y y) :
    let Gq : γ → γ → ℝ := fun y₁ y₂ => ∑ x ∈ s, Real.sqrt (q x y₁ * q x y₂)
    let q' : β → γ → ℝ := fun x' y => ∑ x ∈ s, q x y * P x x'
    let Gq' : γ → γ → ℝ := fun y₁ y₂ => ∑ x' ∈ s', Real.sqrt (q' x' y₁ * q' x' y₂)
    (-(Real.log (∑ y ∈ t, matPowSucc t Gq' n y y))) / ((n + 1 : ℕ) : ℝ) ≤
      (-(Real.log (∑ y ∈ t, matPowSucc t Gq n y y))) / ((n + 1 : ℕ) : ℝ) := by
  intro Gq q' Gq'
  have hGq_nn : ∀ y₁ ∈ t, ∀ y₂ ∈ t, 0 ≤ Gq y₁ y₂ := fun _ _ _ _ =>
    sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hle : ∀ y₁ ∈ t, ∀ y₂ ∈ t, Gq y₁ y₂ ≤ Gq' y₁ y₂ := fun y₁ hy₁ y₂ hy₂ =>
    gram_channel_entrywise_monotone s s' q P y₁ y₂
      (fun x hx => hq x hx y₁ hy₁) (fun x hx => hq x hx y₂ hy₂) hP hPsum
  have htr : ∑ y ∈ t, matPowSucc t Gq n y y ≤ ∑ y ∈ t, matPowSucc t Gq' n y y :=
    sum_le_sum fun y hy => matPowSucc_mono t Gq Gq' hGq_nn hle n y hy y hy
  have hlog : Real.log (∑ y ∈ t, matPowSucc t Gq n y y) ≤
      Real.log (∑ y ∈ t, matPowSucc t Gq' n y y) := Real.log_le_log htrpos htr
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  exact div_le_div_of_nonneg_right (neg_le_neg hlog) hden.le

/-- Pointwise Hellinger-to-L1 bound: `(√a - √b)^2 ≤ |a - b|` for `a, b ≥ 0`. -/
theorem sqrt_sq_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

/-- Finite-sum Hilbert-Schmidt square-root distance bounded by L1 distance
(`WILSON_COARSE_PRESSURE.md` §2). -/
theorem sqrt_l2_le_l1 {ι : Type*} (s : Finset ι) (p' p : ι → ℝ)
    (hp' : ∀ i ∈ s, 0 ≤ p' i) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, (Real.sqrt (p' i) - Real.sqrt (p i)) ^ 2 ≤ ∑ i ∈ s, |p' i - p i| :=
  sum_le_sum fun i hi => sqrt_sq_le_abs_sub (hp' i hi) (hp i hi)

/-- Inverse-channel cost bound (`WILSON_COARSE_PRESSURE.md` Eqs. 5–6):
if `e^{-C/2} ≥ e^{-C_q/2} - √ε` with `ε ≥ 0` and `√ε * e^{C_q/2} ≤ 1/2`, then
`C ≤ C_q + 4 * √ε * e^{C_q/2}`. -/
theorem inverse_channel_cost_bound {C Cq ε : ℝ}
    (hstep : Real.exp (-Cq / 2) - Real.sqrt ε ≤ Real.exp (-C / 2))
    (hsmall : Real.sqrt ε * Real.exp (Cq / 2) ≤ 1 / 2) :
    C ≤ Cq + 4 * Real.sqrt ε * Real.exp (Cq / 2) := by
  set t := Real.sqrt ε * Real.exp (Cq / 2)
  have ht0 : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg ε) (Real.exp_pos _).le
  have h1t : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp (Cq / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hstep hexp_pos.le
  have hlhs : (Real.exp (-Cq / 2) - Real.sqrt ε) * Real.exp (Cq / 2) = 1 - t := by
    rw [sub_mul, ← Real.exp_add]
    have : -Cq / 2 + Cq / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hrhs : Real.exp (-C / 2) * Real.exp (Cq / 2) = Real.exp (-(C - Cq) / 2) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hlhs, hrhs] at hmul
  have hlog := Real.log_le_log h1t hmul
  rw [Real.log_exp] at hlog
  have hneg := neg_log_one_sub_le_two_mul ht0 hsmall
  linarith

/-- Exact single-step secant double inequality (`WILSON_COARSE_PRESSURE.md` §5):
for `a ≥ 2`, nonincreasing `g(t)/t` and convexity of `g` through `(R, 2R, aR)` give
`C₂(R) ≤ C_a(R) ≤ (2 - 2/a) * C₂(R)`. -/
theorem coarse_secant_double_bound {R a gR g2R gaR : ℝ} (hR : 0 < R) (ha : 2 ≤ a)
    (hmono : gaR / (a * R) ≤ g2R / (2 * R))
    (hconv : (a - 2) * (g2R - gR) ≤ gaR - g2R) :
    let C2 := gR - g2R / 2
    let Ca := gR - gaR / a
    C2 ≤ Ca ∧ Ca ≤ (2 - 2 / a) * C2 := by
  intro C2 Ca
  have ha0 : 0 < a := by linarith
  constructor
  · have hdiv : gaR / a ≤ g2R / 2 := by
      have h1 : gaR / (a * R) = (gaR / a) / R := by rw [div_div]
      have h2 : g2R / (2 * R) = (g2R / 2) / R := by rw [div_div]
      rw [h1, h2] at hmono
      exact (div_le_div_iff_of_pos_right hR).mp hmono
    dsimp only [C2, Ca]
    linarith
  · have hga : (a - 1) * g2R - (a - 2) * gR ≤ gaR := by linarith
    have hdiv : ((a - 1) * g2R - (a - 2) * gR) / a ≤ gaR / a :=
      div_le_div_of_nonneg_right hga ha0.le
    have hid : gR - ((a - 1) * g2R - (a - 2) * gR) / a = (2 - 2 / a) * (gR - g2R / 2) := by
      field_simp [ha0.ne']
      ring
    dsimp only [C2, Ca]
    linarith

/-- Exact four-step telescoping identity (`WILSON_COARSE_PRESSURE.md` §5, Eq. 11). -/
theorem coarse_telescoping_identity {X0 X1 X2 X3 X4 mj mj1 : ℝ}
    (hmj : 0 < mj) (hmj1 : 0 < mj1) :
    let a := 2 * mj1 / mj
    X0 / mj - X4 / (16 * mj1) =
      (1 / mj) * ((X0 - X1 / 2) + (X1 - X2 / 2) / 2 + (X2 - X3 / 2) / 4 + (X3 - X4 / a) / 8) := by
  intro a
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hmj1.ne') hmj.ne'
  simp only [a]
  field_simp [hmj.ne', hmj1.ne']
  ring

/-- Four-step telescoping double inequality (`WILSON_COARSE_PRESSURE.md` Eq. 11):
`U_{j,N} ≤ Δ^{raw}_{j,N} ≤ (2 - 2 / a_j) * U_{j,N}`. -/
theorem coarse_telescoping_double_bound {mj a c1 c2 c3 c4 ca4 : ℝ}
    (hmj : 0 < mj) (ha : 2 ≤ a)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hlo : c4 ≤ ca4) (hhi : ca4 ≤ (2 - 2 / a) * c4) :
    let U := (1 / mj) * (c1 + c2 / 2 + c3 / 4 + c4 / 8)
    let Δ := (1 / mj) * (c1 + c2 / 2 + c3 / 4 + ca4 / 8)
    U ≤ Δ ∧ Δ ≤ (2 - 2 / a) * U := by
  intro U Δ
  have ha0 : 0 < a := by linarith
  have hm0 : 0 ≤ 1 / mj := div_nonneg zero_le_one hmj.le
  have hcoef : 1 ≤ 2 - 2 / a := by
    have : 2 / a ≤ 1 := (div_le_one ha0).mpr ha
    linarith
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hm0
  · have hsum : c1 + c2 / 2 + c3 / 4 ≥ 0 := by linarith
    have hinner : c1 + c2 / 2 + c3 / 4 + ca4 / 8 ≤
        (2 - 2 / a) * (c1 + c2 / 2 + c3 / 4 + c4 / 8) := by
      nlinarith
    calc
      Δ = (1 / mj) * (c1 + c2 / 2 + c3 / 4 + ca4 / 8) := rfl
      _ ≤ (1 / mj) * ((2 - 2 / a) * (c1 + c2 / 2 + c3 / 4 + c4 / 8)) :=
        mul_le_mul_of_nonneg_left hinner hm0
      _ = (2 - 2 / a) * U := by simp only [U]; ring

/-! ## Section 3: `WILSON_ENTROPY_SEED.md` — Binary Comparison (4), ODE (5), Doubling (§5) -/

def seedY (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))
def seedV (x : ℝ) : ℝ := (1 + Real.exp x)⁻¹
def seedH (x : ℝ) : ℝ := seedY x + x * seedV x
def seedG (r x : ℝ) : ℝ := r * seedY (x / r) - seedY x
def seedD (r x : ℝ) : ℝ := 4 * seedG r x - r * seedH (x / r) + 4 * seedH x
def seedA (r x : ℝ) : ℝ := seedV (x / r) - seedV x

/-- Exact binary power-sum identity for `c = (1 + e^t)⁻¹`. -/
theorem binary_odds_log_rpow_sum (t w : ℝ) :
    let c := seedV t
    Real.log ((1 - c) ^ w + c ^ w) = seedY (w * t) - w * seedY t := by
  intro c
  have het : 0 < Real.exp t := Real.exp_pos t
  have hemt : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have h1et : 0 < 1 + Real.exp t := by linarith
  have h1emt : 0 < 1 + Real.exp (-t) := by linarith
  have h1mc : 1 - c = (1 + Real.exp (-t))⁻¹ := by
    simp only [c, seedV]
    rw [Real.exp_neg]
    field_simp [het.ne', h1et.ne']
    ring
  have hc_eq : c = Real.exp (-t) / (1 + Real.exp (-t)) := by
    simp only [c, seedV]
    rw [Real.exp_neg]
    field_simp [het.ne', h1et.ne']
    ring
  have hsum : (1 - c) ^ w + c ^ w = (1 + Real.exp (-(w * t))) / (1 + Real.exp (-t)) ^ w := by
    rw [h1mc, hc_eq, Real.inv_rpow h1emt.le, Real.div_rpow hemt.le h1emt.le, inv_eq_one_div,
      ← add_div, ← Real.exp_mul]
    congr 2; congr 1; ring
  have hnum : 0 < 1 + Real.exp (-(w * t)) := by positivity
  have hden : 0 < (1 + Real.exp (-t)) ^ w := Real.rpow_pos_of_pos h1emt w
  rw [hsum, Real.log_div hnum.ne' hden.ne', Real.log_rpow h1emt]
  rfl

/-- Exact binary Shannon entropy identity for `c = (1 + e^t)⁻¹`. -/
theorem binary_odds_shannon_entropy (t : ℝ) :
    let c := seedV t
    (-(1 - c)) * Real.log (1 - c) - c * Real.log c = seedH t := by
  intro c
  have het : 0 < Real.exp t := Real.exp_pos t
  have h1et : 0 < 1 + Real.exp t := by linarith
  have h1emt : 0 < 1 + Real.exp (-t) := by positivity
  have h1mc : 1 - c = (1 + Real.exp (-t))⁻¹ := by
    simp only [c, seedV]
    rw [Real.exp_neg]
    field_simp [het.ne', h1et.ne']
    ring
  have hlog1mc : Real.log (1 - c) = -seedY t := by
    rw [h1mc, Real.log_inv]; rfl
  have hlogc : Real.log c = -(t + seedY t) := by
    have hrel : 1 + Real.exp t = Real.exp t * (1 + Real.exp (-t)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    simp only [c, seedV]
    rw [Real.log_inv, hrel, Real.log_mul het.ne' h1emt.ne', Real.log_exp]
    simp only [seedY]
  rw [hlog1mc, hlogc]
  simp only [seedH, c]
  ring

/-- Largest atom exceeds `1/2` whenever the `r`-moment lies in the binary regime
`-log(∑ p_i^r) < (r - 1) * log 2`. -/
theorem largest_atom_gt_half {ι : Type*} (s : Finset ι) (p : ι → ℝ) {r : ℝ}
    (hr : 1 < r) (hp : ∀ i ∈ s, 0 < p i) (hsum : ∑ i ∈ s, p i = 1)
    (hbin : -Real.log (∑ i ∈ s, (p i) ^ r) < (r - 1) * Real.log 2) :
    ∃ i₀ ∈ s, 1 / 2 < p i₀ := by
  by_contra hall
  push_neg at hall
  have hpow_le : ∀ i ∈ s, (p i) ^ r ≤ p i * (1 / 2 : ℝ) ^ (r - 1) := by
    intro i hi
    have hpi := hp i hi
    have h1 : (p i) ^ (r - 1) ≤ (1 / 2 : ℝ) ^ (r - 1) :=
      Real.rpow_le_rpow hpi.le (hall i hi) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
    rwa [← Real.rpow_one_add' hpi.le (by linarith), add_sub_cancel] at h2
  have hsum_le : ∑ i ∈ s, (p i) ^ r ≤ (1 / 2 : ℝ) ^ (r - 1) := by
    calc
      ∑ i ∈ s, (p i) ^ r ≤ ∑ i ∈ s, p i * (1 / 2 : ℝ) ^ (r - 1) := sum_le_sum hpow_le
      _ = (∑ i ∈ s, p i) * (1 / 2 : ℝ) ^ (r - 1) := by rw [← sum_mul]
      _ = (1 / 2 : ℝ) ^ (r - 1) := by rw [hsum, one_mul]
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  have hsum_pos : 0 < ∑ i ∈ s, (p i) ^ r :=
    sum_pos (fun i hi => Real.rpow_pos_of_pos (hp i hi) r) hs_ne
  have hlog_le : Real.log (∑ i ∈ s, (p i) ^ r) ≤ Real.log ((1 / 2 : ℝ) ^ (r - 1)) :=
    Real.log_le_log hsum_pos hsum_le
  rw [Real.log_rpow (by positivity : (0 : ℝ) < 1 / 2), one_div, Real.log_inv] at hlog_le
  linarith

/-- Largest-atom domination by the matched binary list (`WILSON_ENTROPY_SEED.md` §2):
if `p_{i₀} > 1/2` and `∑ p_i^r = (1 - c)^r + c^r` with `0 < c < 1/2`, then `1 - c ≤ p_{i₀}`. -/
theorem largest_atom_ge_binary {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) {r c : ℝ}
    (hr : 1 < r) (hc0 : 0 < c)
    (hp : ∀ i ∈ s, 0 < p i) (hsum : ∑ i ∈ s, p i = 1)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hgt : 1 / 2 < p i₀)
    (hmatch : ∑ i ∈ s, (p i) ^ r = (1 - c) ^ r + c ^ r) :
    1 - c ≤ p i₀ := by
  have hpi₀_le : p i₀ ≤ 1 := by
    have := single_le_sum (fun i hi => (hp i hi).le) hi₀
    linarith
  have hrest_sum : ∑ i ∈ s.erase i₀, p i = 1 - p i₀ := by
    have hadd := add_sum_erase s p hi₀
    linarith
  have hrest_rpow : ∑ i ∈ s.erase i₀, (p i) ^ r ≤ (1 - p i₀) ^ r := by
    rw [← hrest_sum]
    exact sum_rpow_le_rpow_sum (s.erase i₀) p hr.le fun i hi => (hp i (mem_of_mem_erase hi)).le
  have hsplit : ∑ i ∈ s, (p i) ^ r = (p i₀) ^ r + ∑ i ∈ s.erase i₀, (p i) ^ r :=
    (add_sum_erase s (fun i => (p i) ^ r) hi₀).symm
  have hdom : (1 - c) ^ r + c ^ r ≤ (p i₀) ^ r + (1 - p i₀) ^ r := by linarith
  by_contra hlt
  push_neg at hlt
  have hstrict := binary_power_strictMono hr hgt.le hlt (by linarith)
  have h1mc : 1 - (1 - c) = c := by ring
  rw [h1mc] at hstrict
  linarith

/-- Earlier-clock binary power comparison (`WILSON_ENTROPY_SEED.md` Eq. 4):
for any finite positive probability list `p` with `-log(∑ p_i^r) = G(x) < (r - 1) log 2`,
`0 < u < 1 < r`, and `x > 0`,
`log(∑ p_i^u) ≥ Y(u*x/r) - u * Y(x/r)`. -/
theorem binary_power_lower_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    {r u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hr : 1 < r) (hx : 0 < x)
    (hp : ∀ i ∈ s, 0 < p i) (hsum : ∑ i ∈ s, p i = 1)
    (hmatch : -Real.log (∑ i ∈ s, (p i) ^ r) = seedG r x)
    (hbin : seedG r x < (r - 1) * Real.log 2) :
    seedY (u * x / r) - u * seedY (x / r) ≤ Real.log (∑ i ∈ s, (p i) ^ u) := by
  set t := x / r
  set c := seedV t
  have hr0 : 0 < r := by linarith
  have htpos : 0 < t := div_pos hx hr0
  have hc0 : 0 < c := by
    simp only [c, seedV]; positivity
  have hc1 : c < 1 / 2 := by
    simp only [c, seedV]
    have hgt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr htpos
    rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  have h1mc0 : 0 < 1 - c := by linarith
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  have hsumr_pos : 0 < ∑ i ∈ s, (p i) ^ r :=
    sum_pos (fun i hi => Real.rpow_pos_of_pos (hp i hi) r) hs_ne
  have hsumu_pos : 0 < ∑ i ∈ s, (p i) ^ u :=
    sum_pos (fun i hi => Real.rpow_pos_of_pos (hp i hi) u) hs_ne
  have hbin_r : Real.log ((1 - c) ^ r + c ^ r) = -seedG r x := by
    have h := binary_odds_log_rpow_sum t r
    have hrt : r * t = x := mul_div_cancel₀ x hr0.ne'
    rw [hrt] at h
    simp only [seedG]
    linarith
  have hsumr_eq : ∑ i ∈ s, (p i) ^ r = (1 - c) ^ r + c ^ r := by
    have hpos_bin : 0 < (1 - c) ^ r + c ^ r :=
      add_pos (Real.rpow_pos_of_pos h1mc0 r) (Real.rpow_pos_of_pos hc0 r)
    have hlog_eq : Real.log (∑ i ∈ s, (p i) ^ r) = Real.log ((1 - c) ^ r + c ^ r) := by linarith
    exact Real.log_injOn_pos hsumr_pos hpos_bin hlog_eq
  obtain ⟨i₀, hi₀, hgt⟩ := largest_atom_gt_half s p hr hp hsum (by linarith)
  have hdom : 1 - c ≤ p i₀ := largest_atom_ge_binary s p hr hc0 hp hsum hi₀ hgt hsumr_eq
  -- Apply the negative-power tangent residual with α = (u - 1) / (r - 1) < 0 at z₀ = c^(r - 1).
  set α := (u - 1) / (r - 1)
  have hα : α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  set z₀ := c ^ (r - 1)
  have hz₀ : 0 < z₀ := Real.rpow_pos_of_pos hc0 (r - 1)
  let R : ℝ → ℝ := fun z => z ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * (z - z₀)
  have hR_nn : ∀ z, 0 < z → 0 ≤ R z := fun z hz => rpow_tangent_nonneg hz hz₀ hα
  have hR_z0 : R z₀ = 0 := by simp [R]
  have hR_id : ∀ y : ℝ, 0 < y → y * (y ^ (r - 1)) ^ α = y ^ u := by
    intro y hy
    rw [← Real.rpow_mul hy.le]
    have hexp : (r - 1) * α = u - 1 := by
      simp only [α]
      field_simp [(show r - 1 ≠ 0 by linarith)]
    rw [hexp]
    have hadd := Real.rpow_add hy 1 (u - 1)
    rw [Real.rpow_one] at hadd
    have : 1 + (u - 1) = u := by ring
    rw [this] at hadd
    exact hadd.symm
  have hR_pow : ∀ y : ℝ, 0 < y → y * y ^ (r - 1) = y ^ r := by
    intro y hy
    have hadd := Real.rpow_add hy 1 (r - 1)
    rw [Real.rpow_one] at hadd
    have : 1 + (r - 1) = r := by ring
    rw [this] at hadd
    exact hadd.symm
  -- Average of `R(p_i^(r-1))` with weights `p_i`.
  have havg_p : ∑ i ∈ s, p i * R ((p i) ^ (r - 1)) =
      (∑ i ∈ s, (p i) ^ u) - z₀ ^ α - α * z₀ ^ (α - 1) * ((∑ i ∈ s, (p i) ^ r) - z₀) := by
    have hterm : ∀ i ∈ s, p i * R ((p i) ^ (r - 1)) =
        (p i) ^ u - z₀ ^ α * p i - α * z₀ ^ (α - 1) * (p i) ^ r + α * z₀ ^ (α - 1) * z₀ * p i := by
      intro i hi
      simp only [R]
      have h1 := hR_id (p i) (hp i hi)
      have h2 := hR_pow (p i) (hp i hi)
      calc
        p i * (((p i) ^ (r - 1)) ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * ((p i) ^ (r - 1) - z₀))
            = p i * ((p i) ^ (r - 1)) ^ α - z₀ ^ α * p i -
              α * z₀ ^ (α - 1) * (p i * (p i) ^ (r - 1)) + α * z₀ ^ (α - 1) * z₀ * p i := by ring
        _ = _ := by rw [h1, h2]
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hsum]
    ring
  -- Average for the matched binary distribution `(1 - c, c)`.
  have havg_bin : (1 - c) * R ((1 - c) ^ (r - 1)) =
      ((1 - c) ^ u + c ^ u) - z₀ ^ α - α * z₀ ^ (α - 1) * (((1 - c) ^ r + c ^ r) - z₀) := by
    have hadd_zero : (1 - c) * R ((1 - c) ^ (r - 1)) =
        (1 - c) * R ((1 - c) ^ (r - 1)) + c * R (c ^ (r - 1)) := by
      have : R (c ^ (r - 1)) = 0 := hR_z0
      rw [this, mul_zero, add_zero]
    rw [hadd_zero]
    simp only [R]
    have h1 := hR_id (1 - c) h1mc0
    have h2 := hR_pow (1 - c) h1mc0
    have h3 := hR_id c hc0
    have h4 := hR_pow c hc0
    calc
      (1 - c) * (((1 - c) ^ (r - 1)) ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * ((1 - c) ^ (r - 1) - z₀)) +
        c * ((c ^ (r - 1)) ^ α - z₀ ^ α - α * z₀ ^ (α - 1) * (c ^ (r - 1) - z₀))
          = ((1 - c) * ((1 - c) ^ (r - 1)) ^ α + c * (c ^ (r - 1)) ^ α) - z₀ ^ α * ((1 - c) + c) -
            α * z₀ ^ (α - 1) * (((1 - c) * (1 - c) ^ (r - 1) + c * c ^ (r - 1)) - z₀ * ((1 - c) + c)) := by ring
      _ = _ := by rw [h1, h2, h3, h4]; ring
  -- Drop all terms except `i₀`, then use monotonicity of `R` above `z₀`.
  have hsingle : p i₀ * R ((p i₀) ^ (r - 1)) ≤ ∑ i ∈ s, p i * R ((p i) ^ (r - 1)) :=
    single_le_sum (fun i hi => mul_nonneg (hp i hi).le (hR_nn _ (Real.rpow_pos_of_pos (hp i hi) _))) hi₀
  have hz0_le : z₀ ≤ (1 - c) ^ (r - 1) :=
    Real.rpow_le_rpow hc0.le (by linarith) (by linarith)
  have h1mc_le : (1 - c) ^ (r - 1) ≤ (p i₀) ^ (r - 1) :=
    Real.rpow_le_rpow h1mc0.le hdom (by linarith)
  have hR_le : R ((1 - c) ^ (r - 1)) ≤ R ((p i₀) ^ (r - 1)) :=
    rpow_tangent_mono hz₀ hz0_le h1mc_le hα
  have hR_1mc_nn : 0 ≤ R ((1 - c) ^ (r - 1)) := hR_nn _ (Real.rpow_pos_of_pos h1mc0 _)
  have hdom_term : (1 - c) * R ((1 - c) ^ (r - 1)) ≤ p i₀ * R ((p i₀) ^ (r - 1)) :=
    mul_le_mul hdom hR_le hR_1mc_nn (hp i₀ hi₀).le
  have hpow_u : (1 - c) ^ u + c ^ u ≤ ∑ i ∈ s, (p i) ^ u := by
    rw [hsumr_eq] at havg_p
    linarith
  have hbin_u_pos : 0 < (1 - c) ^ u + c ^ u :=
    add_pos (Real.rpow_pos_of_pos h1mc0 u) (Real.rpow_pos_of_pos hc0 u)
  have hlog_u := Real.log_le_log hbin_u_pos hpow_u
  have hbin_u_id := binary_odds_log_rpow_sum t u
  have hut : u * t = u * x / r := by simp only [t]; ring
  rw [hut] at hbin_u_id
  dsimp only [c, t] at hbin_u_id hlog_u
  linarith

/-- Companion binary Shannon entropy lower bound (`WILSON_ENTROPY_SEED.md` §2 / A41)
proved by the same tangent-residual method applied to `f(z) = -log z`:
`H(p) = ∑ (-p_i log p_i) ≥ H(x / r)`. -/
theorem binary_entropy_lower_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    {r x : ℝ} (hr : 1 < r) (hx : 0 < x)
    (hp : ∀ i ∈ s, 0 < p i) (hsum : ∑ i ∈ s, p i = 1)
    (hmatch : -Real.log (∑ i ∈ s, (p i) ^ r) = seedG r x)
    (hbin : seedG r x < (r - 1) * Real.log 2) :
    seedH (x / r) ≤ ∑ i ∈ s, -(p i * Real.log (p i)) := by
  set t := x / r
  set c := seedV t
  have hr0 : 0 < r := by linarith
  have htpos : 0 < t := div_pos hx hr0
  have hc0 : 0 < c := by simp only [c, seedV]; positivity
  have hc1 : c < 1 / 2 := by
    simp only [c, seedV]
    have hgt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr htpos
    rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  have h1mc0 : 0 < 1 - c := by linarith
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  have hsumr_pos : 0 < ∑ i ∈ s, (p i) ^ r :=
    sum_pos (fun i hi => Real.rpow_pos_of_pos (hp i hi) r) hs_ne
  have hbin_r : Real.log ((1 - c) ^ r + c ^ r) = -seedG r x := by
    have h := binary_odds_log_rpow_sum t r
    have hrt : r * t = x := mul_div_cancel₀ x hr0.ne'
    rw [hrt] at h
    simp only [seedG]
    linarith
  have hsumr_eq : ∑ i ∈ s, (p i) ^ r = (1 - c) ^ r + c ^ r := by
    have hpos_bin : 0 < (1 - c) ^ r + c ^ r :=
      add_pos (Real.rpow_pos_of_pos h1mc0 r) (Real.rpow_pos_of_pos hc0 r)
    exact Real.log_injOn_pos hsumr_pos hpos_bin (by linarith)
  obtain ⟨i₀, hi₀, hgt⟩ := largest_atom_gt_half s p hr hp hsum (by linarith)
  have hdom : 1 - c ≤ p i₀ := largest_atom_ge_binary s p hr hc0 hp hsum hi₀ hgt hsumr_eq
  -- Tangent residual of `-log z` at `z₀ = c^(r - 1)`: `R(z) = (z - z₀)/z₀ - log(z / z₀)`.
  set z₀ := c ^ (r - 1)
  have hz₀ : 0 < z₀ := Real.rpow_pos_of_pos hc0 (r - 1)
  let R : ℝ → ℝ := fun z => (z - z₀) / z₀ - Real.log (z / z₀)
  have hR_nn : ∀ z, 0 < z → 0 ≤ R z := by
    intro z hz
    have hlog := Real.log_le_sub_one_of_pos (div_pos hz hz₀)
    have : (z - z₀) / z₀ = z / z₀ - 1 := by field_simp [hz₀.ne']
    simp only [R]; linarith
  have hR_mono : ∀ z₁ z₂, z₀ ≤ z₁ → z₁ ≤ z₂ → R z₁ ≤ R z₂ := by
    intro z₁ z₂ h01 h12
    have hz₁ : 0 < z₁ := lt_of_lt_of_le hz₀ h01
    have hz₂ : 0 < z₂ := lt_of_lt_of_le hz₁ h12
    have hlog := Real.log_le_sub_one_of_pos (div_pos hz₂ hz₁)
    have hdiv_le : (z₂ - z₁) / z₁ ≤ (z₂ - z₁) / z₀ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr h12) hz₀ h01
    have hdiff_log : Real.log (z₂ / z₀) - Real.log (z₁ / z₀) = Real.log (z₂ / z₁) := by
      rw [Real.log_div hz₂.ne' hz₀.ne', Real.log_div hz₁.ne' hz₀.ne',
        Real.log_div hz₂.ne' hz₁.ne']
      ring
    have hfrac : (z₂ - z₁) / z₁ = z₂ / z₁ - 1 := by field_simp [hz₁.ne']
    have hfrac2 : (z₂ - z₀) / z₀ - (z₁ - z₀) / z₀ = (z₂ - z₁) / z₀ := by ring
    simp only [R]
    linarith
  have hR_z0 : R z₀ = 0 := by simp [R, div_self hz₀.ne']
  have hR_pow : ∀ y : ℝ, 0 < y → y * y ^ (r - 1) = y ^ r := by
    intro y hy
    have hadd := Real.rpow_add hy 1 (r - 1)
    rw [Real.rpow_one] at hadd
    have : 1 + (r - 1) = r := by ring
    rw [this] at hadd
    exact hadd.symm
  have havg_p : ∑ i ∈ s, p i * R ((p i) ^ (r - 1)) =
      (r - 1) * (∑ i ∈ s, -(p i * Real.log (p i))) + Real.log z₀ +
        ((∑ i ∈ s, (p i) ^ r) - z₀) / z₀ := by
    have hterm : ∀ i ∈ s, p i * R ((p i) ^ (r - 1)) =
        (r - 1) * -(p i * Real.log (p i)) + Real.log z₀ * p i +
          (p i) ^ r / z₀ - p i := by
      intro i hi
      have hpi := hp i hi
      have hpow := hR_pow (p i) hpi
      simp only [R]
      rw [Real.log_div (Real.rpow_pos_of_pos hpi (r - 1)).ne' hz₀.ne', Real.log_rpow hpi]
      have hsub : p i * (((p i) ^ (r - 1) - z₀) / z₀) = (p i) ^ r / z₀ - p i := by
        rw [sub_div, div_self hz₀.ne', mul_sub, mul_one, mul_div_assoc', hpow]
      linarith
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, hsum]
    have hdivsum : ∑ i ∈ s, (p i) ^ r / z₀ = (∑ i ∈ s, (p i) ^ r) / z₀ := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul]
    rw [hdivsum]
    field_simp [hz₀.ne']
    ring
  have havg_bin : (1 - c) * R ((1 - c) ^ (r - 1)) =
      (r - 1) * (-(1 - c) * Real.log (1 - c) - c * Real.log c) + Real.log z₀ +
        (((1 - c) ^ r + c ^ r) - z₀) / z₀ := by
    have hadd_zero : (1 - c) * R ((1 - c) ^ (r - 1)) =
        (1 - c) * R ((1 - c) ^ (r - 1)) + c * R (c ^ (r - 1)) := by
      rw [hR_z0, mul_zero, add_zero]
    rw [hadd_zero]
    simp only [R]
    rw [Real.log_div (Real.rpow_pos_of_pos h1mc0 (r - 1)).ne' hz₀.ne', Real.log_rpow h1mc0,
      Real.log_div (Real.rpow_pos_of_pos hc0 (r - 1)).ne' hz₀.ne', Real.log_rpow hc0]
    have h1 := hR_pow (1 - c) h1mc0
    have h2 := hR_pow c hc0
    have ha : (1 - c) * (((1 - c) ^ (r - 1) - z₀) / z₀) = (1 - c) ^ r / z₀ - (1 - c) := by
      rw [sub_div, div_self hz₀.ne', mul_sub, mul_one, mul_div_assoc', h1]
    have hb : c * ((c ^ (r - 1) - z₀) / z₀) = c ^ r / z₀ - c := by
      rw [← h2, show c ^ (r - 1) = z₀ from rfl, sub_self, zero_div, mul_zero,
        mul_div_cancel_right₀ _ hz₀.ne', sub_self]
    have hfrac : ((1 - c) ^ r + c ^ r - z₀) / z₀ = (1 - c) ^ r / z₀ + c ^ r / z₀ - 1 := by
      field_simp [hz₀.ne']
    linarith
  have hsingle : p i₀ * R ((p i₀) ^ (r - 1)) ≤ ∑ i ∈ s, p i * R ((p i) ^ (r - 1)) :=
    single_le_sum (fun i hi => mul_nonneg (hp i hi).le (hR_nn _ (Real.rpow_pos_of_pos (hp i hi) _))) hi₀
  have hz0_le : z₀ ≤ (1 - c) ^ (r - 1) :=
    Real.rpow_le_rpow hc0.le (by linarith) (by linarith)
  have h1mc_le : (1 - c) ^ (r - 1) ≤ (p i₀) ^ (r - 1) :=
    Real.rpow_le_rpow h1mc0.le hdom (by linarith)
  have hR_le : R ((1 - c) ^ (r - 1)) ≤ R ((p i₀) ^ (r - 1)) := hR_mono _ _ hz0_le h1mc_le
  have hdom_term : (1 - c) * R ((1 - c) ^ (r - 1)) ≤ p i₀ * R ((p i₀) ^ (r - 1)) :=
    mul_le_mul hdom hR_le (hR_nn _ (Real.rpow_pos_of_pos h1mc0 _)) (hp i₀ hi₀).le
  have hmul_ineq : (r - 1) * (-(1 - c) * Real.log (1 - c) - c * Real.log c) ≤
      (r - 1) * ∑ i ∈ s, -(p i * Real.log (p i)) := by
    rw [hsumr_eq] at havg_p
    linarith
  have hent := (mul_le_mul_iff_right₀ (show 0 < r - 1 by linarith)).mp hmul_ineq
  have hbin_H := binary_odds_shannon_entropy t
  dsimp only [c, t] at hbin_H hent
  linarith

/-- ODE escape inequality (`WILSON_ENTROPY_SEED.md` Eq. 5):
`Ṙ = 4R - r H_t - 3 r H_x + 4 H_0 ≤ D(x) - 3 r H_x` and `ẋ ≥ (3 r H_x - D(x)) / A(x)`. -/
theorem ode_escape_inequality {r x R Rdot xdot Ht Hx H0 : ℝ}
    (hr : 0 < r) (hR : R = seedG r x)
    (hRdot : Rdot = 4 * R - r * Ht - 3 * r * Hx + 4 * H0)
    (hHt : seedH (x / r) ≤ Ht) (hH0 : H0 ≤ seedH x)
    (hA : 0 < seedA r x) (hchain : Rdot = -seedA r x * xdot) :
    Rdot ≤ seedD r x - 3 * r * Hx ∧ (3 * r * Hx - seedD r x) / seedA r x ≤ xdot := by
  have h1 : Rdot ≤ seedD r x - 3 * r * Hx := by
    simp only [seedD]
    nlinarith [mul_le_mul_of_nonneg_left hHt hr.le]
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ hA]
  linarith

/-- General finite-box doubling amplification lemma (`WILSON_ENTROPY_SEED.md` §5 / J44):
if `u_j ≥ 0` and `C * u_{j+1} ≤ (C * u_j)^2` with `C > 0`, then `C * u_j ≤ (C * u_0)^(2^j)`. -/
theorem doubling_amplification {C : ℝ} (hC : 0 < C) (u : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hstep : ∀ j, C * u (j + 1) ≤ (C * u j) ^ 2) :
    ∀ j, C * u j ≤ (C * u 0) ^ (2 ^ j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hnn : 0 ≤ C * u j := mul_nonneg hC.le (hu j)
    calc
      C * u (j + 1) ≤ (C * u j) ^ 2 := hstep j
      _ ≤ ((C * u 0) ^ (2 ^ j)) ^ 2 := by nlinarith
      _ = (C * u 0) ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, pow_succ]

/-- Explicit 4900-amplification specialization (`WILSON_ENTROPY_SEED.md` §5). -/
theorem doubling_amplification_4900 (u : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hstep : ∀ j, 4900 * u (j + 1) ≤ (4900 * u j) ^ 2) :
    ∀ j, 4900 * u j ≤ (4900 * u 0) ^ (2 ^ j) :=
  doubling_amplification (by positivity : (0 : ℝ) < 4900) u hu hstep

/-- Exponential decay extraction from doubling amplification (`WILSON_ENTROPY_SEED.md` §5):
for `2 * t_j ≤ L` with `t_j = 2^j * m`, if `4900 * u_0 ≤ e^{-1196}` and
`z_L(L) - 1 ≤ (70 * u_j)^(L / t_j)`, then `z_L(L) - 1 ≤ e^{-1196 * L / m} ≤ e^{-L / (50 * s_0 * n)}`. -/
theorem doubling_exponential_decay (u : ℕ → ℝ) (j : ℕ) {m L s0 n zExc : ℝ}
    (hm : 0 < m)
    (hu : ∀ k, 0 ≤ u k) (hstep : ∀ k, 4900 * u (k + 1) ≤ (4900 * u k) ^ 2)
    (hinit : 4900 * u 0 ≤ Real.exp (-1196))
    (hL : 2 * ((2 : ℝ) ^ j * m) ≤ L)
    (hz : zExc ≤ (70 * u j) ^ (L / ((2 : ℝ) ^ j * m)))
    (hrate : 1 / (50 * s0 * n) ≤ 1196 / m) :
    zExc ≤ Real.exp (-1196 * (L / m)) ∧ zExc ≤ Real.exp (-L / (50 * s0 * n)) := by
  set tj : ℝ := (2 : ℝ) ^ j * m
  have htpos : 0 < tj := by positivity
  have hLpos : 0 < L := by linarith
  have hexp_pos : 0 < L / tj := div_pos hLpos htpos
  have hamp := doubling_amplification_4900 u hu hstep j
  have hpow_le : (4900 * u 0) ^ (2 ^ j) ≤ (Real.exp (-1196)) ^ (2 ^ j) :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (hu 0)) hinit (2 ^ j)
  have h70 : 70 * u j ≤ 4900 * u j := by linarith [hu j]
  have huj_bound : 70 * u j ≤ Real.exp (-1196 * (2 : ℝ) ^ j) := by
    calc
      70 * u j ≤ 4900 * u j := h70
      _ ≤ (4900 * u 0) ^ (2 ^ j) := hamp
      _ ≤ (Real.exp (-1196)) ^ (2 ^ j) := hpow_le
      _ = Real.exp (((2 ^ j : ℕ) : ℝ) * (-1196)) := (Real.exp_nat_mul (-1196) (2 ^ j)).symm
      _ = Real.exp (-1196 * (2 : ℝ) ^ j) := by push_cast; ring_nf
  have hrpow_le : (70 * u j) ^ (L / tj) ≤ (Real.exp (-1196 * (2 : ℝ) ^ j)) ^ (L / tj) :=
    Real.rpow_le_rpow (mul_nonneg (by positivity) (hu j)) huj_bound hexp_pos.le
  have hsimplify : (Real.exp (-1196 * (2 : ℝ) ^ j)) ^ (L / tj) = Real.exp (-1196 * (L / m)) := by
    rw [← Real.exp_mul]
    congr 1
    simp only [tj]
    have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    field_simp [hm.ne', h2j]
  have h1 : zExc ≤ Real.exp (-1196 * (L / m)) := hz.trans (hrpow_le.trans_eq hsimplify)
  have h2 : Real.exp (-1196 * (L / m)) ≤ Real.exp (-L / (50 * s0 * n)) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrate hLpos.le
    have hA : L * (1 / (50 * s0 * n)) = L / (50 * s0 * n) := by ring
    have hB : L * (1196 / m) = 1196 * (L / m) := by ring
    rw [neg_div]
    linarith
  exact ⟨h1, h1.trans h2⟩

/-- Three-step spatial side enlargement bound (`WILSON_ENTROPY_SEED.md` §5):
changing three spatial sides successively multiplies the excited log trace by at most `(2/(r-1))^3`. -/
theorem spatial_enlargement_three_steps {r Y0 Y1 Y2 Y3 : ℝ} (hr : 1 < r)
    (h1 : (r - 1) * Y1 ≤ 2 * Y0) (h2 : (r - 1) * Y2 ≤ 2 * Y1) (h3 : (r - 1) * Y3 ≤ 2 * Y2) :
    Y3 ≤ (2 / (r - 1)) ^ 3 * Y0 := by
  have hr1 : 0 < r - 1 := by linarith
  have hc : 0 ≤ 2 / (r - 1) := div_nonneg (by positivity) hr1.le
  have s1 : Y1 ≤ (2 / (r - 1)) * Y0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr1]; linarith
  have s2 : Y2 ≤ (2 / (r - 1)) * Y1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr1]; linarith
  have s3 : Y3 ≤ (2 / (r - 1)) * Y2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr1]; linarith
  calc
    Y3 ≤ (2 / (r - 1)) * Y2 := s3
    _ ≤ (2 / (r - 1)) * ((2 / (r - 1)) * Y1) := mul_le_mul_of_nonneg_left s2 hc
    _ ≤ (2 / (r - 1)) * ((2 / (r - 1)) * ((2 / (r - 1)) * Y0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 hc) hc
    _ = (2 / (r - 1)) ^ 3 * Y0 := by ring

/-! ## Section 4: `WILSON_ADJOINT_PRESSURE.md` — Eqs. (2), (3), (10) and Flux Ratio -/

/-- Exact 64-sector twisted partition sandwich (`WILSON_ADJOINT_PRESSURE.md` Eq. 3):
for `Z* = (1/8) * ∑_{ω ∈ Fin 64} Z_ω` with `0 < Z_ω ≤ Z` and `Z_0 = Z`,
`Z / 8 ≤ Z* ≤ 8 * Z` and `|log Z - log Z*| ≤ log 8`. -/
theorem adjoint_Zstar_sandwich (Zω : Fin 64 → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hpos : ∀ ω, 0 < Zω ω) (hle : ∀ ω, Zω ω ≤ Z) (h0 : Zω 0 = Z) :
    let Zstar := (1 / 8 : ℝ) * ∑ ω : Fin 64, Zω ω
    Z / 8 ≤ Zstar ∧ Zstar ≤ 8 * Z ∧ |Real.log Z - Real.log Zstar| ≤ Real.log 8 := by
  intro Zstar
  have hlow_sum : Z ≤ ∑ ω : Fin 64, Zω ω := by
    have := single_le_sum (f := Zω) (s := univ) (fun ω _ => (hpos ω).le) (mem_univ (0 : Fin 64))
    rwa [h0] at this
  have hhi_sum : ∑ ω : Fin 64, Zω ω ≤ 64 * Z := by
    calc
      ∑ ω : Fin 64, Zω ω ≤ ∑ _ω : Fin 64, Z := sum_le_sum fun ω _ => hle ω
      _ = 64 * Z := by simp
  have hlo : Z / 8 ≤ Zstar := by simp only [Zstar]; linarith
  have hhi : Zstar ≤ 8 * Z := by simp only [Zstar]; linarith
  have hZstar_pos : 0 < Zstar := by linarith
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_le]
  have hlog_lo : Real.log (Z / 8) ≤ Real.log Zstar := Real.log_le_log (by positivity) hlo
  have hlog_hi : Real.log Zstar ≤ Real.log (8 * Z) := Real.log_le_log hZstar_pos hhi
  rw [Real.log_div hZ.ne' (by norm_num)] at hlog_lo
  rw [Real.log_mul (by norm_num) hZ.ne'] at hlog_hi
  constructor <;> linarith

/-- Master log-comparison bound combining good-event restriction and polymer truncation
(`WILSON_ADJOINT_PRESSURE.md` §5):
if `(1 - p) * Z ≤ Z_good ≤ Z` (`0 ≤ p ≤ 1/2`) and `e^{-δ} Z_good ≤ Z_approx ≤ e^{δ} Z_good`,
then `|log Z - log Z_approx| ≤ 2 * p + δ`. -/
theorem log_good_event_truncation_error {Z Zgood Zapprox p δ : ℝ}
    (hZ : 0 < Z) (hZg : 0 < Zgood) (hZa : 0 < Zapprox)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hgood_lo : (1 - p) * Z ≤ Zgood) (hgood_hi : Zgood ≤ Z)
    (htrunc_lo : Real.exp (-δ) * Zgood ≤ Zapprox)
    (htrunc_hi : Zapprox ≤ Real.exp δ * Zgood) :
    |Real.log Z - Real.log Zapprox| ≤ 2 * p + δ := by
  have h1p : 0 < 1 - p := by linarith
  have hlog_glo : Real.log ((1 - p) * Z) ≤ Real.log Zgood :=
    Real.log_le_log (mul_pos h1p hZ) hgood_lo
  rw [Real.log_mul h1p.ne' hZ.ne'] at hlog_glo
  have hlog_ghi : Real.log Zgood ≤ Real.log Z := Real.log_le_log hZg hgood_hi
  have hneg := neg_log_one_sub_le_two_mul hp0 hp1
  have hlog_tlo : Real.log (Real.exp (-δ) * Zgood) ≤ Real.log Zapprox :=
    Real.log_le_log (mul_pos (Real.exp_pos _) hZg) htrunc_lo
  rw [Real.log_mul (Real.exp_pos _).ne' hZg.ne', Real.log_exp] at hlog_tlo
  have hlog_thi : Real.log Zapprox ≤ Real.log (Real.exp δ * Zgood) :=
    Real.log_le_log hZa htrunc_hi
  rw [Real.log_mul (Real.exp_pos _).ne' hZg.ne', Real.log_exp] at hlog_thi
  rw [abs_le]
  constructor <;> linarith

/-- Exact untwisted adjoint log-comparison bound (`WILSON_ADJOINT_PRESSURE.md` Eq. 2):
`|log Z - log Z_{K,0}| ≤ 36 * ξ`. -/
theorem adjoint_log_comparison_Z_K0 {Z Zgood ZK0 ξ : ℝ}
    (hZ : 0 < Z) (hZg : 0 < Zgood) (hZK0 : 0 < ZK0)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2048)
    (hgood_lo : (1 - 12 * ξ) * Z ≤ Zgood) (hgood_hi : Zgood ≤ Z)
    (htrunc_lo : Real.exp (-(12 * ξ)) * Zgood ≤ ZK0)
    (htrunc_hi : ZK0 ≤ Real.exp (12 * ξ) * Zgood) :
    |Real.log Z - Real.log ZK0| ≤ 36 * ξ := by
  have h := log_good_event_truncation_error hZ hZg hZK0 (by linarith) (by linarith)
    hgood_lo hgood_hi htrunc_lo htrunc_hi
  linarith

/-- Exact unconstrained adjoint log-comparison bound (`WILSON_ADJOINT_PRESSURE.md` Eq. 2):
`|log Z* - log Z_K| ≤ 1548 * ξ` and `|log Z - log Z_K| ≤ log 8 + 1548 * ξ`. -/
theorem adjoint_log_comparison_Z_K {Z Zstar ZstarGood ZK ξ : ℝ}
    (hZs : 0 < Zstar) (hZsg : 0 < ZstarGood) (hZK : 0 < ZK)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2048)
    (hsandwich : |Real.log Z - Real.log Zstar| ≤ Real.log 8)
    (hgood_lo : (1 - 768 * ξ) * Zstar ≤ ZstarGood) (hgood_hi : ZstarGood ≤ Zstar)
    (htrunc_lo : Real.exp (-(12 * ξ)) * ZstarGood ≤ ZK)
    (htrunc_hi : ZK ≤ Real.exp (12 * ξ) * ZstarGood) :
    |Real.log Zstar - Real.log ZK| ≤ 1548 * ξ ∧
    |Real.log Z - Real.log ZK| ≤ Real.log 8 + 1548 * ξ := by
  have h1 := log_good_event_truncation_error hZs hZsg hZK (by linarith) (by linarith)
    hgood_lo hgood_hi htrunc_lo htrunc_hi
  have h1' : |Real.log Zstar - Real.log ZK| ≤ 1548 * ξ := by linarith
  refine ⟨h1', ?_⟩
  have htri : |Real.log Z - Real.log ZK| ≤
      |Real.log Z - Real.log Zstar| + |Real.log Zstar - Real.log ZK| := by
    have : Real.log Z - Real.log ZK = (Real.log Z - Real.log Zstar) + (Real.log Zstar - Real.log ZK) := by
      ring
    rw [this]
    exact abs_add_le _ _
  linarith

/-- Lower bound on the zero-flux event probability under the adjoint weight `w_K`
(`WILSON_ADJOINT_PRESSURE.md` §5): `Z_{K,0} / (8 * Z_K) ≥ exp(-1584 * ξ) / 64`. -/
theorem adjoint_flux_zero_prob_lower {Z Zstar ZK0 ZK ξ : ℝ}
    (hZ : 0 < Z) (hZs : 0 < Zstar) (hZK0 : 0 < ZK0) (hZK : 0 < ZK)
    (hZs_hi : Zstar ≤ 8 * Z)
    (hK0 : |Real.log Z - Real.log ZK0| ≤ 36 * ξ)
    (hK : |Real.log Zstar - Real.log ZK| ≤ 1548 * ξ) :
    Real.exp (-1584 * ξ) / 64 ≤ ZK0 / (8 * ZK) := by
  have hlog_Zs : Real.log Zstar ≤ Real.log 8 + Real.log Z := by
    have := Real.log_le_log hZs hZs_hi
    rwa [Real.log_mul (by norm_num) hZ.ne'] at this
  have h1 := (abs_le.mp hK0).2
  have h2 := (abs_le.mp hK).1
  have hlog64 : Real.log 64 = 2 * Real.log 8 := by
    have : (64 : ℝ) = 8 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlog_ratio : Real.log (Real.exp (-1584 * ξ) / 64) ≤ Real.log (ZK0 / (8 * ZK)) := by
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, hlog64,
      Real.log_div hZK0.ne' (by positivity), Real.log_mul (by norm_num) hZK.ne']
    linarith
  have hposL : 0 < Real.exp (-1584 * ξ) / 64 := by positivity
  have hposR : 0 < ZK0 / (8 * ZK) := by positivity
  have hexp := Real.exp_le_exp.mpr hlog_ratio
  rwa [Real.exp_log hposL, Real.exp_log hposR] at hexp

/-- Two-box dyadic difference comparison bounds (`WILSON_ADJOINT_PRESSURE.md` Eq. 10):
for boxes of volumes `V₁ = m_j * n_j^4` and `V₂ = 16 * m_{j+1} * n_j^4`,
`|Δ^{raw}_j - Δ^K_j| ≤ (1/m_j + 1/(16 m_{j+1})) * log 8 + 3096 * n_j^4 * E` and
`|Δ^{raw}_j - Δ^{K,0}_j| ≤ 72 * n_j^4 * E`. -/
theorem adjoint_dyadic_diff_bounds {logZ1 logZ2 logZK1 logZK2 logZK01 logZK02 mj mj1 nj4 E : ℝ}
    (hmj : 0 < mj) (hmj1 : 0 < mj1)
    (hK1 : |logZ1 - logZK1| ≤ Real.log 8 + 1548 * (mj * nj4 * E))
    (hK2 : |logZ2 - logZK2| ≤ Real.log 8 + 1548 * (16 * mj1 * nj4 * E))
    (hK01 : |logZ1 - logZK01| ≤ 36 * (mj * nj4 * E))
    (hK02 : |logZ2 - logZK02| ≤ 36 * (16 * mj1 * nj4 * E)) :
    let Δraw := logZ1 / mj - logZ2 / (16 * mj1)
    let ΔK := logZK1 / mj - logZK2 / (16 * mj1)
    let ΔK0 := logZK01 / mj - logZK02 / (16 * mj1)
    |Δraw - ΔK| ≤ (1 / mj + 1 / (16 * mj1)) * Real.log 8 + 3096 * nj4 * E ∧
    |Δraw - ΔK0| ≤ 72 * nj4 * E := by
  intro Δraw ΔK ΔK0
  have h16m : 0 < 16 * mj1 := by positivity
  constructor
  · have hrew : Δraw - ΔK = (logZ1 - logZK1) / mj - (logZ2 - logZK2) / (16 * mj1) := by
      simp only [Δraw, ΔK]; ring
    rw [hrew]
    have htri : |(logZ1 - logZK1) / mj - (logZ2 - logZK2) / (16 * mj1)| ≤
        |logZ1 - logZK1| / mj + |logZ2 - logZK2| / (16 * mj1) := by
      calc
        |(logZ1 - logZK1) / mj - (logZ2 - logZK2) / (16 * mj1)|
            ≤ |(logZ1 - logZK1) / mj| + |(logZ2 - logZK2) / (16 * mj1)| := abs_sub _ _
        _ = |logZ1 - logZK1| / mj + |logZ2 - logZK2| / (16 * mj1) := by
          rw [abs_div, abs_div, abs_of_pos hmj, abs_of_pos h16m]
    have hd1 : |logZ1 - logZK1| / mj ≤ (Real.log 8 + 1548 * (mj * nj4 * E)) / mj :=
      div_le_div_of_nonneg_right hK1 hmj.le
    have hd2 : |logZ2 - logZK2| / (16 * mj1) ≤
        (Real.log 8 + 1548 * (16 * mj1 * nj4 * E)) / (16 * mj1) :=
      div_le_div_of_nonneg_right hK2 h16m.le
    have hsim : (Real.log 8 + 1548 * (mj * nj4 * E)) / mj +
        (Real.log 8 + 1548 * (16 * mj1 * nj4 * E)) / (16 * mj1) =
        (1 / mj + 1 / (16 * mj1)) * Real.log 8 + 3096 * nj4 * E := by
      field_simp [hmj.ne', hmj1.ne']
      ring
    linarith
  · have hrew : Δraw - ΔK0 = (logZ1 - logZK01) / mj - (logZ2 - logZK02) / (16 * mj1) := by
      simp only [Δraw, ΔK0]; ring
    rw [hrew]
    have htri : |(logZ1 - logZK01) / mj - (logZ2 - logZK02) / (16 * mj1)| ≤
        |logZ1 - logZK01| / mj + |logZ2 - logZK02| / (16 * mj1) := by
      calc
        |(logZ1 - logZK01) / mj - (logZ2 - logZK02) / (16 * mj1)|
            ≤ |(logZ1 - logZK01) / mj| + |(logZ2 - logZK02) / (16 * mj1)| := abs_sub _ _
        _ = |logZ1 - logZK01| / mj + |logZ2 - logZK02| / (16 * mj1) := by
          rw [abs_div, abs_div, abs_of_pos hmj, abs_of_pos h16m]
    have hd1 : |logZ1 - logZK01| / mj ≤ (36 * (mj * nj4 * E)) / mj :=
      div_le_div_of_nonneg_right hK01 hmj.le
    have hd2 : |logZ2 - logZK02| / (16 * mj1) ≤ (36 * (16 * mj1 * nj4 * E)) / (16 * mj1) :=
      div_le_div_of_nonneg_right hK02 h16m.le
    have hsim : (36 * (mj * nj4 * E)) / mj + (36 * (16 * mj1 * nj4 * E)) / (16 * mj1) =
        72 * nj4 * E := by
      field_simp [hmj.ne', hmj1.ne']
      ring
    linarith

/-! ## Axiom Audit: Verify every declared theorem uses only standard axioms -/

#print axioms neg_log_one_sub_le_two_mul
#print axioms rpow_tangent_nonneg
#print axioms rpow_tangent_mono
#print axioms rpow_lt_one_add_mul
#print axioms one_add_mul_lt_rpow
#print axioms binary_power_strictMono
#print axioms sum_rpow_le_rpow_sum
#print axioms kl_nonneg
#print axioms kl_chain_rule
#print axioms affinity_kl_identity
#print axioms three_cut_algebraic_identity
#print axioms three_cut_exact_remainder
#print axioms affinity_eq_quadratic_form
#print axioms quadratic_le_opNormSq_le_hs
#print axioms conditional_affinity_sandwich
#print axioms kernel_minkowski_step
#print axioms discrete_convex_diff_mono
#print axioms discrete_convex_step_antitone
#print axioms clock_telescoping_identity
#print axioms discrete_convex_secant_bound
#print axioms ordered_clock_bound
#print axioms conditional_variance_identity
#print axioms gram_channel_entrywise_monotone
#print axioms matPowSucc_nonneg
#print axioms matPowSucc_mono
#print axioms schatten_channel_cost_monotone
#print axioms sqrt_sq_le_abs_sub
#print axioms sqrt_l2_le_l1
#print axioms inverse_channel_cost_bound
#print axioms coarse_secant_double_bound
#print axioms coarse_telescoping_identity
#print axioms coarse_telescoping_double_bound
#print axioms binary_odds_log_rpow_sum
#print axioms binary_odds_shannon_entropy
#print axioms largest_atom_gt_half
#print axioms largest_atom_ge_binary
#print axioms binary_power_lower_bound
#print axioms binary_entropy_lower_bound
#print axioms ode_escape_inequality
#print axioms doubling_amplification
#print axioms doubling_amplification_4900
#print axioms doubling_exponential_decay
#print axioms spatial_enlargement_three_steps
#print axioms adjoint_Zstar_sandwich
#print axioms log_good_event_truncation_error
#print axioms adjoint_log_comparison_Z_K0
#print axioms adjoint_log_comparison_Z_K
#print axioms adjoint_flux_zero_prob_lower
#print axioms adjoint_dyadic_diff_bounds

end MassGapSwarm.RouteF.FrontierReductions

