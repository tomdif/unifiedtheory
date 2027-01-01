import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The exchange of the two slots when closing a cycle of three pairs gives
a lower bound on its Dirichlet energy. -/

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonSixCutExchange

/-- Changing the order of the last pair gives a plus sign on its closing edge. -/
theorem exchanged_triangle (u v w : ℝ) :
    (u-v)^2 + (v-w)^2 + (w+u)^2 =
      u^2 + v^2 + w^2 + (u-v+w)^2 := by ring

/-- Integrating against a positive six-cut coupling costs only its three edge
energies. The vertex and edge bounds are sums, so domination on average suffices. -/
theorem exchange_dirichlet {X : Type*} [MeasurableSpace X] (Γ : Measure X)
    (u v w : X → ℝ) {α C variance cost : ℝ} (hC : 0 < C)
    (edges_integrable : Integrable
      (fun x => (u x-v x)^2 + (v x-w x)^2 + (w x+u x)^2) Γ)
    (nodes_integrable : Integrable (fun x => (u x)^2+(v x)^2+(w x)^2) Γ)
    (nodes : 3 * α * variance ≤ ∫ x, (u x)^2+(v x)^2+(w x)^2 ∂Γ)
    (edges : (∫ x, (u x-v x)^2 + (v x-w x)^2 + (w x+u x)^2 ∂Γ) ≤ 6 * C * cost) :
    α * variance / (2 * C) ≤ cost := by
  have hle := integral_mono nodes_integrable edges_integrable (fun x => by
    change (u x)^2 + (v x)^2 + (w x)^2 ≤
      (u x-v x)^2 + (v x-w x)^2 + (w x+u x)^2
    rw [exchanged_triangle]
    exact le_add_of_nonneg_right (sq_nonneg _))
  apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
  nlinarith only [nodes, hle, edges]

/-- A relative error in recognizing a level preserves an exit-flow floor,
including when the level has arbitrarily small positive probability. -/
theorem exit_floor_of_recognition {p b error flow : ℝ}
    (hp : 0 ≤ p) (hhalf : p ≤ 1 / 2) (he : error ≤ p / 32)
    (hl : p - error ≤ b) (hu : b ≤ p + error)
    (hflow : b * (1-b) / 2 - error ≤ flow) : p / 8 ≤ flow := by
  have hb : (31/32 : ℝ) * p ≤ b := by linarith
  have hc : (31/64 : ℝ) ≤ 1-b := by linarith
  have hmul := mul_le_mul hb hc (by norm_num : (0:ℝ) ≤ 31/64)
    (by linarith : 0 ≤ b)
  linarith

/-- Combining the two level integrals after splitting at a median. -/
theorem combine_level_coverage {mass₁ mass₂ exit₁ exit₂ E₁ E₂ s : ℝ}
    (hm₁ : 0 < mass₁) (hm₂ : 0 < mass₂) (hs : 0 ≤ s)
    (h₁ : exit₁^2 ≤ 32 * E₁ * mass₁) (h₂ : exit₂^2 ≤ 32 * E₂ * mass₂)
    (hcover : s * (mass₁ + mass₂) ≤ exit₁ + exit₂) :
    s^2 * (mass₁ + mass₂) ≤ 32 * (E₁ + E₂) := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hs (by linarith :
    0 ≤ mass₁ + mass₂)) hcover 2
  have hadd := add_le_add (mul_le_mul_of_nonneg_right h₁ hm₂.le)
    (mul_le_mul_of_nonneg_right h₂ hm₁.le)
  have hp := mul_le_mul_of_nonneg_right hsq (mul_pos hm₁ hm₂).le
  apply (mul_le_mul_iff_right₀ (show 0 < (mass₁+mass₂)*(mass₁*mass₂) by positivity)).mp
  nlinarith only [hp, sq_nonneg (exit₁*mass₂-exit₂*mass₁),
    mul_le_mul_of_nonneg_right hadd (add_pos hm₁ hm₂).le]

end UnifiedTheory.Clay.YangMills.WilsonSixCutExchange
