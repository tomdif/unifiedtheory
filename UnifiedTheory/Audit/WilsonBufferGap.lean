/-
Finite comparisons in WILSON_BUFFER_GAP.md. The Wilson cut bounds and
geometric coefficients are inputs. The Hilbert estimates apply to
arbitrary real inner product spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset
open scoped RealInnerProductSpace

namespace UnifiedTheory.Audit.WilsonBufferGap
section Angles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r : ℝ} {x p q : E}

theorem two_inner_le (p q : E) :
    2 * ⟪p, q⟫ ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  have h := sq_nonneg ‖p - q‖
  rw [norm_sub_sq_real] at h
  linarith

theorem scaled_square (x p : E) (a : ℝ) :
    2 * a * ⟪x, p⟫ ≤ a ^ 2 * ‖x‖ ^ 2 + ‖p‖ ^ 2 := by
  have h := two_inner_le (a • x) p
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h]

theorem pair_sum (hr : 0 ≤ r) (h : ⟪p, q⟫ ≤ r * ‖p‖ * ‖q‖) :
    ‖p + q‖ ^ 2 ≤ (1 + r) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  rw [norm_add_sq_real]
  linarith only [h, mul_nonneg hr (sq_nonneg (‖p‖ - ‖q‖))]

theorem projected_sum (hr : 0 ≤ r) (h : ⟪p, q⟫ ≤ r * ‖p‖ * ‖q‖)
    (hp : ⟪x, p⟫ = ‖p‖ ^ 2) (hq : ⟪x, q⟫ = ‖q‖ ^ 2) :
    ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ (1 + r) * ‖x‖ ^ 2 := by
  have hs := scaled_square x (p + q) (1 + r)
  rw [inner_add_right, hp, hq] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 1 + r by linarith)
  linarith only [hs, pair_sum hr h]

theorem pair_gap (hr : 0 ≤ r) (h : ⟪p, q⟫ ≤ r * ‖p‖ * ‖q‖)
    (hp : ⟪x, p⟫ = ‖p‖ ^ 2) (hq : ⟪x, q⟫ = ‖q‖ ^ 2) :
    (1 - r) * ‖x‖ ^ 2 ≤ ‖x - p‖ ^ 2 + ‖x - q‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, hp, hq]
  linarith only [projected_sum hr h hp hq]

theorem residual_identity (hp : ⟪x, p⟫ = ‖p‖ ^ 2) :
    ⟪x, x - p⟫ = ‖x - p‖ ^ 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hp]
  ring

/-- The only potentially negative terms along a chain come from adjacent updates. -/
theorem mixed_bound (hr : 0 ≤ r) (hc : r ≤ 1) (h : ⟪p, q⟫ ≤ r * ‖p‖ * ‖q‖)
    (hp : ⟪x, p⟫ = ‖p‖ ^ 2) (hq : ⟪x, q⟫ = ‖q‖ ^ 2) :
    -(r * (‖x - p‖ ^ 2 + ‖x - q‖ ^ 2)) ≤ 2 * ⟪x - p, x - q⟫ := by
  have hs := scaled_square x ((x - p) + (x - q)) (1 - r)
  rw [inner_add_right, residual_identity hp, residual_identity hq, norm_add_sq_real] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left (pair_gap hr h hp hq) (sub_nonneg.mpr hc)]

end Angles

section Localization

theorem chain_lower {ι : Type*} (s : Finset ι) (mass cross : ι → ℝ)
    {h z r : ℝ} (hr : 0 ≤ r)
    (hneigh : ∀ i ∈ s, -(r * mass i) ≤ cross i)
    (hdeg : ∑ i ∈ s, mass i ≤ 2 * h)
    (hcomm : h + ∑ i ∈ s, cross i ≤ z) :
    (1 - 2 * r) * h ≤ z := by
  have hh := sum_le_sum hneigh
  rw [sum_neg_distrib, ← mul_sum] at hh
  linarith only [hh, hcomm, mul_le_mul_of_nonneg_left hdeg hr]

theorem four_axes {a b c d e r : ℝ} (hr : 0 ≤ r)
    (ha : r * a ≤ b) (hb : r * b ≤ c) (hc : r * c ≤ d) (hd : r * d ≤ e) :
    r ^ 4 * a ≤ e := by
  have h := (mul_le_mul_of_nonneg_left ha hr).trans hb
  have g := (mul_le_mul_of_nonneg_left h hr).trans hc
  linarith only [(mul_le_mul_of_nonneg_left g hr).trans hd]

theorem allow_signed {h v A C : ℝ} (hv : |v| ≤ h) :
    C * v ≤ A * v + |C - A| * h := by
  have p := mul_le_mul_of_nonneg_left hv (abs_nonneg (C-A))
  rw [← abs_mul] at p
  linarith only [(le_abs_self _).trans p]

theorem allow_commuting {h v A C : ℝ} (hv : 0 ≤ v) (hh : v ≤ h) :
    C * v ≤ A * v + max (C - A) 0 * h := by
  have w := mul_le_mul (le_max_left (C-A) (0 : ℝ)) hh hv (le_max_right _ _)
  linarith only [w]

theorem collect {ι : Type*} (s : Finset ι) (mixed c cost : ι → ℝ)
    {A D h : ℝ} (hp : ∀ i ∈ s, c i * mixed i ≤ A * mixed i + cost i * h) :
    D * h + ∑ i ∈ s, c i * mixed i ≤
      A * (h + ∑ i ∈ s, mixed i) + (D - A + ∑ i ∈ s, cost i) * h := by
  have g := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at g
  linarith only [g]

theorem block_gap {h z lam Y C A g : ℝ}
    (ha : 0 < A) (hh : 0 ≤ h) (hlo : lam * h ≤ Y)
    (hhi : Y ≤ A * z + C * h) (hcheck : C + A * g ≤ lam) :
    g * h ≤ z := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [hlo, hhi, mul_le_mul_of_nonneg_right hcheck hh]

theorem plain_cost :
    let u := 1 - (1 : ℝ) / 512
    1 - u ^ 2 + 8 * (u - u ^ 2) + 32 * (u ^ 2 - u ^ 3) + 16 * (u ^ 2 - u ^ 4)
      + u ^ 2 * (4 / 25) < (1 - 2 * (1 / 8)) ^ 4 := by
  norm_num

theorem gap_64 {h z Y : ℝ} (hh : 0 ≤ h)
    (hlo : (1 - 2 * (1 / 8)) ^ 4 * h ≤ Y)
    (hhi : Y ≤ (96084 / 100000) * z + (159789335 / 1000000000) * h) :
    4 / 25 * h ≤ z :=
  block_gap (by norm_num) hh hlo hhi (by norm_num)

end Localization

section Sweep

theorem triangular_norm (x y : ℝ) :
    (26 * x + 54 * y) ^ 2 + (26 * y) ^ 2 ≤ 65 ^ 2 * (x ^ 2 + y ^ 2) := by
  linarith only [sq_nonneg (3549 * x - 1404 * y), sq_nonneg y]

theorem layer_bound {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a ≤ 26 * x + 54 * y) (ho : b ≤ 26 * y) :
    a ^ 2 + b ^ 2 ≤ 65 ^ 2 * (x ^ 2 + y ^ 2) :=
  (add_le_add (pow_le_pow_left₀ ha he 2) (pow_le_pow_left₀ hb ho 2)).trans
    (triangular_norm x y)

theorem sweep_contraction {x y E g : ℝ} (hg : 0 < g)
    (hlo : g * y ≤ E) (hhi : E ≤ 65 ^ 2 * (x - y)) :
    y ≤ 65 ^ 2 / (65 ^ 2 + g) * x := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hlo, hhi]

theorem rate_64 :
    ((3 : ℝ) / 500) ^ 2 * (65 ^ 2 + 4 / 25) < 4 / 25 := by norm_num

end Sweep

section Ratios

/-- If a mean - one density h lies in [a,b], this is the secant upper bound
    on the positive part of h - 1, before integrating. -/
theorem positive_part {a b h : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (hmin : a ≤ h) (hmax : h ≤ b) :
    (b - a) * max (h - 1) 0 ≤ (b - 1) * (h - a) := by
  rcases le_total (h - 1) 0 with h0|h0
  · rw [max_eq_right h0, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hmin)
  · rw [max_eq_left h0]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hmax)]

/-- The factor of four in the projective diameter estimate. -/
theorem secant_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (1 - a ^ 2) * (b ^ 2 - 1) / (b ^ 2 - a ^ 2) ≤ (b - a) / (b + a) := by
  have hp : 0 < b ^ 2 - a ^ 2 := by
    rw [sq_sub_sq]
    have hb := ha.trans hab
    exact mul_pos (by linarith) (by linarith)
  have hb := ha.trans hab
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ b + a by positivity) (sq_nonneg (a * b - 1))]

theorem ratio_eighth {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : b ≤ 9 / 7 * a) : (b - a) / (b + a) ≤ 1 / 8 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

end Ratios

end UnifiedTheory.Audit.WilsonBufferGap
