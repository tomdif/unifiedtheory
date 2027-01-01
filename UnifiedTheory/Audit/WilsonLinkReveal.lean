/-
Projection, information decay and trace comparisons in WILSON_LINK_REVEAL.md.
The measure-theoretic and Wilson inputs are analytic.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset Set
open scoped RealInnerProductSpace
namespace UnifiedTheory.Audit.WilsonLinkReveal

/-- The projections can have overlapping ranges. -/
theorem projected_scores {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (x : E) (p : ι → E)
    (h : ∀ i ∈ s, ⟪x, p i⟫ = ‖p i‖ ^ 2) :
    (∑ i ∈ s, ‖p i‖ ^ 2) ^ 2 ≤ ‖x‖ ^ 2 * ‖∑ i ∈ s, p i‖ ^ 2 := by
  have hp : ⟪x, ∑ i ∈ s, p i⟫ = ∑ i ∈ s, ‖p i‖ ^ 2 := by
    rw [inner_sum]
    exact sum_congr rfl h
  have hc := real_inner_mul_inner_self_le x (∑ i ∈ s, p i)
  rw [hp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
  rw [sq (∑ i ∈ s, ‖p i‖ ^ 2)]
  exact hc

theorem rate_control {W V J : ℝ} (hw : 0 ≤ W) (hc : W ^ 2 ≤ V * J) :
    W ≤ (J / W) * V := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, div_zero, zero_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  nlinarith

/-- Integrated differential comparison including the zero-response convention. -/
theorem retained_information {T : ℝ} (ht : 0 ≤ T) (V A W J : ℝ → ℝ)
    (cv : ContinuousOn V (Icc 0 T)) (ca : ContinuousOn A (Icc 0 T)) (az : A 0 = 0)
    (dv : ∀ t ∈ Ioo 0 T, HasDerivAt V (-W t) t)
    (da : ∀ t ∈ Ioo 0 T, HasDerivAt A (J t / W t) t)
    (hw : ∀ t ∈ Ioo 0 T, 0 ≤ W t)
    (hc : ∀ t ∈ Ioo 0 T, W t ^ 2 ≤ V t * J t) :
    Real.exp (-A T) * V 0 ≤ V T := by
  have hm : MonotoneOn (fun t => Real.exp (A t) * V t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      ((Real.continuous_exp.comp_continuousOn ca).mul cv)
      (f' := fun t => Real.exp (A t) * (J t / W t) * V t + Real.exp (A t) * (-W t))
    · intro t h
      have h' : t ∈ Ioo 0 T := by simpa only [interior_Icc] using h
      exact ((da t h').exp.mul (dv t h')).hasDerivWithinAt
    · intro t h
      rw [interior_Icc] at h
      have hr := rate_control (hw t h) (hc t h)
      nlinarith only [mul_le_mul_of_nonneg_left hr (Real.exp_pos (A t)).le]
  have h := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change Real.exp (A 0) * V 0 ≤ Real.exp (A T) * V T at h
  rw [az, Real.exp_zero, one_mul] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos (A T))]
  exact h

theorem clock_comparison {z v w a c d : ℝ}
    (hz : z ≤ v) (ha : c ≤ a) (hl : a * v ≤ w) (hu : w ≤ c * v + 2 * d) :
    (a - c) * z ≤ 2 * d := by
  nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha)]

theorem clock_step {z y a c : ℝ}
    (hzy : z ≤ y) (h : (a - c) * z ≤ 2 * (y - z)) :
    (1 + max (a - c) 0 / 2) * z ≤ y := by
  rcases le_total (a - c) 0 with h1 | h1
  · rw [max_eq_right h1]
    simpa using hzy
  · rw [max_eq_left h1]
    linarith

theorem clock_chain (v r : ℕ → ℝ) (m : ℕ)
    (hr : ∀ i < m, 0 ≤ r i) (h : ∀ i < m, (1 + r i) * v i ≤ v (i + 1)) :
    (∏ i ∈ Finset.range m, (1 + r i)) * v 0 ≤ v m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm _ (1 + r m), mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (ih (fun i h' => hr i (by omega)) (fun i h' => h i (by omega)))
      (by linarith [hr m (by omega)])) (h m (by omega))

theorem zero_diagonal {w j δ : ℝ} (hw : 0 < w) (h : |j - w| ≤ 2 * δ * w) :
    j / w ≤ 1 + 2 * δ := by
  rw [div_le_iff₀ hw]
  nlinarith [(abs_le.mp h).2]

theorem polynomial_cap {w j wd jd δ : ℝ}
    (hw : 0 < w) (hd : 0 < wd) (hwd : wd ≤ w)
    (he : |(j - w) - (jd - wd)| ≤ 2 * δ * w) :
    j / w ≤ 1 + 2 * δ + max (jd - wd) 0 / wd := by
  have hk := (abs_le.mp he).2
  have hv := div_le_div_of_nonneg_left (le_max_right (jd - wd) 0) hd hwd
  calc
    j / w ≤ 1 + 2 * δ + max (jd - wd) 0 / w := by
      rw [div_le_iff₀ hw, add_mul, div_mul_cancel₀ _ hw.ne']
      nlinarith [le_max_left (jd - wd) 0]
    _ ≤ _ := by linarith only [hv]

/-- The affinity increment on a prefix, compared to averaging either pin. -/
theorem prefix_weight {x y l : ℝ} (hl : 0 ≤ l) :
    x * y * l ≤ ((x ^ 2 + y ^ 2) / 2) * l := by
  apply mul_le_mul_of_nonneg_right _ hl
  nlinarith [sq_nonneg (x - y)]

/-- An active prefix has overlap at least half its average probability. -/
theorem active_prefix {x y l : ℝ} (hl : 0 ≤ l) (h : x ^ 2 + y ^ 2 ≤ 4 * x * y) :
    ((x ^ 2 + y ^ 2) / 2) * l ≤ 2 * (x * y * l) := by
  nlinarith only [mul_le_mul_of_nonneg_right h hl]

/-- d is the deficit at stopping. At most the remaining affinity on exited
    branches can be charged after stopping. -/
theorem stopping_loss {d u v m a : ℝ}
    (hd : d ≤ u) (hu : u ≤ 2 * d) (hv : d ≤ v)
    (ht : v ≤ d + a) (ha : 2 * a ≤ m) (hm : m - a ≤ d) :
    v ≤ 2 * u ∧ u ≤ 2 * v := by
  constructor <;> linarith

/-- A variance estimate for the affinity, plus a bound on its mean loss,
    implies a purity estimate. -/
theorem pairing_purity {purity mean cost : ℝ}
    (h : mean ^ 2 ≤ purity) (hz : 0 ≤ mean) (hc : 1 - mean ≤ cost) :
    (max (1 - cost) 0) ^ 2 ≤ purity := by
  have hm : max (1 - cost) 0 ≤ mean := max_le (by linarith) hz
  exact le_trans (pow_le_pow_left₀ (le_max_right _ _) hm 2) h

/-- A rounded-down sufficient upper bound for the twice-charged stopped sum. -/
theorem stopped_target {purity mean cost : ℝ}
    (h : mean ^ 2 ≤ purity) (hc : 1 - mean ≤ 2 * cost)
    (hu : cost ≤ 16032 / 1000000) :
    9369 / 10000 ≤ purity := by
  have hm : 967936 / 1000000 ≤ mean := by linarith
  nlinarith only [hm, h, sq_nonneg (mean - 967936 / 1000000)]

end UnifiedTheory.Audit.WilsonLinkReveal
