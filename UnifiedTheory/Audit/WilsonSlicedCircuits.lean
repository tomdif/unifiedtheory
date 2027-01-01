/-
Finite inequalities in WILSON_SLICED_CIRCUITS.md.
The topology, traversal, counting inputs and Haar integration are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSlicedCircuits

-- One finite decision, with no restriction on how its descendants are chosen.
theorem row {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hh : ∀ i ∈ s, h i ≤ 1)
    (hrow : ∑ i ∈ s, w i ≤ 1) :
    ∑ i ∈ s, w i * h i ≤ 1 := by
  refine le_trans (sum_le_sum ?_) hrow
  intro i hi
  exact mul_le_of_le_one_right (hw i hi) (hh i hi)

-- A two-ended walk can be counted by splitting it into two parts.
theorem endpoint {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∑ i ∈ s, f i ^ 2 = ∑ i ∈ s, g i ^ 2) :
    ∑ i ∈ s, f i * g i ≤ ∑ i ∈ s, f i ^ 2 := by
  have hv : ∑ i ∈ s, 2 * (f i * g i) ≤ ∑ i ∈ s, (f i ^ 2 + g i ^ 2) := by
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i - g i)]
  rw [← mul_sum, sum_add_distrib, ← h] at hv
  linarith

-- For each fixed face, averaging the order of the axes gives
-- proportions 3:2:1 for the three types.
theorem isotropic_price :
    (0.26046:ℝ)^6 < 0.194^3 * 0.2776^2 * 0.555 := by norm_num

theorem isotropic_root :
    (0.0154:ℝ)^3 * 0.07055^2 * 0.555 < 0.0465^6 := by norm_num

theorem activate (s a : ℝ) (hs : s ≤ 0.019222) (ha : a ≤ 0.0154) :
    s + 2*a*0.2776 / (1-3*0.2776) < 0.07055 := by
  norm_num
  linarith

theorem second_used (a : ℝ) (ha : a ≤ 0.0154) :
    2*a + 3*0.2776 < 1 := by linarith

theorem second_isolated (a : ℝ) (ha : a ≤ 0.0154) :
    a+4*0.2776*(2*a+3*0.2776) < 1 := by linarith

theorem second_adjacent (a : ℝ) (ha : a ≤ 0.0154) :
    a+0.2776+3*0.2776*(a+3*0.2776) < 1 := by linarith

theorem other_slots (a b : ℝ) (ha : a ≤ 0.0154) (hb : b ≤ 0.07055) :
    2*(a+b) ≤ 0.1719 := by linarith

theorem forced (q : ℝ) (hq : q ≤ 0.1719) : q+0.555 < 1 := by linarith

theorem double (q : ℝ) (hq : q ≤ 0.1719) :
    q+2*0.555*(q+0.555) < 1 := by linarith

theorem short_side (q : ℝ) (hq : q ≤ 0.1719) :
    q+0.555+0.555*(q+0.555*(q+0.555*(q+0.555))) < 1 := by linarith

theorem euler_exponent (V E F : ℤ) (h : V-E+F ≤ 2) :
    V+F ≤ 2+E := by linarith

theorem pairing_four : (2:ℝ)^2 * 3 / 6 = 2 := by norm_num
theorem pairing_six : (2:ℝ)^3 * 15 / 24 = 5 := by norm_num

theorem area_margin (u : ℝ) (h : u ≤ 0.24461797649618) :
    u * 1.064 < 0.26046 := by linarith

end UnifiedTheory.Audit.WilsonSlicedCircuits
