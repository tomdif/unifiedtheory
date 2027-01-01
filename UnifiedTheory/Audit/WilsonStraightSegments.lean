/-
Finite algebra used in WILSON_STRAIGHT_SEGMENTS.md.
The measure comparison, Wilson geometry and continuum statements are analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonStraightSegments

/-- Cancellation over the extra indices in the inversion of the frame averages. -/
theorem alternating_subsets {ι : Type*} (s : Finset ι) (hs : s.Nonempty) :
    (∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card) = 0 := by
  have h := prod_one_add (f := fun _ : ι => (-1 : ℝ)) s
  simpa [prod_const, hs.ne_empty] using h.symm

/-- Each derivative on a set of labels occurs once for every subset. -/
theorem derivative_multiplicity {ι : Type*} (s : Finset ι) (x : ℝ) :
    (∑ _u ∈ s.powerset, x) = 2 ^ s.card * x := by
  simp [card_powerset]

/-- The product expansion bounds all high-weight components at once.
    w i is the squared norm of the centered density in slot i,
    z i is the exponential of the scaled length of the slot. -/
theorem support_tail {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) :
    r * (∑ t ∈ s.powerset, if r ≤ ∏ i ∈ t, z i then ∏ i ∈ t, w i else 0)
      ≤ ∏ i ∈ s, (1 + z i * w i) := by
  rw [prod_one_add, mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [prod_mul_distrib]
  split
  · exact mul_le_mul_of_nonneg_right ‹_› (prod_nonneg fun i _ => hw i)
  · rw [mul_zero]
    exact mul_nonneg (prod_nonneg fun i _ => hz i) (prod_nonneg fun i _ => hw i)

theorem keep_long_slots {l u r k : ℝ}
    (hu : u ≤ 7 * k) (h : r ≤ l + u) : r - 7 * k ≤ l := by linarith

theorem inverse_density {d : ℝ} (hd : 0 ≤ d) (hh : d ≤ 1 / 2) :
    1 ≤ (1 - d) * (1 + 2 * d) := by
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hh)]

theorem short_and_long {b k r v p f g : ℝ}
    (hp : p ≤ 12 * b * k + 8 * k + v - r)
    (hf : f ≤ 12 * b * k + 2 * k + 2 * v)
    (hg : g ≤ p + f) :
    g ≤ (24 * b + 10) * k + 3 * v - r := by linarith

theorem combine_frames {b k r v g d l : ℝ}
    (hg : g ≤ (24 * b + 10) * k + 3 * v - r)
    (hd : d ≤ (12 * b + l) * k) :
    g + 2 * d ≤ (48 * b + 10 + 2 * l) * k + 3 * v - r := by linarith

theorem residual {p y e : ℝ} (hy : y ≤ p + e) : y - p ≤ e := by linarith

end UnifiedTheory.Audit.WilsonStraightSegments
