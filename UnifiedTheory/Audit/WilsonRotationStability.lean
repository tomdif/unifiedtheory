/-
Finite identities and scalar bounds from WILSON_ROTATION_STABILITY.md.
The orbit derivatives, conditional laws and limit arguments are analytical.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset

namespace UnifiedTheory.Audit.WilsonRotationStability

theorem two_neighbors {ι : Type*} (s : Finset ι) (p f : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * (f i - f j) ^ 2) =
    2 * ((∑ i ∈ s, p i) * (∑ i ∈ s, p i * f i ^ 2) -
      (∑ i ∈ s, p i * f i) ^ 2) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((p i * f i ^ 2) * p j + p i * (p j * f j ^ 2) -
          2 * ((p i * f i) * (p j * f j))) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
        ring

theorem smaller_score {y z : ℝ} (h : 4 * z ^ 2 ≤ y ^ 2) :
    y ^ 2 ≤ 4 * (y + z) ^ 2 := by
  nlinarith [sq_nonneg (y + 2 * z)]

theorem product_tail {x y : ℝ} : y ^ 2 ≤ (x - y) ^ 2 + 2 * x * y := by
  nlinarith [sq_nonneg x]

theorem large_mean {l b q : ℝ} (h : 2 * b ≤ l)
    (hb : 0 ≤ b) (hm : l ≤ b + q) :
    b ^ 2 ≤ q ^ 2 ∧ l ^ 2 ≤ 4 * q ^ 2 := by
  have hq : b ≤ q := by linarith
  have h2 : l ≤ 2 * q := by linarith
  constructor
  · nlinarith
  · nlinarith

theorem two_tails {small large d total : ℝ} (hd : d ≤ 1)
    (ht : 0 ≤ total) (hs : small ≤ 4 * total * d + 4 * total)
    (hl : large ≤ 4 * total) :
    2 * (small + large) ≤ 24 * total := by
  nlinarith [mul_le_mul_of_nonneg_left hd ht]

theorem clipped_cost {high low t : ℝ}
    (hh : high ≤ 4 * (24 * t) + 4 * (4 * t) + 2 * (96 * t)) :
    low + high ≤ low + 304 * t := by linarith

theorem gradient_rounding {u v r : ℝ}
    (hu : 0 ≤ u) (hv : v ^ 2 ≤ 352) (hr : r ≤ u) :
    u + 2 * v * u + r ≤ 40 * u := by
  have hv' : v ≤ 19 := by nlinarith [sq_nonneg (v - 19)]
  nlinarith [mul_le_mul_of_nonneg_right hv' hu]

theorem accepted_tail {j t : ℝ} (hj : 1 ≤ j) (ht : 0 ≤ t) :
    (32 + 48 * j) * t ≤ 80 * j * t := by
  nlinarith [mul_le_mul_of_nonneg_right hj ht]

theorem fails_floor {a k M r : ℝ} (ha : 0 < a)
    (h : M ≤ a * r) (hr : r < k) : M < k * a := by
  linarith [mul_lt_mul_of_pos_left hr ha]

end UnifiedTheory.Audit.WilsonRotationStability
