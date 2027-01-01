/-
  Algebraic checks for the target path, the Fourier bound and cut dissipation.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSpectralDegreeChecks
open Finset
open scoped RealInnerProductSpace


theorem circle_length (q t u : ℝ) (h : t^2+u^2=1) :
    ((1+t)/2)^2 + ((1-t)/2)^2 + 2*q*((1+t)/2)*((1-t)/2) +
      (2-2*q)*(u/2)^2 = 1 := by
  rw [show (u/2)^2 = (1-t^2)/4 by linarith]
  ring

theorem target_radius (q t : ℝ) :
    2 - 2*((1+t)/2*q+(1-t)/2) = (2-2*q)*((1+t)/2) := by ring

theorem density_squeeze (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hu : c ≤ 1) :
    1-x ≤ 1-c^2*x := by
  nlinarith [mul_le_mul_of_nonneg_right (show c^2 ≤ 1 by nlinarith) hx]

theorem orthant_loss (w l b x : ℝ) (h : w ≥ l-12*b*x) (hs : l ≥ 0) :
    w ≥ -(12*b*x) := by linarith

theorem four_word_cost (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem block_split (x y : ℝ) : (x+2*y)^2 ≤ 2*x^2+8*y^2 := by
  nlinarith [sq_nonneg (x-2*y)]

theorem derivative_coefficient (d b t : ℝ) (ht : t^2=12*d*b) :
    27*(6*b+(d+2*t)^2) ≤ 27*(6*b+2*d^2+96*d*b) := by
  linarith [block_split d t]

theorem mixed_cost (C : ℝ) (s d : ℕ) (b : ℝ) :
    C^(2*d)*b^s*b^s = C^(2*d)*b^(2*s) := by ring

theorem sum_over_support {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  exact sq_sum_le_card_mul_sum_sq

theorem spectral_projection (K t z r : ℝ)
    (hK : 0 ≤ K) (h : z ≤ K*(1-r)) (hr : t ≤ r) :
    z ≤ K*(1-t) := by nlinarith [mul_le_mul_of_nonneg_left hr hK]

theorem outside_prediction (mass low lapse cap : ℝ)
    (hc : 0 < cap) (h : low/cap ≤ mass) (hp : mass ≤ 1-lapse) :
    1-cap*(1-lapse) ≤ 1-low := by
  have hh := (div_le_iff₀ hc).mp (le_trans h hp)
  linarith

theorem heat_sum (E A : ℕ → ℝ) (B : ℝ)
    (h : ∀ k, A k ≤ B*(E k-E (k+1))) (n : ℕ) :
    ∑ k ∈ range n, A k ≤ B*(E 0-E n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [h n]

theorem approximate_floor (u w v e : ℝ)
    (hw : 0 ≤ w) (hv : 1-e ≤ v) (h : w*v ≤ u+e) :
    (w-u)/(1+w) ≤ e := by
  apply (div_le_iff₀ (by positivity : 0 < 1+w)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hv hw]

end UnifiedTheory.Audit.WilsonSpectralDegreeChecks
