/-
  Scalar parts of the winding trial, reflected products and time quotient.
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
namespace UnifiedTheory.Audit.WilsonWindingBandBounds
open Finset
open scoped RealInnerProductSpace


theorem norm_deficit (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ (1-x)+(1-y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem disjoint_cost (a b : ℝ) :
    (1+a)*(1+b)-1 = a+b+a*b := by ring

theorem half_trace (a b c d : ℝ) :
    4*a^2 = (a^2+b^2+c^2+d^2) +
     ((a^2+b^2-c^2-d^2)+(a^2-b^2+c^2-d^2)+(a^2-b^2-c^2+d^2)) := by ring

theorem reflected_extra (a b c u : ℝ) (ha : u^2 ≤ a)
    (hb : a-b ≤ 4*c) : (u^2-b)/4 ≤ c := by linarith

theorem reflected_pair (x z err : ℝ) (h : 1/4-err ≤ z)
    (hr : (z^2-err)/4 ≤ x) : 1/64 - 3*err/8 ≤ x := by
  nlinarith [sq_nonneg (z-1/4)]

theorem reflected_triple (x y err : ℝ) (hx : 1/64 - 3*err/8 ≤ x)
    (hy : (x-err)/4 ≤ y) : 1/256 - 11*err/32 ≤ y := by linarith

theorem triple_norm (g f : ℝ) (hf : 1/256-1/2048 ≤ f^2)
    (hp : 0 ≤ f) (h : f ≤ g + 3/128) : 1/32 ≤ g := by
  by_contra! h0
  have k : f ≤ 7/128 := by linarith
  nlinarith [sq_le_sq₀ hp (by norm_num : (0:ℝ) ≤ 7/128) |>.mpr k]

theorem shift_orthogonal (a W c : ℝ) (hw : 0 < W) (hc : 0 < c)
    (ha : 0 ≤ a) (h : c ≤ 2*a*W) : a/W ≤ 2*a^2/c := by
  rw [div_le_div_iff₀ hw hc]
  nlinarith [mul_le_mul_of_nonneg_left h ha]

theorem triple_telescope (a b c d e f : ℝ) :
    a*b*c-d*e*f = (a-d)*b*c+d*(b-e)*c+d*e*(c-f) := by ring

theorem triple_square (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem time_quotient (loss V r : ℝ) (hv : 1/1024 ≤ V)
    (hl : 0 ≤ loss) (hr : 1-loss/(2*V) ≤ r) :
    1-r ≤ 512*loss := by
  have hp : 0 < 2*V := by linarith
  have hh : loss/(2*V) ≤ 512*loss := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hv hl]
  linarith

theorem sector_power (n : ℕ) (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) :
    1-r^n ≤ (n:ℝ)*(1-r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hx := norm_deficit _ _ (pow_le_one₀ h h' (n := n)) h'
    linarith

theorem trace_lower {ι : Type} (s : Finset ι) (h : s.card = 7)
    (a : ι → ℝ) (δ : ℝ) (hp : ∀ i ∈ s, 1-δ ≤ a i) :
    8 - 7*δ ≤ 1 + ∑ i ∈ s, a i := by
  have ht := Finset.sum_le_sum hp
  rw [Finset.sum_const, h, nsmul_eq_mul] at ht
  norm_num at ht
  linarith

theorem exponent_window (p eps : ℝ) (h : 0 < 4-3*p-2*eps) :
    p + 2*(p-2+eps) < 0 := by linarith

theorem example_power :
    2*((11:ℝ)/10-2) = -9/5 := by norm_num

end UnifiedTheory.Audit.WilsonWindingBandBounds

