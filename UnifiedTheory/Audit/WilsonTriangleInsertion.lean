/-
  Minorizing a triangle by squares and adding a pair with no convolution floor.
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
namespace UnifiedTheory.Audit.WilsonTriangleInsertion
open Finset
open scoped RealInnerProductSpace


theorem insert_point (a b c d v H : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) (hv : 0≤v) (h1 : b ≤ H) (h2 : c ≤ H) :
    (a*b)*(c*d)*v ≤ H^2*(a*v*d) := by
  have h3 : b*c ≤ H^2 := by
    rw [sq]
    exact mul_le_mul h1 h2 hc (hb.trans h1)
  linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ a*v*d by positivity)]

theorem two_end_sum {ι : Type*} (s : Finset ι) (g f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (g i*g j)*(f i*f j) = (∑ i ∈ s, g i*f i)^2 := by
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem weighted_square {ι : Type*} (s : Finset ι) (v f : ι → ℝ)
    (h : ∀ i, 0 ≤ v i) :
    (∑ i ∈ s, v i*f i)^2 ≤ (∑ i ∈ s, v i) * (∑ i ∈ s, v i*(f i)^2) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (v i))
                                    (fun i => Real.sqrt (v i)*f i)
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (h _)] at hs
  exact hs

theorem minorant_result (V H A B C : ℝ)
    (hv : 0 ≤ V) (h1 : A^2 ≤ V*B) (h2 : B ≤ H^2*C) :
    A^2 ≤ H^2*V*C := by
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hv]

theorem at_one_density (V H F R : ℝ) (hh : 0 < H)
    (h : (1*F)^2 ≤ H^2*1*R) (hv : V = 1) :
    F^2/H^2 ≤ R*V := by
  rw [hv,div_le_iff₀ (by positivity)]
  linarith

theorem three_factors (a b c L : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : b ≤ L) (h2 : c ≤ L) :
    a*b*c ≤ a*L^2 := by
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hc (hb.trans h1)) ha

theorem triangle_mass (F G u v H W : ℝ)
    (h : (F*G)^2 ≤ H^2*v*W) (hu : 0 ≤ u) (h1 : u ≤ F*G) :
    u^2 ≤ H^2*v*W := (pow_le_pow_left₀ hu h1 2).trans h

theorem three_to_seven (F M v H W : ℝ)
    (h : (F*(M*M))^2 ≤ H^2*v*W) :
    F^2*M^4 ≤ H^2*v*W := by
  linarith

theorem pair_cost (u v M H x : ℝ) (hx : 0 ≤ x)
    (h : u ≤ H) (h2 : (M*v)^2 ≤ H^2*u*x) :
    (M*v)^2 ≤ H^3*x := by
  linarith only [h2, mul_le_mul_of_nonneg_left h (show 0 ≤ H^2*x by positivity)]

end UnifiedTheory.Audit.WilsonTriangleInsertion
