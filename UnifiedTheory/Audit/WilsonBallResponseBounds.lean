/-
  Finite deductions for the ball response and the weighted form calculation.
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
namespace UnifiedTheory.Audit.WilsonBallResponseBounds
open Finset
open scoped RealInnerProductSpace


theorem resolvent_remainder (x : ℝ) (hx : 0 ≤ x) :
    x^2 - 3*x + 4*x/(1+x) = x*(x-1)^2/(1+x) := by
  field_simp
  ring

theorem response_tangent (x : ℝ) (hx : 0 ≤ x) :
    3*x - 4*(x/(1+x)) ≤ x^2 := by
  have e := resolvent_remainder x hx
  have h := div_nonneg (mul_nonneg hx (sq_nonneg (x-1))) (show 0 ≤ 1+x by positivity)
  rw [← e] at h
  rw [← mul_div_assoc]
  linarith only [h]

theorem fischer_degree (lam j k w a b : ℝ) (hw : 0 < w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : (lam-2*(j+k))*w = a+2*b) :
    2*(j+k) ≤ lam := by
  exact le_of_sub_nonneg (nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (lam-2*(j+k))*w) hw)

theorem active_second (lam j : ℝ) (hj : 1 ≤ j) (hl : 2*(j+3) ≤ lam) :
    4/3 ≤ lam/6 := by linarith

theorem response_gap (x : ℝ) (h : 4/3 ≤ x) :
    x/(1+x) + x/14 ≤ x/2 := by
  have hp : 0 < 1+x := by linarith
  rw [← le_sub_iff_add_le, div_le_iff₀ hp]
  nlinarith

theorem response_first : (1:ℝ)/(1+1) = 1/2 := by norm_num

theorem coefficient_minimum (h u x : ℝ) (hx : 0 ≤ x) :
    (h-u)^2 + x*u^2 - x/(1+x)*h^2 = ((1+x)*u-h)^2/(1+x) := by
  field_simp
  ring

theorem normalized_radial (V : ℝ) :
    (V - 2*V/3 = V/3) ∧ (V - 4*V/3 + V/2 = V/6) ∧
      4*(2*V/3) = 8*(V/3) := by
  constructor
  · ring
  constructor <;> ring

theorem weighted_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (q e : ℝ)
    (hu : ‖u‖^2 ≤ q+e) (hv : ‖v‖^2 ≤ q+e) (huv : q-e ≤ ⟪u,v⟫) :
    ‖u-v‖^2 ≤ 4*e := by
  rw [norm_sub_sq_real]
  linarith

theorem sum_bound {ι : Type*} [Fintype ι]
    (q v d e : ι → ℝ) (a b : ℝ)
    (h : ∀ i, 3*q i - 4*d i ≤ v i)
    (hd : ∀ i, d i + a*e i ≤ b) :
    3*(∑ i, q i) - 4*(∑ _i : ι, b) + 4*a*(∑ i, e i) ≤ ∑ i, v i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by linarith [h i, hd i])

theorem scaled_rate (I K : ℝ) (hi : 0 < I) :
    (3*I-K-I)/(I/2) = 4*(1-K/(2*I)) := by
  field_simp
  ring

theorem localization (U E Z D M c K I t err : ℝ)
    (hm : 0 < M) (he : 0 ≤ E)
    (hu : U ≤ M*D+I*E) (hl : (3*I-K)*E + 4*t*Z - err ≤ U)
    (hc : c*M ≤ 2*I-K) :
    c*E + (4*t*Z-err)/M ≤ D := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_right hc he]

theorem witness (K I t J : ℝ)
    (h : I/3 + t*(256*J) ≤ K/6) :
    2*I + 1536*t*J ≤ K := by linarith

theorem response_margin (a b q e s : ℝ) (h : a ≤ b+e)
    (k : b+s/14 ≤ q/2) : a ≤ q/2-s/14+e := by linarith

theorem pair_combine (X Y Z W H D V E r : ℝ)
    (hx : X ≤ W + H)
    (hp : X + Y ≤ (1+r)*W + 2*H)
    (hy : Z - (3/400)*(X+W) - (X-3*W+4*D)/(3/200) ≤ Y)
    (hd : D - (3/800)*Z + V ≤ (10001/20000)*W + E) :
    (-r-3/200-2/150)*W + (4/(3/200))*(V-E) ≤
      (1+3/400+200/3)*H := by
  linarith

theorem pair_rate (r : ℝ) (hr : r ≤ -305/10000) :
    (6/100000)*(1+3/400+200/3) < 2*(-r-3/200-2/150) := by
  linarith

theorem paired_response (x : ℝ) (hx : 0 ≤ x) :
    (x-2*x/(1+x))^2 ≤ x^2 - 3*x + 4*x/(1+x) := by
  rw [resolvent_remainder x hx]
  field_simp
  nlinarith [mul_nonneg hx (sq_nonneg (x-1))]

theorem response_norm (x : ℝ) (hx : 0 ≤ x) :
    (2*x/(1+x))^2 ≤ x := by
  field_simp
  nlinarith [mul_nonneg hx (sq_nonneg (x-1))]

end UnifiedTheory.Audit.WilsonBallResponseBounds
