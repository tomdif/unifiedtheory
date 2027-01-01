/-
Algebra for the pressure slopes, barrier and sweep arguments.
The spectral lists, their analytic comparisons, conditioning, weighted
semigroup estimates, and passage to limits are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonSlopeBarrierTests

theorem slope_drop (g₁ g₂ g₅ b : ℝ)
    (h : g₂-b ≤ (g₁-b)/4) (h5 : b ≤ g₅) :
    (g₁-g₅)/4 ≤ 3*g₁/4 + 5*g₅/4 - 2*g₂ := by linarith

theorem slope_upper (s z v y w r W : ℝ)
    (hs : 4*s=z-v+3*y/4+w/4-r)
    (hz : z ≤ W) (hv : 0 ≤ v)
    (hy : y ≤ W) (hw : w ≤ W) (hr : 0 ≤ r) :
    s ≤ W/2 := by linarith

theorem pressure_margin :
    (2:ℝ)*(1+1/5+1/25)<3*(24/25)^3 := by norm_num

theorem four_slopes (p q r s W : ℝ)
    (hp : p-q ≤ 2*W) (hq : q-r ≤ 2*W/5) (hr : r-s ≤ 2*W/25)
    (hs : s ≤ (1-(24/25)^3)*p) (hw : 0 ≤ W) :
    p ≤ 3*W := by linarith

theorem pressure_increase (x y c W : ℝ)
    (h : y ≤ x+(5^4-1)*c) (hc : c ≤ 3*W) :
    y ≤ x+1872*W := by linarith

theorem clock_room : (4:ℝ)*338*189*4*2048^2/10^32 ≤ 1/10^18 := by
  norm_num

theorem near_multipliers :
    (2:ℝ)*8^6/(6*10^18)<1/4 ∧ (2:ℝ)*8/10^18<1/4 ∧
    (8:ℝ)*2/10^18<1/4 := by norm_num

theorem barrier_max (b v f t : ℝ) (hv : 0 < v)
    (h : b*v ≤ f+t) (hf : f ≤ v/2) (ht : t ≤ b*v/4) :
    b ≤ 1 := by
  by_contra! h'
  nlinarith [mul_pos (sub_pos.mpr h') hv]

theorem late_bound (c L t u : ℝ)
    (h : (L-1)*u ≤ c) (hc : 0 ≤ c) (hL : 2 ≤ L)
    (ht : t=L*u) : t ≤ 2*c := by
  by_cases hu : 0 ≤ u
  · nlinarith [mul_nonneg (show 0 ≤ L-2 by linarith) hu]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L by linarith)
      (le_of_not_ge hu)]

theorem recursion (x y r e d : ℝ)
    (hx : x ≤ r) (h : y ≤ x+1872*(e+d*r)) :
    y ≤ (1+1872*d)*r+1872*e := by linarith

theorem gap_threshold : (1:ℝ)/10^15 < 49/10000/1000^3 := by norm_num

theorem swept_energy (x y a z : ℝ)
    (h1 : x ≤ 2*(z-z^2)) (h2 : y ≤ 2*(1-z)) :
    x+a^2*y ≤ 2*(z+a^2)*(1-z) := by
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]

theorem correlation_factor (r : ℝ) :
    (1+2*r)*(r^2)^2+r^2*r^2 = 2*r^4*(1+r) := by ring

theorem gap_to_angle (r g : ℝ) (hr : 0 < r)
    (h : g*(2*r^4*(1+r)) ≤ 4*r^2*(1-r^2)) :
    g*r^2 ≤ 2*(1-r) := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*r^2*(1+r) by positivity)
  nlinarith only [h]

theorem chebyshev_indices :
    2*(128/8-1)<(128:ℕ)/4 ∧ 2*(256/8-1)<(256:ℕ)/4 ∧
    2*(512/8-1)<(512:ℕ)/4 ∧ 2*(1024/8-1)<(1024:ℕ)/4 := by decide

theorem link_heat : (36:ℝ)*640^2/184320=80 ∧ (14745600:ℝ)/184320=80 := by
  norm_num

end UnifiedTheory.Audit.WilsonSlopeBarrierTests
