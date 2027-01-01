/-
Algebra for the clock, shape, and conditional-prediction arguments.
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
namespace UnifiedTheory.Audit.WilsonSixShapesChecks

theorem normalize (r d u : ℝ) (hr : r ≤ 1+d) (h : d ≤ 5*u+4*u*r)
    (hu : 0 ≤ u) (hs : u ≤ 1/100) :
    r ≤ 2 ∧ d ≤ 13*u := by
  have h1 : r ≤ 2 := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ r by linarith)]
  exact ⟨h1, by nlinarith⟩

theorem tv_margin (x : ℝ) (hx : x^2 ≤ 189/10^12) :
    26*x < 1/4 := by nlinarith

theorem affinity_square (v t u : ℝ) (h : 1-v/2 ≤ t) (hv : v ≤ 26^2*u^2) :
    1-338*u^2 ≤ t := by nlinarith

theorem affinity_margin (u : ℝ) (h : 0 ≤ u) (hu : u ≤ 1/4) :
    1 ≤ (1+4*u)*(1-u)^2 := by
  have ha : 0 ≤ u^3 := by positivity
  nlinarith

theorem curvature_cost : (4:ℝ)*338*189*4*2048^2 < 10^13 := by norm_num

theorem cosines (a b c g : ℝ) (h : a-b ≤ c) (hh : c ≤ g/2) :
    a ≤ b+g/2 := by linarith

theorem pressure_bound (p q t a u v : ℝ)
    (h : a ≤ 8*p) (hp : p ≤ q/4+3*t/4)
    (hq : 24*q ≤ u) (ht : 120*t ≤ v) :
    a/8 ≤ u/96+v/160 := by linarith

theorem slope_cost (x y : ℝ) (h : x ≤ (6*5^2-5)*y) (hy : 0 ≤ y) :
    x ≤ 150*y := by linarith

theorem short_step (a b : ℝ) :
    a+b/5 = (6*(a+b)-(a+5*b))/5 := by ring

theorem short_error (a b c d u : ℝ) (h : |a-c| ≤ u)
    (hh : |b-d| ≤ u) :
    |(6*a-b)/5-(6*c-d)/5| ≤ 7*u/5 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem variance_collar :
    (1:ℝ)/5*(1-1/4096) ≥ 5/26 ∧
    (1:ℝ)/25*(1-1/4096) ≥ 1/26 ∧
    (1:ℝ)*(1-1/4096) ≥ 25/26 ∧
    (25:ℝ)*(1+1/4096) ≤ 26 := by norm_num

def first (t x : ℝ) : ℝ := t+x+2
def second (t x : ℝ) : ℝ := t*(x+2)+2*x+1

theorem linear_row :
    (first 5 2-first 1 2)/8=1/2 ∧ first 24 1/96+first 24 5/160=19/40 := by
  norm_num [first]

theorem quadratic_row :
    (second 5 2-second 1 2)/8=2 ∧ second 24 1/96+second 24 5/160=19/10 := by
  norm_num [second]

theorem linear_impossible (b : ℝ) (h : b/2 ≤ b*(19/40)) : b ≤ 0 := by linarith
theorem quadratic_impossible (b : ℝ) (h : 2*b ≤ b*(19/10)) : b ≤ 0 := by linarith

theorem scaled_recurrence (x y e b : ℝ)
    (h : |y-b*x| ≤ e) : |b*x| ≤ |y|+e := by
  rw [abs_le] at h
  rw [abs_le]
  constructor <;> linarith [le_abs_self y,neg_le_abs y]

theorem posterior_covariance (u v c J p : ℝ) (hu : 0 ≤ u)
    (h : u+v-2*c ≤ J) (hc : c ≤ p/2) :
    v ≤ J+p := by linarith

theorem posterior_bound (y a b f J p : ℝ)
    (hv : 1-a ≤ J+p) (ha : a ≤ b) (hb : b ≤ f) (hf : f ≤ y) :
    1-y ≤ J+p := by linarith

theorem entropy_lag (a b c d : ℝ) (h : 3*c ≤ 2*d+b) :
    -(a+b-2*c)/2 ≤ d-(a+c)/2 := by linarith

theorem affinity_split (a b c x : ℝ) (h : a ≤ b+c)
    (hb : b ≤ x) (hc : c ≤ x) : a ≤ 2*x := by linarith

theorem midpoint_cancel (a b : ℝ) :
    2*(a+b/2)-(a+b)-2*(a+3*b/2)+(a+3*b) = 0 := by ring

theorem clipped_traces (y e d x z : ℝ)
    (hz : 0 ≤ z)
    (h : z ≤ y+d/2+e) (hh : x ≤ y-d/2+e) :
    -d ≤ 2*(y+e) ∧ x ≤ 2*y+2*e := by
  constructor <;> linarith

theorem logarithmic_exponent : (3:ℝ)/6-1 = -1/2 := by norm_num

end UnifiedTheory.Audit.WilsonSixShapesChecks
