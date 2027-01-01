/-
  Local force compatibility, path disagreement and ordered force estimates.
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
namespace UnifiedTheory.Audit.WilsonPathRigidityBounds
open Finset
open scoped RealInnerProductSpace


theorem force_trace (h k a b n : ℝ) (hn : n = h*b-k*a) :
    h*b*n-k*a*n=n^2 := by rw [hn]; ring

theorem force_compatibility (k a b : ℝ)
    (h : 6*b = k*a) : b = k*(a/6) := by linarith

theorem adjacent_rigidity (a b c k : ℝ) (hk : k ≠ 0)
    (h : 6*c=k*a) (g : 6*c=k*b) : a=b := by
  apply mul_left_cancel₀ hk
  exact h.symm.trans g

theorem mixed_difference (a b c d : ℝ)
    (h : a-b-c+d=0) : a-b=c-d := by linarith

theorem green_cancel (g t a b : ℝ)
    (hg : 0 < g) (ht : 0 < t) (h : t*g*a=t*g*b) :
    a=b := mul_left_cancel₀ (by positivity : t*g ≠ 0) h

theorem reverse_diagonal (a b : ℝ) (h : a = -b) :
    a*b = -a^2 := by rw [h]; ring

theorem square_area (s m : ℝ) (hs : 0 < s)
    (h : s^2 ≤ 4*s*m^2) : s ≤ 4*m^2 := by
  by_contra! h1
  nlinarith [mul_lt_mul_of_pos_left h1 hs]

theorem edge_occurrence (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1)
    (h : p ≠ q) : p+q=1 := by omega

theorem perimeter_count (s n c : ℝ) (hs : 0 < s) (h : c*s^4 ≤ 2*s*n) :
    c*s^3/2 ≤ n := by
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem trace_distance (t : ℝ) : 2*(3-t)=6-2*t := by ring

theorem contraction_trace (t h : ℝ)
    (h1 : 0 ≤ t) (h2 : t ≤ 1) (hh : h=1-4*(1-t)/3) :
    -1/3 ≤ h ∧ h ≤ 1 := by constructor <;> linarith

theorem lower_residual (s x t : ℝ)
    (h : 1 ≤ s+x) (ht : s ≤ t) :
    1-t ≤ x := by linarith

theorem density_transfer (x y : ℝ) :
    (x^2-y^2)^2=(x-y)^2*(x+y)^2 := by ring

theorem local_bound (b r t n : ℝ) (hb : 0 < b) (hr : 0 < r)
    (ht : 0 < t) (hn : 0 < n) (hc : t*r^3 ≤ n) :
    b*r^2/n ≤ b/(t*r) := by
  rw [div_le_div_iff₀ hn (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hc hb.le]

theorem upper_absorb (x u v : ℝ)
    (h : x^2 ≤ u+2*x*v) : x^2 ≤ 2*u+4*v^2 := by
  nlinarith [sq_nonneg (x-2*v)]

theorem ordered_step (s x : ℝ) :
    (s+x)^2 - s^2 = x^2+2*s*x := by ring

theorem ordered_force (b x f m e : ℝ) (hb : 0 < b)
    (h : b*x^2 ≤ 18*m^2*f+2*m*e*x) :
    b^2*x^2 ≤ 36*b*m^2*f+4*m^2*e^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h hb.le, sq_nonneg (b*x-2*m*e)]

theorem four_rotation_defect (a b c d : ℝ) :
    (a^2+b^2+c^2+d^2)/4-((a+b+c+d)/4)^2 =
    ((a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2)/16 := by
  ring

theorem three_rotation_defect (a b c : ℝ) :
    (a^2+b^2+c^2)/3-((a+b+c)/3)^2 =
    ((a-b)^2+(a-c)^2+(b-c)^2)/9 := by ring

theorem weighted_split (s a b : ℝ) (h : s = a+b) :
    s^2 ≤ 2*a^2+2*b^2 := by rw [h]; nlinarith [sq_nonneg (a-b)]

theorem shell_sum (r x y : ℝ)
    (h : x ≤ y) : r^2*x ≤ r^2*y :=
  mul_le_mul_of_nonneg_left h (sq_nonneg r)

end UnifiedTheory.Audit.WilsonPathRigidityBounds
