/-
  Scalar steps in the critical moment, conditional pair and weighted charge arguments.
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
namespace UnifiedTheory.Audit.WilsonCriticalWilsonBounds
open Finset
open scoped RealInnerProductSpace


theorem weighted_row (a p o : ℝ) :
    a+o+p/2 = ((a+o+p)+(a+o))/2 := by ring

theorem linear_field (x y w : ℝ) :
    (y*w-x*w)*(y-x) = (y-x)^2*w := by ring

theorem variable_field (x y v w : ℝ) :
    y*v-x*w-(y-x)*w = y*(v-w) := by ring

theorem residual_test (a b c d : ℝ) (h : a=b-c) (k : b=d) :
    a-d = -c := by linarith

theorem third_link (a b c p q : ℝ)
    (ha : a^2 ≤ p) (hb : b^2 ≤ q) (hc : c=a+b) :
    c^2 ≤ 2*p+2*q := by
  rw [hc]
  nlinarith [sq_nonneg (a-b)]

theorem one_root (n e : ℝ) (hn : 0 < n) (he : 0 < e)
    (a : ℝ) (ha : |a| ≤ 2) :
    4*n*a^2/e ≤ 16*n/e := by
  have h : a^2 ≤ 4 := by
    have b := abs_le.mp ha
    nlinarith [b.1,b.2]
  apply div_le_div_of_nonneg_right _ he.le
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

theorem joint_recenter (ax by' vx uy ux vy xx yy xy l t : ℝ)
    (hu : ax+vx=l*ux) (hv : by'+uy=t*vy)
    (hx : 2*ux = -xx) (hy : 2*vy = -yy) :
    ax+by'+vx+uy+xy = -l*xx/2-t*yy/2+xy := by
  linarith [show l*(2*ux)=l*(-xx) by rw [hx], show t*(2*vy)=t*(-yy) by rw [hy]]

theorem normal_blocks :
    (6:ℝ)*(6/35)-1/35=1 ∧ 6*(1/35)-(6:ℝ)/35=0 ∧
      (1:ℝ)/35/(6/35)=1/6 := by norm_num

theorem plane_cost (s a b : ℝ) :
    -s*a*b+(a^2+b^2)/12 =
      (1/6-s)*(a^2+b^2)/2+s*(a-b)^2/2 := by ring

theorem plane_tail (s a b : ℝ) (hs : 0 ≤ s) (h : s ≤ 1/36) :
    5/72*(a^2+b^2) ≤ -s*a*b+(a^2+b^2)/12 := by
  rw [plane_cost]
  nlinarith [mul_nonneg hs (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg a) (sq_nonneg b))]

theorem plane_leading (a b : ℝ) :
    -(1/6)*a*b+(a^2+b^2)/12 = (a-b)^2/12 := by ring

theorem color_projection (a b c : ℝ) :
    (a-c)^2+(b-c)^2 = (a-b)^2/2+2*(c-(a+b)/2)^2 := by ring

theorem pair_sum (x e : ℝ) (hx : x = -e) : x + (6*e+6*e)/12 = 0 := by linarith

theorem good_staples (d : ℝ) (hd : 0 < d) :
    5*(d/16)+5*(2*d/16) < d := by linarith

theorem shift_ratio (a b : ℝ) (hb : 0 ≤ b) (h : b ≤ a+1) :
    1+b^2 ≤ 3*(1+a^2) := by
  nlinarith [sq_nonneg (a-1/2), mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ a+1+b by linarith)]

theorem signed_cost (D F M z : ℝ)
    (h : D-36*z*F ≤ M) (hd : 0 ≤ D) :
    72*z*F ≤ 2*(72*z)*F+2*M-D := by linarith

theorem smoothing (D F M z H : ℝ) (hz : 0 < z)
    (h : D-36*z*F ≤ M) (hd : 0 ≤ D)
    (hc : 2*(72*z)*F+2*M-D ≤ (72*z)^2*H) :
    F ≤ 72*z*H := by
  have ht := signed_cost D F M z h hd
  apply le_of_mul_le_mul_left _ (show 0 < 72*z by positivity)
  linarith

theorem resolvent_cost (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
    (x/(x+72*z))^2 ≤ x/(x+14*z) := by
  field_simp
  nlinarith [mul_nonneg hx (sq_nonneg z), mul_nonneg (sq_nonneg x) hz.le]

theorem casimir (x y z : ℝ) :
    4*(y^2+z^2)+4*(x^2+z^2)+4*(x^2+y^2)=8*(x^2+y^2+z^2) := by ring

theorem gauge_lower (m k u g : ℝ) (hk : 0 < k) (hm : 0 < m)
    (h : 8*u ≤ 3*(k/m+k/m)*g) : 4*m*u/(3*k) ≤ g := by
  rw [div_le_iff₀ (by positivity : 0 < 3*k)]
  field_simp at h
  linarith

theorem allowance (q w D n a b : ℝ)
    (hl : 3*w-4*D + 61/200*n ≤ w+q+a)
    (hu : 4*D-3/10*n ≤ 2*w+b) :
    n/200 ≤ q+a+b := by linarith

end UnifiedTheory.Audit.WilsonCriticalWilsonBounds
