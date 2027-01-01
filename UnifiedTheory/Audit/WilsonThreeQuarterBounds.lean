/-
  Color rotation below three quarters. Exterior product and exponent checks.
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
namespace UnifiedTheory.Audit.WilsonThreeQuarterBounds
open Finset
open scoped RealInnerProductSpace


/-- One component of the quadratic imaginary part of a product on a face. -/
def wedge (a b c d : ℝ) := a*d-b*c

theorem gradient_face (u v x y w z a b : ℝ) :
    wedge (x-u) (y-v) (w-x) (z-y) +
    wedge (x-u) (y-v) (a-w) (b-z) +
    wedge (x-u) (y-v) (u-a) (v-b) +
    wedge (w-x) (z-y) (a-w) (b-z) +
    wedge (w-x) (z-y) (u-a) (v-b) +
    wedge (a-w) (b-z) (u-a) (v-b) =
    wedge u v (x-u) (y-v) + wedge x y (w-x) (z-y) +
    wedge w z (a-w) (b-z) + wedge a b (u-a) (v-b) := by
  unfold wedge
  ring

theorem edge_reversal (a b c d : ℝ) :
    wedge a b (c-a) (d-b) = -wedge c d (a-c) (b-d) := by
  unfold wedge
  ring

theorem parallel_error (a x y b c : ℝ) :
    wedge (a*x+b) (a*y+c) x y = wedge b c x y := by
  unfold wedge
  ring

theorem two_products (x y u v p q r s : ℝ) :
    wedge x y u v - wedge p q r s =
      wedge (x-p) (y-q) u v + wedge p q (u-r) (v-s) := by
  unfold wedge
  ring

theorem product_remainder (a b : ℝ) :
    a*b-1=(a-1)+(b-1)+(a-1)*(b-1) := by ring

theorem score_sign (s d q r c : ℝ)
    (h : q=s-d) (hr : r= -c*d + c*s) : r=c*q := by
  rw [h, hr]
  ring

theorem relative_change (O Q v g : ℝ) (h : O=1+g*Q) :
    O*v-v=g*(Q*v) := by
  rw [h]
  ring

theorem hodge_split (a D J L G H P B : ℝ)
    (h : P=a-H*(D+L)) (hb : B=L-J) :
    a-H*D-G*J=P+G*B+(H-G)*L := by
  rw [h, hb]
  ring

theorem high_piece (A B H D F L g s : ℝ)
    (ha : A=B+H) (hb : H=D+g*F) (hc : L=s*B) :
    s*A-L=s*D+s*g*F := by
  rw [ha,hb,hc]
  ring

theorem weight_fraction (r s : ℝ)
    (hs : 1 ≤ s) (h : s ≤ r) (hr : r ≤ s^2) :
    s^2/r^2 ≤ s/r ∧ 1/s ≤ s/r := by
  have p : 0 < s := by linarith
  have q : 0 < r := by linarith
  constructor
  · rw [← div_pow]
    have u := div_le_one_of_le₀ h q.le
    have v : 0 ≤ s/r := by positivity
    nlinarith
  · rw [div_le_div_iff₀ p q]
    nlinarith


theorem short_kernel_exponent (x y : ℝ) (h : 0 ≤ x)
    (h₁ : x ≤ y) (h₂ : y ≤ 2*x) : y/2+x-2*y ≤ x-y ∧ y/2-2*x ≤ x-y := by
  constructor <;> linarith

theorem scale_budget (x y : ℝ) (h : 0 ≤ x) (h₁ : x ≤ y)
    (h₂ : y ≤ 2*x) (hx : x ≤ 1/4) :
    y/2-1/2+x ≤ 0 ∧ y/2+x-2*y ≤ 0 ∧ y/2-2*x ≤ 0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem band_cost (x y : ℝ) (h₁ : x ≤ y)
    (h₂ : y ≤ 2*x) (hx : x ≤ 1/4) :
    -y ≤ -x ∧ -1/2+x ≤ -x ∧ -1+y ≤ -x := by
  constructor
  · linarith
  constructor <;> linarith

theorem cutoff_margin (v d x : ℝ) (h : 2/3 < v) (hu : v < 3/4)
    (hd : d=(3/4-v)/4) (hx : x=1/4-d) :
    0 < d ∧ 1/6 < x ∧ x < 1/4 ∧ -2*x < -1/2+x ∧
      (-1/2+x)-(-1/2+d-x)=1/2-3*d := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem spatial_margin (v d x : ℝ) (h : v < 3/4)
    (hd : d=(3/4-v)/4) (hx : x=1/4-d) :
    v-1/2+d-x= -2*d ∧ v-1+x ≤ -2*d ∧
    -1/2+2*x= -2*d ∧ -1+3*x ≤ -2*d := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem unreduced_term (v d x : ℝ) (h : 2/3 < v)
    (hd : d=(3/4-v)/4) (hx : x=1/4-d) :
    0 < v-1+2*x := by linarith

theorem small_weight (v d x : ℝ) (h : 2/3 < v) (hu : v < 3/4)
    (hd : d=(3/4-v)/4) (hx : x=1/4-d) :
    d-x < 0 ∧ x-1/2 < 0 := by
  constructor <;> linarith

theorem normalization (x v : ℝ) (hx : 0 < x) (hv : 0 < v) :
    8/(2*x/v)=4*v/x := by
  field_simp
  ring

theorem extra_interval (p v a : ℝ) :
    2 + 2*(v-a)*p = 2 + (2*v-2*a)*p := by ring

theorem upper_coefficient (p c : ℝ) :
    ((1-c)/3)*(2+(2*(3/4)-1)*p)=(4+p)*(1-c)/6 := by ring

end UnifiedTheory.Audit.WilsonThreeQuarterBounds
