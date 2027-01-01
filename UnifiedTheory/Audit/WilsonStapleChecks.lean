/-
  Scalar algebra for the ordered-pair decomposition and the sharp path bound.
  Quaternion differentiation, product geometry and spectral estimates are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonStapleChecks

theorem residual (c b d q z : ℝ) :
    (q - 2*c*z - 2*b*d) + c^2*q - b^2 - d^2 =
      2*(c*z - b*d) + ((1+c^2)*q - b^2 - d^2 - 4*c*z) := by ring

theorem in_plane (x y c : ℝ) :
    (1+c^2)*(x^2+y^2) - (1-c^2)*(x^2+y^2) - 4*c*(-c*x*y) =
      2*c^2*(x+y)^2 ∧ x^2+y^2-2*c*(-c*x*y)-2*(1-c^2)*x*y =
      (1-c^2)*(x-y)^2+c^2*(x+y)^2 := by constructor <;> ring

theorem normal_part (x y c : ℝ) :
    x^2+y^2-2*c*x*y =
      (1-c)*(x+y)^2/2+(1+c)*(x-y)^2/2 ∧
    (1+c^2)*(x^2+y^2)-4*c*x*y =
      (1-c)^2*(x+y)^2/2+(1+c)^2*(x-y)^2/2 := by constructor <;> ring

theorem compensation (c r x y a b : ℝ) :
    c*(x*a-y*b)-r*(y*a-x*b) =
       (c-r)*(x+y)*(a-b)/2+(c+r)*(x-y)*(a+b)/2 := by ring

theorem paid_square (x y a k : ℝ) (ha : 0 < a) :
    k*x*y ≤ 2*a*x^2 + k^2/(8*a)*y^2 := by
  field_simp
  nlinarith [sq_nonneg (4*a*x-k*y)]

theorem cancellation (x r L : ℝ) (hx : x < 1) (hl : 1 ≤ L) :
    (16*((L^2-1)/3))*(1-x^2)*(x-r)^2 /
        (8*(1-x)*(L-(L-1)*x)) =
      2/3*(L^2-1)*(1+x)*(x-r)^2/(L-(L-1)*x) := by
  have h₁ : 0 < 1-x := by linarith
  have h₂ : 0 < L-(L-1)*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) h₁.le]
  field_simp
  ring

theorem phi_two (x : ℝ) (hx : x ≤ 1) :
    2*(1+x)*(x-1/2)^2 ≤ 2-x := by
  have h : 0 ≤ 2*x^2+2*x+3/2 := by nlinarith [sq_nonneg (2*x+1)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) h]

theorem phi_three (x : ℝ) (hx : x ≤ 1) :
    (1+x)*(3*x-2)^2 ≤ 2*(3-2*x) := by
  have h : 0 ≤ 9*x^2+6*x+2 := by nlinarith [sq_nonneg (3*x+1)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) h]

theorem poly_two (x : ℝ) (h : x ≤ 1) :
    0 ≤ -10*x^3+8*x^2+2*x+1 := by
  rcases le_total x 0 with hx|hx
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg x), sq_nonneg (8*x+1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x),
               mul_nonneg (sub_nonneg.mpr h) hx]

theorem poly_one (x : ℝ) (h : x ≤ 1) :
    0 ≤ -33*x^3+19*x^2+11*x+7 := by
  rcases le_total x 0 with hx|hx
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg x), sq_nonneg (38*x+11)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x),
               mul_nonneg (sub_nonneg.mpr h) hx]

theorem poly_zero (x : ℝ) (h : x ≤ 1) :
    0 ≤ -36*x^3+12*x^2+14*x+11 := by
  rcases le_total x 0 with hx|hx
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg x), sq_nonneg (24*x+14)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x),
               mul_nonneg (sub_nonneg.mpr h) hx]

theorem phi_large (x L : ℝ) (h : x ≤ 1) (hl : 3 ≤ L) :
    (L+1)*(1+x)*(L*x-L+1)^2 ≤ L^2*(L-(L-1)*x) := by
  have a : 0 ≤ L-3 := by linarith
  have b := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)
  have c := mul_nonneg b (show 0 ≤ (L-3)^3 by positivity)
  have d := mul_nonneg (poly_two x h) (sq_nonneg (L-3))
  have e := mul_nonneg (poly_one x h) a
  linarith only [c,d,e,poly_zero x h]

theorem area_cost (L : ℝ) (h : 2 ≤ L) :
    (L+1)*((L-1)/L)^2 ≤ L-1 := by
  have hp : 0 < L := by linarith
  field_simp
  nlinarith

theorem path_upper (m L V Z H D B diag : ℝ)
    (ha : B ≤ D+(L-1)*(2*m*V-H)+2*m*(L-1)*Z)
    (hb : -2*(m-1)*Z ≤ diag) :
    (L-1)*H+(2*m-2)*V-D-diag+B ≤ (2*m*L-2)*(V+Z) := by linarith

theorem path_lower (m L V Z H T B diag : ℝ)
    (ht : 0 ≤ T)
    (ha : -B ≤ (L-1)*(H+2*m*V)+(2*m*(L-1)+2)*Z-diag) :
    -(2*m*(L-1)+2)*(V+Z) ≤ (L-1)*H+T-2*V-diag+B := by linarith

theorem residual_lower (m L g : ℝ)
    (hm : 0 ≤ m) (hl : 3 ≤ L) (hg : 0 ≤ g) (hgm : g ≤ m) :
    2/3*(L+1)*g + m*(L-1)/2 ≤ 2*m*(L-2)+4*g := by
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr hgm) (sub_nonneg.mpr hl)]

theorem edge_values :
    (2*(6:ℝ)*3-2=34) ∧ (2*(4:ℝ)*3-2=22) ∧
    (2*(6:ℝ)*(3-1)+2=26) ∧ (2*(4:ℝ)*(3-1)+2=18) := by norm_num

end UnifiedTheory.Audit.WilsonStapleChecks
