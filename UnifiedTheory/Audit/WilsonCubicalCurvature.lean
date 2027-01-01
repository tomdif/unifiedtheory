import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Local polynomial checks from WILSON_CUBICAL_CURVATURE, WILSON_TWISTED_CHARGES
and the magnetic action calculation. These do not prove the topology,
convergence, positive integration estimates or spectral limit.
-/
namespace UnifiedTheory.Audit.WilsonCubicalCurvature

theorem first_order_weight (x y A : ℚ) :
    (1-x)*y*A - x*(1-y)*A =
      (y-x)*A := by ring

theorem same_other_coordinate (x a b : ℚ) :
    (1-x)*((1-x)*a+x*b)+x*((1-x)*a+x*b) = (1-x)*a+x*b := by ring

theorem oriented_curl (a b c d : ℚ) :
    (b-d)-(c-a)=a+b-c-d := by ring

theorem face_weights (x y : ℚ) :
    (1-x)*(1-y)+x*(1-y)+(1-x)*y+x*y = 1 := by ring

theorem convex_square_remainder (x a b : ℚ) :
    (1-x)*a^2+x*b^2-((1-x)*a+x*b)^2=x*(1-x)*(a-b)^2 := by ring

theorem four_cubes (a : ℚ) :
    4*((1/2 : ℚ)*(1/4)*a^2)=a^2/2 := by ring

theorem quaternion_square_chord (r a b c : ℚ)
    (h : r^2+a^2+b^2+c^2=1) :
    (1-r)^2+a^2+b^2+c^2=2*(1-r) := by
  linarith

theorem two_form_positive (a b c d e f : ℚ) :
    a^2+b^2+c^2+d^2+e^2+f^2-2*(a*f-b*e+c*d)
      = (a-f)^2+(b+e)^2+(c-d)^2 := by ring

theorem two_form_negative (a b c d e f : ℚ) :
    a^2+b^2+c^2+d^2+e^2+f^2+2*(a*f-b*e+c*d)
      = (a+f)^2+(b-e)^2+(c+d)^2 := by ring

theorem half_charge (c p k : ℤ) (hp : p=2*k+1) :
    4*c-2*p=2*(2*c-2*k-1) := by linarith

theorem half_charge_lower (c p k : ℤ) (hp : p=2*k+1) :
    2 ≤ 4*c-2*p ∨ 4*c-2*p ≤ -2 := by
  omega

theorem parity_projector (x y : ℚ) :
    2*(1+x+y+x*y)/8 = ((1+x)/2)*((1+y)/2) := by ring

theorem four_orbits_two_stabilizer (x : ℚ) :
    4*(x/2)*4/8=x := by ring

theorem traceless_chern (x y : ℚ) :
    x*y-(x+y)^2/4 = -((x-y)/2)^2 := by ring

theorem trace_difference (a b c d e f g h : ℚ) :
    (a+b+c+d+e+f+g+h)/8-(a+b+c+d-e-f-g-h)/8
      =(e+f+g+h)/4 := by ring

theorem simple_pair_split (a b x y : ℚ) (hu : 0 ≤ y)
    (h : (a + x)-(b + y) ≥ 2*x) : a-b ≥ x := by linarith

theorem temporal_count (V S : ℚ) :
    (9/2)*V*S - (3/2)*3*V*(S-1) = (9/2)*V := by ring

theorem exponent_in_wilson_units (p l : ℚ) (hp : p ≠ 0) :
    p * (11*l/(3*p)) = (11/3 : ℚ)*l := by
  have h : (3 : ℚ)*p ≠ 0 := mul_ne_zero (by decide) hp
  rw [← mul_div_assoc, div_eq_iff h]
  ring

theorem energy_exponent : (11/3 : ℚ)-1=8/3 := by ring

end UnifiedTheory.Audit.WilsonCubicalCurvature
