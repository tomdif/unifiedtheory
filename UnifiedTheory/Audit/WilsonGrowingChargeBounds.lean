/-
  Finite scalar steps in the growing box and logarithmic charge arguments.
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
namespace UnifiedTheory.Audit.WilsonGrowingChargeBounds
open Finset
open scoped RealInnerProductSpace


theorem weighted_pair (u v a b : ℝ) :
    2*(u*a)*(v*b) = u^2*a*b + v^2*b*a - (u-v)^2*a*b := by ring

theorem double_center (u v a b : ℝ) :
    (u-v)^2*a*b - u^2*a*b - v^2*a*b = -2*(u*b)*(v*a) := by ring

theorem mixed_residual (a b c : ℝ) :
    (a+c)*(b+c) = a*b+(a+b)*c+c^2 := by ring

theorem square_lip (u v d : ℝ) (hu : |u| ≤ d) (hv : |v| ≤ d) :
    |u^2-v^2| ≤ 2*d*|u-v| := by
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [abs_add_le u v]

theorem absorb_pair (m p j k s : ℝ) (hm : 0 ≤ m) (hp : p ≤ 1/4)
    (h : m ≤ 2*p*m+2*j+2*k+s) : m ≤ 4*j+4*k+2*s := by
  linarith [mul_le_mul_of_nonneg_right hp hm]

theorem chord_norm (u v : ℝ) (h : u^2 + v^2 = 1) :
    v^2 = (2-2*u)*(1-(2-2*u)/4) := by nlinarith

theorem tilted_force (x y b : ℝ) (hb : 0 < b) (hx : 0 ≤ x)
    (hx' : x ≤ 6) (hy : b*x*y ≤ 3) : x^2*y ≤ 18/b := by
  rw [le_div_iff₀ hb]
  linarith [mul_le_mul_of_nonneg_right hy hx]

theorem low_tilt_exponents :
    (3:ℝ)/4-2*(2/5) = -1/20 ∧ (1:ℝ)-2*(2/5) = 1/5 := by norm_num

theorem force_scale :
    4*((1:ℝ)/6)-1 = -1/3 ∧
      (2:ℝ)*(1/6)-1/2 = -1/6 ∧
      2*((1:ℝ)/4)-1/2 = 0 := by norm_num

theorem curvature_absorb (x a b : ℝ) (hx : 0 ≤ x) (ha : a ≤ 1/2)
    (h : x ≤ a*x+b) : x ≤ 2*b := by
  linarith [mul_le_mul_of_nonneg_right ha hx]

theorem weight_error (a b : ℝ) :
    (a^2+b^2)/2-a*b=(a-b)^2/2 := by ring

theorem smaller_weight (m a r : ℝ) (hm : 1 ≤ m) (ha : m ≤ a)
    (h : a^2 = m^2+r^2) : (a-(m-1))^2 ≤ 1+r^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ha)]

theorem cross_square (a b t : ℝ) (ht : 0 < t) :
    2*a*b ≤ t*a^2+b^2/t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith [sq_nonneg (t*a-b)]

theorem divergence_test (a t c b f : ℝ) (hat : a=t*c+f) :
    2*t*c*b+2*f*b-b^2 ≤ a^2 := by
  rw [hat]
  nlinarith [sq_nonneg (t*c+f-b)]

theorem localized_cost (t A G K D Y J e B : ℝ) (he : e ≤ 1/3) (hy : 0 ≤ Y)
    (h1 : 2*t*G+2*K-D ≤ t^2*A)
    (h2 : (1-e)*Y-J-B*G ≤ K)
    (h3 : D ≤ (1+e)*Y+J+(t+2)*G) :
    (t-2-2*B)*G ≤ t^2*A+3*J := by
  linarith [mul_le_mul_of_nonneg_right he hy]

theorem radial_remainder :
    (1:ℝ)/4+1-3 = -7/4 ∧ (-(7:ℝ)/4 < -1/2) := by norm_num

theorem charge_trace (x y z : ℝ) :
    4*(x^2+y^2)+4*(y^2+z^2)+4*(z^2+x^2) =
       8*(x^2+y^2+z^2) := by ring

theorem final_step (A G p b L : ℝ) (hp : 0 < p) (hb : 0 < b)
    (h1 : 8*L ≤ 2*p^2*G) (h2 : G ≤ 6*b*A) :
    2*L/(3*p^2*b) ≤ A := by
  rw [div_le_iff₀ (by positivity : 0 < 3*p^2*b)]
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg p)]

theorem log_coefficient (p : ℝ) (hp : 0 < p) :
    (8/(2*p^2*6))*(1/6) = 1/(9*p^2) := by
  field_simp
  ring

theorem rank_obstruction (e v a : ℝ) (h : 3*(4*a-v) ≤ (9-e)*v) :
    e*v ≤ 12*(v-a) := by linarith

theorem floor_normalization (r : ℝ) :
    9/2*(2*r)^4=72*r^4 := by ring

theorem mass_absorption (b c J x y : ℝ)
    (h : x/2 ≤ J + b + c)
    (hb : b ≤ (x+y)/8) (hc : c ≤ (x+y)/8 + y) :
    x ≤ 5*y+4*J := by linarith

theorem shell_contraction (x y z a : ℝ) (ha : 0 < a)
    (h : x ≤ a*(y-x)+z) :
    x ≤ a/(1+a)*y+z/(1+a) := by
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity : 0 < 1+a)]
  linarith

theorem shell_factor (a : ℝ) (ha : 0 < a) :
    0 < a/(1+a) ∧ a/(1+a)<1 := by
  exact ⟨by positivity, (div_lt_one (by positivity : 0 < 1+a)).mpr (by linarith)⟩

theorem shell_iteration (x : ℕ → ℝ) (r d : ℝ) (hr : 0 ≤ r)
    (h : ∀ n, x (n+1) ≤ r*x n+(1-r)*d) (n : ℕ) :
    x n ≤ r^n*(x 0-d)+d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith [h n, mul_le_mul_of_nonneg_left ih hr]

theorem radial_interpolation (x y t u : ℝ) :
    ((1-t)*x+t*y)-((1-u)*x+u*y) = (t-u)*(y-x) := by ring

theorem quarter_power_coefficient (p : ℝ) (hp : 0 < p) :
    (8/(2*p^2*6))*(1/4) = 1/(6*p^2) := by
  field_simp
  ring

theorem double_cutoff (x y p a e : ℝ) (ha : 0 ≤ a)
    (h : x ≤ p+a*y) (k : y ≤ 2*p+e) :
    x ≤ (1+2*a)*p+a*e := by
  linarith [mul_le_mul_of_nonneg_left k ha]

theorem density_absorb (x a b c : ℝ) (ha : a ≤ x/4) (hb : b ≤ x/4)
    (h : x ≤ c+a+b) : x ≤ 2*c := by linarith

theorem density_rescale (r s l v : ℝ) (hs : 0 < s) (hl : 0 < l) :
    (r/s)^2*(s/l)^2*v = (r/l)^2*v := by
  field_simp

theorem endpoint_match (D O : ℝ) (ho : 0 < O) :
    (1+(D-O)/(2*O))*O=(D+O)/2 := by
  field_simp
  ring

theorem response_deficit (x d q e p a : ℝ)
    (h1 : 3-4*d ≤ x) (h2 : x+p+a ≤ 1+q/2+e) :
    a ≤ q/2+2*(2*d-1)-p+e := by linarith

theorem retained_coefficient (p : ℝ) (hp : 0 < p) :
    (1-(3:ℝ)/10)/(6*p^2) = 7/(60*p^2) := by
  field_simp
  ring

end UnifiedTheory.Audit.WilsonGrowingChargeBounds
