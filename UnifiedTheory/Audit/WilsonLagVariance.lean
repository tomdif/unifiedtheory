/-
Algebra for the cube, lag, and propagation arguments.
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
namespace UnifiedTheory.Audit.WilsonLagVariance

theorem perspective_coeff (t s b : ℝ) (ht : 0 < t) (hs : t < s) (hb : s < b) :
    t*(b-s)/(s*(b-t))*(((b-t)/(s-t))^3*(b/t)) =
      b/s*((b-s)/(s-t))*(1+(b-s)/(s-t))^2 := by
  have hst : 0 < s-t := by linarith
  have hbt : 0 < b-t := by linarith
  have hsp : 0 < s := by linarith
  field_simp
  ring

theorem three_axes (r a b c d : ℝ) (hr : 0 ≤ r)
    (h₁ : b ≤ r*a) (h₂ : c ≤ r*b) (h₃ : d ≤ r*c) :
    d ≤ r^3*a := by
  calc
    d ≤ r*c := h₃
    _ ≤ r*(r*b) := mul_le_mul_of_nonneg_left h₂ hr
    _ ≤ r*(r*(r*a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hr) hr
    _ = _ := by ring

theorem cube_recur (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 10)
    (hy' : y ≤ 2) : y*x*(1+x)^2 ≤ 2420 := by
  have h1 : (1+x)^2 ≤ 121 := by nlinarith
  have h2 : y*x ≤ 20 := by nlinarith
  nlinarith only [mul_le_mul h2 h1 (sq_nonneg (1+x)) (by norm_num : (0:ℝ) ≤ 20)]

theorem replace_density (p q : ℝ) (hq : 0 < q) :
    p*(p/q-1) = (p-q)^2/q+(p-q) := by
  field_simp
  ring

theorem centered_test (g x e : ℝ)
    (h : g^2 ≤ x*g+e*g) (hxe : 0 ≤ x+e) :
    g ≤ x+e := by
  by_contra! h'
  nlinarith [mul_pos (show 0 < g by linarith) (sub_pos.mpr h')]

theorem interpolation_norm (u a : ℝ) (hu : 0 ≤ u)
    (ha : a ≤ 1/4) (h : u ≤ 1+1/64+a*u) : u ≤ 2 := by nlinarith

theorem grid_error : (2:ℝ)/64 + 128/2500 < 1/4 := by norm_num

theorem product_errors (x y a : ℝ) :
    x*y-a^2 = a*((x-a)+(y-a))+(x-a)*(y-a) := by ring

theorem upper_product (a x y v d e f : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hx : x-a ≤ d) (hy : y-a ≤ e)
    (hxy : (x-a)*(y-a) ≤ d*e) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : a^2+v-x*y ≤ f) :
    v ≤ d+e+f+d*e := by
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hx hy) ha
  have h2 := mul_le_mul_of_nonneg_right hu (add_nonneg hd he)
  nlinarith only [h1,h2,hxy,hz,product_errors x y a]

theorem common_point (d e f u v : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : d+e+f ≤ 10*u) (hv : v ≤ d+e+f+d*e) :
    v ≤ 10*u+25*u^2 := by
  have hsq : (d+e)^2 ≤ (10*u)^2 := by nlinarith
  nlinarith [sq_nonneg (d-e)]

theorem variance_bound (v u D : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hv' : v ≤ 1) (h : v ≤ 10*u+25*u^2) (hs : u^2=D*v) (hD : 0 ≤ D) :
    v ≤ 400*D := by
  by_cases hh : D ≤ 1/50
  · have h1 : v ≤ 20*u := by nlinarith
    have h2 : v^2 ≤ 400*u^2 := by nlinarith
    by_cases hv0 : v = 0
    · linarith
    · apply le_of_mul_le_mul_right _ (show 0 < v by exact lt_of_le_of_ne hv (Ne.symm hv0))
      nlinarith
  · linarith

theorem sign_test (A B p D : ℝ) (hp : 0 ≤ p)
    (h : 2 ≤ A+2*B) (hA : p*A^2 ≤ 4*D) (hB : p*B^2 ≤ D) :
    p ≤ 4*D := by
  by_cases ha : 1 ≤ A
  · have ha' : 1 ≤ A^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ha' hp]
  · have hb' : 1/4 ≤ B^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb' hp]

theorem vacuum_product (p q w v D M : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hw : w*p=q) (hq : q ≤ 4*D) (hd : 0 ≤ D) (hm : 1 ≤ M)
    (hvp : p*(1-p)*(1-w)^2 ≤ v) (hv : v ≤ 10^12*M^2*D) :
    p*(1-p) ≤ 4*10^12*M^2*D := by
  by_cases h : 8*D < p
  · have h1 : w ≤ 1/2 := by nlinarith
    have h2 : 1/4 ≤ (1-w)^2 := by nlinarith
    have hp0 : 0 ≤ p*(1-p) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h2 hp0,hvp,hv]
  · have h3 : D ≤ M^2*D := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ M^2 by nlinarith) hd
    nlinarith

theorem clock_margin (a x z h : ℝ) (ha : a ≤ (x+z)/4)
    (hx : x ≤ 255*h) (hz : z ≤ h) : a ≤ 64*h := by linarith

theorem shape_margin : (4/3:ℝ)^3*4*4 ≤ 38 := by norm_num

theorem entropy_step (B M d H H' : ℝ) (hd : 0 ≤ d)
    (hm : M ≤ 64*B) (hs : H' ≤ H+d*M/256) :
    H' ≤ H+d*B/4 := by nlinarith

theorem growth_step (B L L' H H' d : ℝ) (hB : B=1+L+H)
    (hb : 4 ≤ B) (hd : 0 ≤ d) (hl : L' ≤ L+d) (hm : H' ≤ H+d*B/4) :
    1+L'+H' ≤ (1+d/2)*B := by nlinarith

theorem two_weights (a b : ℝ) : a^2+b^2 = 2*a*b+(a-b)^2 := by ring

theorem hyperbolic_weight (c s : ℝ) (h : c^2-s^2 = 1) :
    1+s^2=c^2 := by linarith

theorem heat_pair (x y r a b : ℝ)
    (h : -2*x ≤ r*(a+b)) (hy : 0 ≤ y) :
    -y*x ≤ r*y*a/2+r*y*b/2 := by
  nlinarith only [mul_le_mul_of_nonneg_left h hy]

theorem heat_choice (l r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    (64*l/r)*(r/4)=16*l ∧
    72*(64*l/r)^2*(r^2/(18432*l))/2=8*l ∧
    (147456*l^2/r^2)*(r^2/(18432*l))=8*l := by
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem two_neighbors (l r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    8*(64*l/r)^2*(r^2/(2048*l))/2=8*l ∧
    (16384*l^2/r^2)*(r^2/(2048*l))=8*l := by
  constructor <;> field_simp <;> ring

theorem conditional_tail (b t a : ℝ) (h : b ≤ t+a)
    (ht : t ≤ 4*a) : b ≤ 5*a := by linarith

theorem late_exponent : 6*81+2 = (488:ℕ) := by decide

end UnifiedTheory.Audit.WilsonLagVariance
