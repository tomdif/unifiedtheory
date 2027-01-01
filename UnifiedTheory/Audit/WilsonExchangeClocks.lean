/-
Finite algebra for WILSON_EXCHANGE_CLOCKS.md. Heat traces and all spectral
limits are handled in the note.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonExchangeClocks

def hank (a b c d e : ℝ) : ℝ :=
    a*c*e + b*d*c + c*b*d - c*c*c - b*b*e - a*d*d

theorem two_nodes (a b x y : ℝ) :
    hank (a+b) (a*x+b*y) (a*x^2+b*y^2) (a*x^3+b*y^3) (a*x^4+b*y^4) = 0 := by
  unfold hank
  ring

set_option maxHeartbeats 1200000 in
theorem square_nodes (a b x y : ℝ) :
    hank ((a+b)^2) ((a*x+b*y)^2) ((a*x^2+b*y^2)^2)
      ((a*x^3+b*y^3)^2) ((a*x^4+b*y^4)^2) =
    2*a^3*b^3*x^2*y^2*(x+y)^2*(x-y)^6 := by
  unfold hank
  ring

theorem triple_diff (a b c x y z : ℝ) :
    a*b*c-x*y*z = (a-x)*b*c+x*(b-y)*c+x*y*(c-z) := by ring

theorem matrix_cost {e : ℝ} (he : 0 ≤ e) :
    6*(3*(4:ℝ)^2*(8*e)) ≤ 3000*e := by linarith

theorem even_share {a b e : ℝ} (he : e ≤ 1/10)
    (ht : 1-2*e ≤ a+b) (hp : b ≤ a+e) : 1/3 ≤ a := by linarith

theorem node_ceiling {a b x y : ℝ} (ha : 1/3 ≤ a)
    (hb : 0 ≤ b) (ht : a*x^4+b*y^4 ≤ 2) : x ≤ 2 := by
  by_contra! h
  have h2 : 4 ≤ x^2 := by nlinarith
  have h4 : 16 ≤ x^4 := by nlinarith
  have h0 : 0 ≤ a := by linarith
  linarith only [ha,ht,mul_le_mul_of_nonneg_left h4 h0,
    mul_nonneg hb (show 0 ≤ y^4 by positivity)]

theorem moment_factor {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) :
    y^6*(1-y)^6 ≤ x^2*y^2*(x+y)^2*(x-y)^6 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : y^4 ≤ 1 := by
    simpa using (pow_le_pow_left₀ hy hy1 4)
  have h2 : 1 ≤ x^2 := by nlinarith
  have h3 : 1 ≤ (x+y)^2 := by nlinarith
  have h4 : (1-y)^6 ≤ (x-y)^6 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 6
  have h5 : y^4 ≤ x^2*(x+y)^2 := h1.trans (one_le_mul_of_one_le_of_one_le h2 h3)
  calc
    _ = y^4*y^2*(1-y)^6 := by ring
    _ ≤ x^2*(x+y)^2*y^2*(x-y)^6 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h5 (sq_nonneg y)) h4
        (by positivity) (by positivity)
    _ = _ := by ring

theorem weight_factor {a b : ℝ} (ha : 1/3 ≤ a)
    (hb : 0 ≤ b) (hb2 : b ≤ 2) :
    b^6 ≤ 108*(2*a^3*b^3) := by
  have ha3 : (1/3:ℝ)^3 ≤ a^3 := pow_le_pow_left₀ (by norm_num) ha 3
  have hb3 : b^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ hb hb2 3
  have h : b^3 ≤ 216*a^3 := by linarith
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ b^3 by positivity)]

theorem sixth_power {x y a b : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (ha : 1/3 ≤ a) (hb : 0 ≤ b) (hb2 : b ≤ 2) :
    (b*y*(1-y))^6 ≤ 108*(2*a^3*b^3*x^2*y^2*(x+y)^2*(x-y)^6) := by
  have ha0 : 0 ≤ a := by linarith
  have h := mul_le_mul (weight_factor ha hb hb2) (moment_factor hx hy hy1)
    (by positivity) (by positivity)
  linarith only [h]

theorem fourth_difference {y : ℝ} (hy : 0 ≤ y) :
    y-y^4 ≤ 3*y*(1-y) := by
  have h : 0 ≤ y*(1-y)^2*(y+2) := by positivity
  linarith

theorem nondecreasing_node {x : ℝ} (hx : 1 ≤ x) :
    x ≤ x^4 := by
  have h2 : x ≤ x^2 := by nlinarith
  nlinarith

theorem loss_low {x y a b : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*x+b*y-(a*x^4+b*y^4) ≤ 3*b*y*(1-y) := by
  linarith only [mul_le_mul_of_nonneg_left (fourth_difference hy) hb,
    mul_le_mul_of_nonneg_left (nondecreasing_node hx) ha]

theorem loss_high {x y a b : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*x+b*y ≤ a*x^4+b*y^4 := by
  exact add_le_add (mul_le_mul_of_nonneg_left (nondecreasing_node hx) ha)
    (mul_le_mul_of_nonneg_left (nondecreasing_node hy) hb)

theorem pressure_decrement {h k B : ℝ} (hB : 0 < B)
    (hM : B*h ≤ (13*B/16)*k) : 3*h/13 ≤ k-h := by
  apply (mul_le_mul_iff_right₀ hB).mp
  linarith

theorem time_error : (1:ℝ)/200 < 1/4/20-1/2^15 := by norm_num

theorem folded_tail {e p : ℝ} (he : 1/9 ≤ e) (hp : p ≤ 1/90) :
    1/20 ≤ (e-p)/2 := by linarith

theorem movement_return {P B t : ℝ} (hP : 0 < P) (hB : 0 < B)
    (ht : t ≤ B/(2^16*P)) :
    t*(2^26*P/B) ≤ 2^10 := by
  rw [le_div_iff₀ (by positivity : 0 < 2^16*P)] at ht
  field_simp
  linarith

theorem real_gap {g x u : ℝ} (hu : 0 < u)
    (hx : x ≤ 1/(2048*u)) (hg : 1/(1024*u)-x ≤ g) :
    1/(2048*u) ≤ g := by
  have h : 1/(1024*u) = 2*(1/(2048*u)) := by field_simp; norm_num
  linarith

end UnifiedTheory.Audit.WilsonExchangeClocks

