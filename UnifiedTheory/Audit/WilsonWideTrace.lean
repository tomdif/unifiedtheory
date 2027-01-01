/-
Selected finite inequalities for WILSON_WIDE_TRACE and WILSON_WIDE_COUNT.
Analytic reductions, convergence, and infinite sums are outside this module.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonWideTrace

theorem omit_one (s t u : ℝ) (h : s ≤ t) :
    s-u-(t-1) ≤ 1-u := by linarith

theorem middle_strip (a b c d u v w m e f : ℝ)
    (h : 0 ≤ a) (k : 0 ≤ d) (hd : d ≤ m)
    (hb : b ≤ d) (hc : a-c ≤ e) (he : 0 ≤ e) (hf : u ≤ f) (hv : 0 ≤ v)
    (hw : w = a*b + u - (c*d+v)) :
    w ≤ e*m+f := by
  linarith only [hw,hf,hv,mul_le_mul_of_nonneg_left hb h,
    mul_le_mul_of_nonneg_right hc k,mul_le_mul_of_nonneg_left hd he]

theorem log_interval (x r : ℝ) (h : 0 ≤ r) (k : 64*r ≤ x) :
    3*x/16 ≤ x/4-4*r ∧ x/4-4*r ≤ x/4 := by constructor <;> linarith

theorem radial_factors (b r : ℝ) :
    9/2*b-3*b+3/2*(3*r) = 3/2*b+9/2*r := by ring

theorem poisson_term (a x c : ℝ) :
    6*(a*x^3/2+c/6-1)=3*a*x^3-6+c := by ring

theorem perron (x y r : ℝ) (hl : y-x ≤ r) (hu : r ≤ x)
    (a e : ℝ) (hx : x ≤ a+e) (hy : 2*a-e ≤ y) :
    a-2*e ≤ r ∧ r ≤ a+e := by constructor <;> linarith

theorem secant_one (u v w : ℝ) (h : v-u ≤ (w-v)/2) :
    3*v-2*u ≤ w := by linarith

theorem secant_step (a b c d x y : ℝ) (h : 2*b-a ≤ c) (k : c ≤ d)
    (hb : x ≤ b) (ha : a ≤ y) : 2*x-y ≤ d := by linarith

theorem secant_iteration (x y v : ℝ) (p : ℕ → ℝ)
    (h : ∀ i, 2*p (i+1)-y ≤ p i) (n : ℕ)
    (hn : x ≤ p n) (hv : p 0 ≤ v) :
    2^n*x - (2^n-1)*y ≤ v := by
  have u : ∀ j : ℕ, 2^j*p j - (2^j-1)*y ≤ p 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      linarith only [ih,mul_le_mul_of_nonneg_left (h j) (show (0:ℝ) ≤ 2^j by positivity)]
  linarith only [u n,hv,mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 2^n by positivity)]

theorem three_sides (x y a e z : ℝ)
    (h : 8*x-7*y ≤ z) (k : z ≤ y) (hx : a-e ≤ x) (hy : y ≤ a+e) :
    a-15*e ≤ z ∧ z ≤ a+e := by constructor <;> linarith

theorem four_sides (x y a e z : ℝ)
    (h : 16*x-15*y ≤ z) (k : z ≤ y) (hx : a-e ≤ x) (hy : y ≤ a+e) :
    a-31*e ≤ z ∧ z ≤ a+e := by constructor <;> linarith

theorem common_bulk (x y p a b c : ℝ) (hx : p+a-b ≤ x) (hu : x ≤ p+a+b)
    (hy : p-c ≤ y) (hv : y ≤ p+c) :
    a-(b+c) ≤ x-y ∧ x-y ≤ a+(b+c) := by constructor <;> linarith

theorem pressure_ratio (t n x y : ℝ) (h : 0 < t) :
    t*n^3*(x-y)=(n/t)^3*(t^4*x-t^4*y) := by
  field_simp

theorem zero_modes (b a c r : ℝ) :
    b+9/2*r-c+(a-6*r) = b+a-3/2*r-c := by ring

theorem common_offset (h t u r s : ℝ) :
    (h+t+r)-(h+u+s)=t-u+(r-s) := by ring

theorem tilt_minimum (a t x : ℝ) (ha : 0 < a) (ht : 0 < t) (hx : 0 < x) :
    4*a/t^3 ≤ a/x^3 + 3*a/t^4*x := by
  have k : 0 ≤ (x-t)^2*(3*x^2+2*x*t+t^2) := by positivity
  field_simp
  linarith only [k]

theorem energy_power (a t : ℝ) (ht : 0 < t) :
    (4*a/t^3)^4 = 4^4*a*(3*a/t^4)^3/27 := by
  field_simp
  ring

theorem state_tail (r e w : ℝ) (hw : 0 ≤ w) (he : e ≤ r) : w*e ≤ w*r :=
  mul_le_mul_of_nonneg_left he hw

theorem cubic_moment (x : ℝ) (h : 0 < x) :
    1/x^3-1+3*(x-1)=(x-1)^2*(3*x^2+2*x+1)/x^3 := by
  field_simp
  ring

theorem cubic_error (x : ℝ) (h : 0 < x) :
    1/x^3-1+3*(x-1)-6*(x-1)^2 =
      -(x-1)^3*(6*x^2+3*x+1)/x^3 := by
  field_simp
  ring

end UnifiedTheory.Audit.WilsonWideTrace
