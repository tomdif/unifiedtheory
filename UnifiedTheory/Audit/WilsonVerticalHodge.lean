/-
Finite deductions for WILSON_VERTICAL_HODGE, WILSON_TWO_WIRINGS
and WILSON_SEAM_WINDINGS. The operator, probability, and contour
arguments are outside this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonVerticalHodge

/-- (T_n, U_{n-1}) including U_{-1}=0. -/
def pair (x : ℝ) : ℕ → ℝ × ℝ
 | 0 => (1,0)
 | n+1 =>
    let (a,b) := pair x n
    (x*a+(x^2-1)*b, a+x*b)

theorem cheb_recurrence (x : ℝ) (n : ℕ) :
    (pair x (n+2)).1 = 2*x*(pair x (n+1)).1 - (pair x n).1 := by
  simp only [pair]
  ring

theorem cheb_energy (x : ℝ) (n : ℕ) :
    (pair x n).1^2+(1-x^2)*(pair x n).2^2 = 1 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    simp only [pair]
    linear_combination ih

theorem high_interval {x : ℝ} (n : ℕ) (h : |x| ≤ 1) :
    |(pair x n).1| ≤ 1 := by
  have hx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) h]
  have hv := mul_nonneg hx (sq_nonneg (pair x n).2)
  have he := cheb_energy x n
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((pair x n).1+1),sq_nonneg ((pair x n).1-1)]

theorem low_interval {x : ℝ} (n : ℕ) (h : 1 ≤ x) :
    1 ≤ (pair x n).1 ∧ 0 ≤ (pair x n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih
    have hx : 0 ≤ x := by linarith
    have hf : 0 ≤ x^2-1 := by nlinarith
    have hc := mul_le_mul_of_nonneg_right h (show 0 ≤ (pair x n).1 by linarith)
    simp only [pair]
    exact ⟨by linarith [mul_nonneg hf hb], by linarith [mul_nonneg hx hb]⟩

theorem rotation_reserve {u v y s c w : ℝ}
    (hu : 0 ≤ u) (hc : c-1 ≤ y)
    (h : v*(y-s) = u*(w+y)) :
    u*(c-1)+v*s ≤ v*y-u*w := by
  nlinarith only [h,mul_le_mul_of_nonneg_left hc hu]

theorem energy_test {d r g u : ℝ}
    (h : u*d^2 ≤ r) (hr : r ≤ d*g) (hd : 0 ≤ d) (hg : 0 ≤ g) :
    u*d ≤ g := by
  rcases hd.eq_or_lt with h0 | hp
  · rw [← h0, mul_zero]
    exact hg
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h,hr]

theorem residue_identity {x z : ℝ} (hz : z ≠ 0) (hx : x+z ≠ 0) :
    (x/(x+z))/z = 1/z-1/(x+z) := by field_simp; ring

theorem arc_split {y a m : ℝ} (h : 2*y*a = 1-m) :
    2*y*a + m = 1 := by linarith

theorem bound_coth {m w : ℝ} (hm : m ≤ 1)
    (h : w*(1-m)=1+m) : (1-m)*w ≤ 2 := by nlinarith

theorem vertical_cost {D : ℝ} (h : 1024 ≤ D) :
    4*(1+3*D)*250 ≤ 3*D^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

theorem length_margin {a x : ℝ}
    (h : 1-22/1024 ≤ a) (h' : 6*(1-3/(2*1024^2)) ≤ x) :
    (587:ℝ)/100 < a*x := by
  have ha : 0 ≤ a := by linarith
  have hd : (0:ℝ) ≤ 6*(1-3/(2*1024^2)) := by norm_num
  have l := mul_le_mul h h' hd ha
  linarith

theorem ratio_from_sign {p q : ℝ} (hp : 0 < 1+p)
    (h : (1-p)/(1+p) ≤ q) (hu : q ≤ 1/40+(1+1/250)/176) :
    94/100 < p := by
  have u := (div_le_iff₀ hp).mp (h.trans hu)
  linarith

theorem balanced_corners (a b : ℝ) (h : a+b ≠ 0) :
    (a-b-b+a)/(a+b+b+a) = (a-b)/(a+b) := by
  have h2 : a+b+b+a ≠ 0 := by intro hz; apply h; linarith
  field_simp
  ring

theorem posterior_sign {a b : ℝ} (h : a+b ≠ 0) :
    (a+b)*((a-b)/(a+b)) = a-b := by
  field_simp

theorem posterior_second {a b : ℝ} (h : a+b ≠ 0) :
    1-((a-b)/(a+b))^2 = 4*a*b/(a+b)^2 := by
  field_simp
  ring

theorem sign_derivative (a b da db : ℝ) :
    (da-db)*(a+b)-(a-b)*(da+db) = 2*(da*b-a*db) := by ring

theorem balance_filter {p m e : ℝ} (h : p-m ≤ 1/10)
    (he : e ≤ (1+1/250)/176) :
    (p-m)/4+e < 3/97 := by linarith

theorem separated_pairs (x y : ℝ) :
    (x+y)^2-(x-y)^2 = 4*x*y := by ring

theorem posterior_variance {f : ℝ} (h : |f| ≤ 1) :
    (1-f^2)^2 ≤ 1-f^2 := by
  have k := mul_self_le_mul_self (abs_nonneg f) h
  have l : 0 ≤ 1-f^2 := by nlinarith [sq_abs f]
  nlinarith [mul_nonneg l (sq_nonneg f)]

theorem concentration_filter {E w a t : ℝ} (ht : 0 < t)
    (h : t*w ≤ E) (he : E ≤ a*t) : w ≤ a :=
  le_of_mul_le_mul_left (by nlinarith only [h,he]) ht

/-- Gaussian dispersion with z the transfer contraction. -/
theorem nearest_chain {b x z : ℝ} (hz : z ≠ 0)
    (h : (2*b+x)*z = b*(1+z^2)) :
    b*(z+1/z-2)=x := by
  field_simp
  nlinarith only [h]

theorem seam_translation (b x y a : ℝ) :
    -(b^2*(y-x)^2-2*b*a*(y-x)+a^2)+a^2
    = -b^2*(y-x)^2+2*b*a*(y-x) := by ring

theorem disk_bound : (144:ℝ)/512 / (1-144/512) < 1/2 := by norm_num

theorem circle_lower {f g k : ℝ} (h : k ≤ f) (hg : |g| ≤ k/2) :
    k/2 ≤ f+g := by
  rw [abs_le] at hg
  linarith

theorem odd_variance (x y a : ℝ) :
    (x-a)^2+(y-a)^2=2*((x-y)/2)^2+2*((x+y)/2-a)^2 := by ring

theorem square_product (x y : ℝ) :
    1-x*y=(1-x)+(1-y)-(1-x)*(1-y) := by ring

end UnifiedTheory.Audit.WilsonVerticalHodge
