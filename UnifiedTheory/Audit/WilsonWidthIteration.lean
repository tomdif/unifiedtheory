/-
Finite inequalities and the contraction argument for WILSON_WIDTH_ITERATION.md.
The continuum extraction and analytic estimates remain in the mathematical note.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonWidthIteration

theorem scale_shift (z z' B B' : ℝ) (hz : 0 ≤ z) (h : z = z')
    (hb : 0 < B') (hd : B' ≤ B) : z/B ≤ z'/B' := by
  rw [← h]
  exact div_le_div_of_nonneg_left hz hb hd

theorem shifted_rank (x r t a b q : ℝ) (hx : 1/2 < x) (ht : 0 < t)
    (hr : t*(r-1/2) = x-1/2)
    (hm : (r-1/2)*(a+q) ≤ (x-1/2)*(b+q)) :
    a-(t-1)*q ≤ t*b := by
  have h := mul_le_mul_of_nonneg_left hm ht.le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx)
  linear_combination h - (a+q)*hr

theorem earlier_position (x t : ℝ) (ht : 1 ≤ t) (hx : t ≤ x) :
    1 ≤ 1/2+(x-1/2)/t ∧ 1/2+(x-1/2)/t ≤ 2*x/t := by
  have ht0 : 0 < t := by linarith
  constructor <;> field_simp <;> linarith

theorem euler_three (S F a b err : ℝ) (hS : S = F-a)
    (hD : -err ≤ 3*a+b) : S ≤ F+b/3+err/3 := by linarith

theorem euler_pair (S F a b c u v err : ℝ) (hS : S = F-a)
    (hD : -err ≤ 2*a+b+c) (hb : b ≤ u-F) (hc : c ≤ v-F) :
    S ≤ (u+v)/2+err/2 := by linarith

theorem clock_integral_coeff (X f i : ℝ)
    (hi : i ≤ (X-1)*f/2) : X*f+2*i ≤ (2/3)*f*(3*(X-1/2)) := by linarith

theorem positive_part_absorb (u z r : ℝ) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hu : u ≤ (2/3+1/12)*max u 0 + z+r) : max u 0 ≤ 4*(z+r) := by
  rcases le_total u 0 with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h] at *; linarith

theorem linear_chord (x X : ℝ) (h : x ≤ X) (hX : 1 < X) :
    (x-1)/(X-1) ≤ x/X := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem pair_coeff (x y d : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : 0 ≤ d) :
    x*y*d+(4*d)*(x+y) ≤ 9*x*y*d := by
  have h : x+y ≤ 2*x*y := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h hd]

theorem corner_coeff (x : ℝ) (h : 1 ≤ x) :
    0 ≤ (x-1)/(2*x-1) ∧ (x-1)/(2*x-1) ≤ 1/2 := by
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem triple_corner (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ 1/2) (hb' : b ≤ 1/2) (hc' : c ≤ 1/2) :
    0 ≤ 8*a*b*c ∧ 8*a*b*c ≤ 1 := by
  have p : 8*a*b ≤ 2 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

theorem dyadic_sum (P G : ℕ → ℝ) (h0 : ∀ i, G i ≤ G (i+1)+P i-P (i+1))
    (n : ℕ) : G 0 ≤ G n + P 0 - P n := by
  induction n with
  | zero => linarith
  | succ n ih => linarith [h0 n]

theorem dyadic_ratio (c r x : ℝ) (hc : c*(1-r) = x) (n : ℕ) :
    c*r^n-c*r^(n+1) = x*r^n := by rw [← hc]; ring

theorem end_scale (p m b h : ℝ) (hb : 1 ≤ b) (hp : 0 ≤ p)
    (hh : 1 ≤ h) (h1 : p*m^2*b*h^3 ≤ 1) : p*(h*m)^2 ≤ 1 := by
  have h2 : 1 ≤ b*h := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p*(h*m)^2 by positivity)
  linarith

theorem last_scale (p m b h : ℝ) (h1 : 1 < p*m^2*b*(2*h)^3) :
    1 < (8*b)*p*m^2*h^3 := by linarith

theorem scale_charge (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (h : v ≤ 1) :
    u^2 ≤ v := by nlinarith

theorem clock_cost (v a b : ℝ) (hv : 0 < v) :
    v*(a/v^2+b/(2*v^2))=(a+b/2)/v := by field_simp

theorem short_rescaling (x y t D F H : ℝ) (ht : 0 < t)
    (hf : F ≤ H) (hh : H ≤ (x/t)*(y/t)*D*t) :
    F ≤ x*y*D/t := by
  have he : (x/t)*(y/t)*D*t = x*y*D/t := by field_simp
  exact hf.trans (hh.trans_eq he)

theorem middle_chord (t d y z a b : ℝ)
    (ht : t ≤ 1) (hd : a ≤ d) (hz : z ≤ b)
    (h : (2-t)*d-(1-t)*z ≤ y) :
    (2-t)*a-(1-t)*b ≤ y := by
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2-t by linarith),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-t by linarith)]

theorem middle_price (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/16) :
    (1+5*x)^2 ≤ 2 ∧ (1+5*x)^2-1 ≤ 12*x := by
  constructor <;> nlinarith

theorem middle_principal (r a d : ℝ) (hr : 1/4 ≤ r) (ha : 1 ≤ a)
    (hd : 0 ≤ d) : d/36 ≤ a*r*(d/9) := by
  have h : 1/4 ≤ a*r := by nlinarith
  nlinarith

theorem late_average (x y F H : ℝ) (h : x ≤ y) (hx : 0 ≤ x)
    (hH : 0 ≤ H) (hF : F ≤ H) : x*F ≤ y*H := by nlinarith [mul_le_mul_of_nonneg_left hF hx, mul_le_mul_of_nonneg_right h hH]

theorem absorb (P c E : ℝ) (hp : 0 ≤ P)
    (hc : c ≤ 1/72) (h : P/36 ≤ c*P + E) : P ≤ 72*E := by
  linarith [mul_le_mul_of_nonneg_right hc hp]

theorem width_bound {ι : Type*} (f : ι → ℝ) (i : ι)
    (hmax : ∀ j, f j ≤ f i) (hp : 0 ≤ f i) (E : ℝ)
    (h : f i ≤ E ∨ ∃ a b c : ℝ, a+b+c ≤ 1/72 ∧
      f i/36-a*f i ≤ b*f i+c*f i+E) :
    ∀ j, f j ≤ 72*E := by
  intro j
  apply (hmax j).trans
  rcases h with h|⟨a,b,c,hc,h1⟩
  · linarith
  · exact absorb (f i) (a+b+c) E hp hc (by linarith)

theorem power_condition (v l : ℝ)
    (h : 1 < v*(1+l/2)) : 1-v < v*l/2 := by linarith

end UnifiedTheory.Audit.WilsonWidthIteration
