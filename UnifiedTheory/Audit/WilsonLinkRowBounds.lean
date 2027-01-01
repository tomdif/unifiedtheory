/-
  Selected algebra for common link projections and commutator estimates.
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
namespace UnifiedTheory.Audit.WilsonLinkRowBounds
open Finset
open scoped RealInnerProductSpace


theorem opposite_components (x j e : ℝ) (h : j=2*x+e) :
    2*x=j-e := by linarith

theorem corner_component (x y z i j k a b c : ℝ)
    (hi : i=x+y+a) (hj : j=x+z+b) (hk : k=x/2+y+z/2+c) :
    x=(i-a)+(j-b)/2-(k-c) := by linarith

theorem corner_estimate (x y z : ℝ) :
    (x+y/2-z)^2 ≤ (9/4)*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (y-x/2), sq_nonneg (x+z), sq_nonneg (y+z/2)]

theorem opp_estimate (x y : ℝ) :
    ((x-y)/2)^2 ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x+y)]

theorem quartet_balance (a b c d e f g h : ℝ)
    (he : e=a-b+(c+d-f-g)/2) (hh : h=b+e) :
    a=h-(c+d)/2+(f+g)/2 := by linarith

theorem transverse_estimate (x y z : ℝ) :
    (x-y/2+z/2)^2 ≤ 3/2*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (y+x/2), sq_nonneg (z-x/2), sq_nonneg (y+z)]

theorem absorb_weak (E F b C e : ℝ) (he : 0 ≤ E) (hc : 0 ≤ C)
    (heps : C*e ≤ 1/2) (hf : F ≤ b + e*E)
    (h : E ≤ C*F) : E ≤ 2*C*b := by
  nlinarith [mul_le_mul_of_nonneg_right heps he, mul_le_mul_of_nonneg_left hf hc]

theorem strong_tilt (b s c : ℝ) (hb : 1 ≤ b) (hc : 0 ≤ c)
    (hs : c ≤ s) : c/2 ≤ (1+b*s)/(1+b) := by
  rw [le_div_iff₀ (by linarith : 0 < 1+b)]
  nlinarith

theorem weak_absorption (E B m K L z : ℝ)
    (hK : 0 ≤ K) (hz : 1 ≤ z) (hB : 0 ≤ B)
    (h : E ≤ K*(B+m)) (hl : m ≤ L*z*B) :
    E ≤ K*(1+L)*z*B := by
  have he : B+m ≤ (1+L)*z*B := by nlinarith
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hK)

theorem commutator_difference (a b c e f : ℝ)
    (he : e=b) (hf : f=a) (x y : ℝ) :
    (x-a-e+c)-(y-b-f+c)=x-y := by linarith

theorem minimum_first_variation (a b r : ℝ) (ha : a ≤ r) (hb : b ≤ r)
    (hr : 0 ≤ r) :
    -a-b+min 0 a+min 0 b ≥ -2*r := by
  have p : a - r ≤ min 0 a := le_min (by linarith) (by linarith)
  have q : b - r ≤ min 0 b := le_min (by linarith) (by linarith)
  linarith

theorem direction_signs (a b : ℝ) :
    (a ≤ 0 ∧ b ≤ 0) ∨ (b ≤ 0 ∧ -a ≤ 0) ∨
    (-a ≤ 0 ∧ -b ≤ 0) ∨ (-b ≤ 0 ∧ a ≤ 0) := by
  rcases le_total a 0 with h|h <;> rcases le_total b 0 with k|k <;>
    simp [h,k]

theorem circle_loss (r d m : ℝ) (h : m^2 ≤ 2*r*d)
    (h' : r ≤ 6) (hd : 0 ≤ d) : m^2/12 ≤ d := by
  nlinarith

theorem power_t (b : ℝ) (hb : 0 ≤ b) :
    b/(256*(1+b)) ≤ 1/256 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem fourth_power (E W N G T k : ℝ)
    (hT : 0 ≤ T) (hk : 0 ≤ k) (h₁ : E ≤ k*T*W)
    (h₂ : W ≤ k*T^3*(N+G)) :
    E ≤ k^2*T^4*(N+G) := by
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_nonneg hk hT)]

theorem total_plaquette (g n h a x : ℝ)
    (hg : 0 ≤ g) (hn : 0 ≤ n)
    (h1 : 4*g ≤ h*x+a) (h2 : x^2 ≤ 504*g+36*n)
    (h3 : a^2 ≤ 1728*g*n) : g ≤ 1000*(h^2+n) := by
  have ha' : a ≤ g+432*n := by
    by_contra! he
    nlinarith [sq_nonneg (g-432*n)]
  nlinarith [sq_nonneg (x-252*h)]

theorem apply_rows (E B d c k : ℝ)
    (h : c*E ≤ B) (he : B ≤ k*d*E) (hE : 0 < E) :
    c ≤ k*d := by
  exact le_of_mul_le_mul_right (h.trans he) hE

theorem rate_case (q m u v : ℝ) (h : m ≤ q/2+u+v)
    (hu : u ≤ m/4) (hv : v ≤ m/2) : m/2 ≤ q := by
  linarith

theorem coefficient_remainder (n : ℝ) (hn : 0 ≤ n) (g : ℝ) (hg : g ≤ 3/10) :
    (1/200)*n ≤ (61/200-g)*n := by
  exact mul_le_mul_of_nonneg_right (by linarith) hn

theorem moment_reduction (x y k : ℝ) (hy : 0 ≤ y)
    (hk : 1 ≤ k) (h : x^2 ≤ k*(x+y)*y) :
    x ≤ 2*k*y := by
  by_contra! ha
  have h1 : 0 < x := by nlinarith
  have h2 : y ≤ x := by nlinarith
  have h3 : (x+y)*(k*y) ≤ 2*x*(k*y) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  nlinarith only [h3, h, mul_lt_mul_of_pos_right ha h1]

end UnifiedTheory.Audit.WilsonLinkRowBounds
