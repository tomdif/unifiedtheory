/-
  Periodic correction and transmission of the Hamiltonian rate estimates.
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
namespace UnifiedTheory.Audit.WilsonPeriodicClockBounds
open Finset
open scoped RealInnerProductSpace


theorem order_bound (p x : ℝ) (hp : 1 ≤ p)
    (hs : 2*x ≤ p*(1+p)) (hx : p*p=1+x^2) (h : 0 ≤ x) :
    1-1/p ≤ x/2 := by
  have h₀ : 0 < p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hs h
  have h₂ : 2*(p-1)*(1+p) ≤ x*p*(1+p) := by
    nlinarith only [hx,h₁]
  have h₃ := le_of_mul_le_mul_right h₂ (show 0 < 1+p by linarith)
  rw [sub_le_comm, le_div_iff₀ h₀]
  nlinarith

theorem high_label_error (n : ℝ) (hn : 1 ≤ n) :
    1 ≤ (n+3)/4 ∧ (n+1)/4 ≤ n ∧ (n+1)/4 ≤ (n+3)/4 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem ordinary_casimir (n m : ℝ) :
    2*(n*(n+2)+m*(m+2))-(n+m)*(n+m+2)=(n-m)^2+2*(n+m) := by ring

theorem two_link_difference (a c n m : ℝ) (hm : 0 ≤ m)
    (hn : m ≤ n) (h : 3*c ≤ a) :
    (n+m)*(2*c+a/3) ≤ (n+m)*a := by
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem absorb_spin_tail (S P d : ℝ) (hs : S < 3)
    (h : P ≤ 4*d+(S/3)*P) : P ≤ 4*d/(1-S/3) := by
  rw [le_div_iff₀ (by linarith : 0<1-S/3)]
  linarith

theorem combined_error (r S H P L : ℝ) :
    r+L+(P-(H*S^2/6+L))=r+P-H*S^2/6 := by ring

theorem centered_period (s d v t : ℝ) (h : s=d*t) :
    d*(t/2-0)*v-d*(t/2-t)*v=s*v := by
  subst s
  ring

theorem fixed_ball (a b x d : ℝ) (ha : 0 < a)
    (h : b+d ≤ a*x) : (b+d)/a ≤ x := by
  rw [div_le_iff₀ ha]
  nlinarith

theorem strict_reserve (x S : ℝ) (hx : 0 < x) (h : S+x < 3) :
    ((S+x)^2-S^2)/12 < x/2 := by
  nlinarith [mul_pos hx (show 0 < 3-S-x by linarith)]

theorem normalized_solution (x y u a : ℝ) (h : a=1-2*(x+y)) :
    1/2-(6*(x+y+a*u))/6=a*(1/2-u) := by
  subst a
  ring

theorem low_sector_saving (a x b H A : ℝ)
    (hx : 0 ≤ x) (h : A ≤ H) (hp : 0 < A) :
    x*(1-(a+12/b)/(1-1/b)) ≤ H*x/A-(a+12/b)*x/(1-1/b) := by
  have h₁ : x ≤ H*x/A := by
    rw [le_div_iff₀ hp]
    nlinarith
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm x (a+12/b)]
  linarith only [h₁]

theorem rate_split (A D η g l h : ℝ) (ha : 0 < A)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (h₁ : g ≤ 12*D+24*A*η) (h₂ : g ≤ 18*D) :
    g*(l/(24*A)+h/(36*A)) ≤ D/(2*A)*(l+h)+η*l := by
  have t1 := mul_le_mul_of_nonneg_right h₁ hl
  have t2 := mul_le_mul_of_nonneg_right h₂ hh
  field_simp
  nlinarith only [t1,t2]

end UnifiedTheory.Audit.WilsonPeriodicClockBounds
