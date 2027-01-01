/-
  Sevenfold separation and moment selection, with imperfect even dominance.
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
namespace UnifiedTheory.Audit.WilsonSevenFoldRigidity
open Finset
open scoped RealInnerProductSpace


theorem even_mass (a b e R v : ℝ) (h : R ≤ a+b+e)
    (h1 : b ≤ a+e) (h2 : v ≤ R) (he : 6*e ≤ v) :
    v/3 ≤ a := by linarith

theorem first_moment (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : q*x ≤ 1) : q^3*x^4 ≤ x := by
  have he := pow_le_one₀ (mul_nonneg hq hx) h (n:=3)
  linarith only [mul_le_mul_of_nonneg_right he hx]

theorem drop_small (x y z a b c D H : ℝ)
    (h₂ : 0 ≤ y) (h₃ : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) (h₄ : x-a ≤ D) (h₅ : y-b ≤ D) (h₆ : z-c ≤ D)
    (ha' : a ≤ H) (hb' : b ≤ H) (hy : y ≤ H) (hz : z ≤ H) :
    x*y*z-a*b*c ≤ 3*D*H^2 := by
  have e₁ : (x-a)*(y*z) ≤ D*(H*H) :=
    mul_le_mul h₄ (mul_le_mul hy hz h₃ (h₂.trans hy)) (by positivity) hD
  have e₂ : (y-b)*(a*z) ≤ D*(H*H) :=
    mul_le_mul h₅ (mul_le_mul ha' hz h₃ (ha.trans ha')) (by positivity) hD
  have e₃ : (z-c)*(a*b) ≤ D*(H*H) :=
    mul_le_mul h₆ (mul_le_mul ha' hb' hb (ha.trans ha')) (by positivity) hD
  linarith only [e₁,e₂,e₃]

theorem weighted_gaps (u v w d : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : u ≤ v) (hd : d ≤ w*u^3*(v-u)) :
    d ≤ w*u^2*v^2-w*u^4 ∧ d ≤ w*v^4-w*u^2*v^2 := by
  have ht : 0 ≤ v-u := by linarith
  have hv := hu.trans h
  have h1 : w*u^2*u*(v-u) ≤ w*u^2*(v+u)*(v-u) := by gcongr; linarith
  have h2 : w*u^2*u*(v-u) ≤ w*v^2*(v+u)*(v-u) := by gcongr; linarith
  constructor <;> linarith

theorem separate_pair (x y z d : ℝ) (hd : 0 < d) (h : x+d≤y)
    (hz : |x-z|≤d/3) : d/3 < |y-z| := by
  rw [abs_le] at hz
  linarith [le_abs_self (y-z)]

theorem one_product (a w : ℝ) :
    a*w^(7*3)-2*w^7*(a*w^(7*2))+(w^7)^2*(a*w^(7*1)) = 0 := by ring

theorem selected_node (a b x y w e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 1≤x) (hy : 0 ≤ y)
    (h : (a*x^3+b*y^3)-2*w*(a*x^2+b*y^2)+w^2*(a*x+b*y) ≤ e) :
    a*(x-w)^2 ≤ e := by
  linarith only [h,mul_nonneg (mul_nonneg hb hy) (sq_nonneg (y-w)),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hx)) (sq_nonneg (x-w))]

theorem switch_power (x e : ℝ) (he : 0 ≤ e) (hx : 0 ≤ x)
    (h : 1-e ≤ x^7) : 1-e ≤ x^3 := by
  rcases le_total x 1 with h1|h1
  · have ht := pow_le_one₀ hx h1 (n:=4)
    linarith only [h, mul_le_mul_of_nonneg_left ht (show 0 ≤ x^3 by positivity)]
  · linarith [one_le_pow₀ h1 (n:=3)]

theorem cost_powers (q : ℝ) :
    q^3*(q^4822*q^1800*q^1800)^2*q^2940 = q^19787 := by
  simp only [← pow_add,← pow_mul]

end UnifiedTheory.Audit.WilsonSevenFoldRigidity
