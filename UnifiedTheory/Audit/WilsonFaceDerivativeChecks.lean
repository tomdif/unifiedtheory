/-
  Coefficient Gram formula, lower bound and degree estimates for scalar plaquette derivatives.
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
namespace UnifiedTheory.Audit.WilsonFaceDerivativeChecks
open Finset
open scoped RealInnerProductSpace


theorem cayley_unit (s : ℝ) : (1-s/4)^2+s=(1+s/4)^2 := by ring

theorem coefficient_gram (x y z a b c u t : ℝ) (h : u^2+a^2+b^2+c^2=1) :
    (t*(a*x+b*y+c*z))^2+(u*x+b*z-c*y)^2+(u*y+c*x-a*z)^2+(u*z+a*y-b*x)^2
      = x^2+y^2+z^2+(t^2-1)*(a*x+b*y+c*z)^2 := by
  have q := congrArg (fun v : ℝ => v*(x^2+y^2+z^2)) h
  dsimp at q
  linarith

theorem coefficient_lower (x y z a b c u t : ℝ)
    (h : u^2+a^2+b^2+c^2=1) (ht : 1 ≤ t) :
    x^2+y^2+z^2 ≤
      (t*(a*x+b*y+c*z))^2+(u*x+b*z-c*y)^2+(u*y+c*x-a*z)^2+(u*z+a*y-b*x)^2 := by
  rw [coefficient_gram x y z a b c u t h]
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem minor_lower (K : ℝ) (h : 16 ≤ 2^6*K) : 1/4 ≤ K := by norm_num at h; linarith

theorem rescaled_ball (h z : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hu : h ≤ 1) :
    1+h^2*z/4 ≤ 1+z/4 := by
  nlinarith [mul_le_mul_of_nonneg_right (show h^2 ≤ 1 by nlinarith) hz]

theorem fourth_interaction (a v : ℝ) :
    a^4+6*a^2*(v/4)^2+4*a*(v/4)^3+(v/4)^4 ≤ (a^2+v^2)^2 := by
  nlinarith [sq_nonneg (a*v-v^2), sq_nonneg (a*v), sq_nonneg (v^2)]

theorem degree_next (s q m : ℝ) (h : 0 < m) (hs : s=2-q/(2*m^2)) :
    s-(2-(q+1)/(2*m^2))=1/(2*m^2) := by
  rw [hs]
  field_simp
  ring

theorem exponent_cost (p q m : ℝ) (hp : p ≤ 2) (hq : q ≤ 2)
    (ha : 0 ≤ q) :
    2*m^2*p*q ≤ 8*m^2 := by
  have h := mul_le_mul_of_nonneg_right hp ha
  have k : p*q ≤ 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg m)]

theorem derivative_iteration (V : ℕ → ℝ) (T : ℝ)
    (ht : 0 ≤ T) (h : ∀ n, V (n+1) ≤ T*V n) (n : ℕ) :
    V n ≤ T^n * V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      V (n+1) ≤ T * V n := h n
      _ ≤ T * (T^n * V 0) := mul_le_mul_of_nonneg_left ih ht
      _ = T^(n+1) * V 0 := by ring

theorem taylor_count {ι : Type*} (s : Finset ι) (a : ι → ℝ) (B D : ℝ)
    (h : ∑ i ∈ s, (a i)^2 ≤ B*D) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ)*B*D := by
  calc
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ)*(B*D) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem no_window_vector (e K t : ℝ) (h : 1 ≤ K*e)
    (ht : K*t < 1) (hk : 0 ≤ K) : t < e := by
  by_contra! h'
  linarith [mul_le_mul_of_nonneg_left h' hk]

end UnifiedTheory.Audit.WilsonFaceDerivativeChecks
