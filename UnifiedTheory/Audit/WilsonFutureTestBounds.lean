/-
  Future test cancellation, weak residual and finite Volterra iteration.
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
namespace UnifiedTheory.Audit.WilsonFutureTestBounds
open Finset
open scoped RealInnerProductSpace


theorem bridge_derivative (m d : ℝ) :
    d*m+(1-m)*(-d) = (2*m-1)*d := by ring

theorem later_cancellation (m d h a b f w : ℝ) :
    (2*m-1)*d*h*w/2 + d*a*b + (d*f*w - m*d*h*w - d*a*b) =
      -d*h*w/2+d*f*w := by ring

theorem future_list {ι : Type*} (S : Finset ι)
    (d h a m : ℝ) (q : ι → ℝ) :
    (2*m-1)*d*h/2+(∑ i ∈ S, a*q i)-
       (m*d*h+(∑ i ∈ S, a*q i)) = -d*h/2 := by ring

theorem weak_error (h a f x v : ℝ) :
    h+a*v*x = (h+a*v*f)+(a*v)*(x-f) := by ring

theorem fixed_row_step (w k r e v : ℝ) (h : v=r+k*e) :
    w*v=w*r+(w*k)*e := by rw [h]; ring

theorem second_row_step (x y z r t k a : ℝ)
    (hx : x=r-k*y) (hy : y=t-a*z) :
    x=r-k*t+k*a*z := by rw [hx,hy]; ring

theorem finite_iteration (e₀ e₁ e₂ e₃ e₄ e₅ e₆ c a : ℝ) (ha : 0 ≤ a)
    (h₀ : e₀ ≤ c+a*e₁) (h₁ : e₁ ≤ c+a*e₂)
    (h₂ : e₂ ≤ c+a*e₃) (h₃ : e₃ ≤ c+a*e₄)
    (h₄ : e₄ ≤ c+a*e₅) (h₅ : e₅ ≤ c+a*e₆) :
    e₀ ≤ (1+a+a^2+a^3+a^4+a^5)*c + a^6*e₆ := by
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ (pow_nonneg ha 2),
    mul_le_mul_of_nonneg_left h₃ (pow_nonneg ha 3),
    mul_le_mul_of_nonneg_left h₄ (pow_nonneg ha 4),
    mul_le_mul_of_nonneg_left h₅ (pow_nonneg ha 5)]

theorem smoothing_power (m c : ℝ) :
    (1-m)*c+(1-m)*m*c+m^2*c=c := by ring

end UnifiedTheory.Audit.WilsonFutureTestBounds

