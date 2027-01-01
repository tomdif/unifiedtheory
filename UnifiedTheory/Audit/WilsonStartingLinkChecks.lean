/-
  Schur comparison and norm transfer for the pinned tangential layer.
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
namespace UnifiedTheory.Audit.WilsonStartingLinkChecks
open Finset
open scoped RealInnerProductSpace


theorem schur_lower (q z r a c : ℝ)
    (hp : r ≤ q) (ha : a ≤ 2*q+2*c*r)
    (hz : z ≤ a) (hc : 0 ≤ c) : z+r ≤ (3+2*c)*q := by
  nlinarith [mul_le_mul_of_nonneg_left hp hc]

theorem schur_curl_constant (q z r a : ℝ) (hp : r ≤ q)
    (ha : a ≤ 2*q+48*r) (hz : z ≤ a) :
    z+r ≤ 51*q := by linarith

theorem schur_upper (q x r : ℝ) (hx : 0 ≤ x) (hq : q ≤ 2*x+51*r) :
    q ≤ 51*(x+r) := by linarith

theorem score_cancellation (u v w a c : ℝ) :
    (u+2*a+c)-(v+2*a+c+w)=u-v-w := by ring

theorem posterior_mixed (x y z a b : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ b)
    (hz : |z| ≤ |x| * |y|) : |z| ≤ a*b := by
  have h : 0 ≤ a := le_trans (abs_nonneg x) hx
  exact le_trans hz (mul_le_mul hx hy (abs_nonneg _) h)

theorem conditional_shift (q t s u v w : ℝ)
    (h : q*t+s=u) :
    q*(t+v)^2+2*(s-u)*(t+v)+w =
        q*t^2+2*(s-u)*t+w+q*v^2 := by
  rw [← h]
  ring

theorem effective_mixed (a b x y k : ℝ) :
    (a+x)^2+(b+y)^2+k*x^2 =
        a^2+b^2+2*(a*x+b*y)+(1+k)*x^2+y^2 := by ring

theorem discrete_form_order (x y z w : ℝ)
    (h : y ≤ z) : 2*w-x-z ≤ 2*w-x-y := by linarith

theorem vector_resolvent (r s t a : ℝ) (hr : r ≤ s) (ha : a ≤ t-s) :
    a ≤ t-r := by linarith

theorem normal_trace_cost :
    (-1:ℝ)+1/5000+(1+1/2000)/2 < -2/5 := by norm_num

theorem covariance_cost :
    (-2:ℝ)+2/5000+1/50+(1+1/2000) < -2/5 := by norm_num

theorem uncentered_noise_cost :
    (-1:ℝ)+1/5000+1/50 < -9/10 := by norm_num

theorem n32_baseline :
    1/(1+(2:ℝ)/3*65^2)=3/8453 := by norm_num

theorem n32_improvement_ratio :
    (6334:ℝ)/1000000*9 < 62415/1000000 := by norm_num

theorem pin_sum {ι : Type} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 1 ≤ p i) :
    (∑ i ∈ s, (x i)^2) ≤ ∑ i ∈ s, p i*(x i)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp i hi) (sq_nonneg (x i))

theorem trace_sum {ι : Type} (s : Finset ι) (u v : ι → ℝ)
    (c : ℝ) (h : ∀ i ∈ s, |u i| ≤ c*|v i|) :
    ∑ i ∈ s, (u i)^2 ≤ c^2*∑ i ∈ s, (v i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h' := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
  rwa [sq_abs, mul_pow, sq_abs] at h'

end UnifiedTheory.Audit.WilsonStartingLinkChecks
