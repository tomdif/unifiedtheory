/-
  Nested insertions, terminal terms and signed rows.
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
namespace UnifiedTheory.Audit.WilsonComparableForceBounds
open Finset
open scoped RealInnerProductSpace


section Color
variable {ι κ : Type*}

theorem nested_adjoint (f score rem beta terminal inner self q tail err g : ℝ)
    (hs : f=score+terminal+g*q+err)
    (hq : q=beta+inner+rem)
    (ht : tail=score+g*(beta-self)) :
    f-tail-terminal-g*inner = err+g*(rem+self) := by
  rw [hs,hq,ht]
  ring

theorem signed_product_rule (w a b c g : ℝ) :
    w*(a-g*b)-(a*w-g*(w*b+c))=g*c := by ring

theorem self_bracket_zero (a x y : ℝ) : a*x*y-a*y*x=0 := by ring

theorem bracket_trace (a b c d e f g h i : ℝ) :
    (b*i-c*h)*d+(c*g-a*i)*e+(a*h-b*g)*f=
      (e*c-f*b)*g+(f*a-d*c)*h+(d*b-e*a)*i := by ring

theorem transpose_two_sums (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (b : ι → κ → ℝ) (c : κ → ℝ) :
    (∑ i ∈ s, a i * ∑ j ∈ t, b i j * c j) =
      ∑ j ∈ t, (∑ i ∈ s, a i * b i j)*c j := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end Color

theorem terminal_charge (L g a r u : ℝ) (hL : 0 < L)
    (ha : 0 ≤ a) (hx : g*L ≤ 1)
    (hr : |r| ≤ g*a/L) (hu : |u| ≤ a/L^2) :
    |(u+r)^2-u^2| ≤ 3*g*a^2/L^3 := by
  have hh : g*a/L ≤ a/L^2 := by
    rw [div_le_div_iff₀ hL (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg ha hL.le)]
  have ht : |2*u+r| ≤ 3*a/L^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show 3*a/L^2=3*(a/L^2) by ring]
    linarith
  rw [show (u+r)^2-u^2=(2*u+r)*r by ring,abs_mul]
  apply (mul_le_mul ht hr (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem double_residual (g L a : ℝ) (ha : 0 ≤ a)
    (hx : g*L ≤ 1) : g^3*L*a ≤ g^2*a := by
  nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (sq_nonneg g) ha)]

theorem velocity_normalization (x r c : ℝ) (hr : 0 < r) (hx : 0 < x) :
    (x/r^3)*(r^3/x*c)=c := by field_simp

end UnifiedTheory.Audit.WilsonComparableForceBounds

