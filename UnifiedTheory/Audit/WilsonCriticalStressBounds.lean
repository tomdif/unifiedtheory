/-
  Local color matrix and orientation factors in the signed stress identity.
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
namespace UnifiedTheory.Audit.WilsonCriticalStressBounds
open Finset
open scoped RealInnerProductSpace


theorem vertex_correction (p m : ℝ) :
    (p^2+m^2)/2 - ((p+m)/2)^2 = (p-m)^2/4 := by ring

theorem stress_psd {ι : Type} [Fintype ι] (u p m : ι → ℝ) :
    0 ≤ (∑ i,u i*((p i+m i)/2))^2 +
      ∑ i,(u i)^2*(((p i)^2+(m i)^2)/2 - ((p i+m i)/2)^2) := by
  apply add_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  rw [vertex_correction]
  positivity

theorem gaussian_precision (x y : ℝ) :
    6*x^2-2*x*y+6*y^2 = 6*(x-y/6)^2+35*y^2/6 := by ring

theorem residual_pair :
    (6:ℝ)*(1/35-(6/35)/6-(6/35)/6+(1/35)/36) = -(1/6) := by norm_num

theorem orientation (s t u v a b c : ℝ) (hs : s^2=1) (ht : t^2=1) :
    s*t*u*v/6*((s^2*a+t^2*b)/4-s*t*c/2)
      = s*t*u*v*(a+b)/24 - u*v*c/12 := by
  rw [hs,ht]
  have h : s^2*t^2*u*v*c=u*v*c := by rw [hs,ht]; ring
  linarith

theorem four_orientations (p m u v c : ℝ) :
    -(p*u+p*v+m*u+m*v)*c/12 = -((p+m)/2*((u+v)/2))*c/3 := by ring

theorem parallel_count (x a b c d : ℝ) :
    x/6*(2*b+2*c+2*d) = x/3*((a+b+c+d)-a) := by ring

theorem combined_trace {ι : Type} [Fintype ι] (g j x : ι → ℝ) :
    ∑ i,(g i*((∑ k,j k)-j i)/3 - x i/3) =
      ((∑ i,g i)*(∑ k,j k)-∑ i,(g i*j i+x i))/3 := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pair_variance (v w q : ℝ) (h : w ≤ v/4) (hk : v-w ≤ q) :
    v ≤ (4/3)*q := by linarith

end UnifiedTheory.Audit.WilsonCriticalStressBounds

