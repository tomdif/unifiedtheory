/-
  Scalar implications for the boundary, resampling, and spatial profile estimates.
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
namespace UnifiedTheory.Audit.WilsonShellResamplingBounds
open Finset
open scoped RealInnerProductSpace


theorem exact_defect (x : ℝ) (hx : 0 ≤ x) :
    x^2 - 3*x + 4*x/(1+x) =
      (x-2*x/(1+x))^2 + x*(1-2*x/(1+x))^2 := by
  field_simp
  ring

theorem mixed_bound (X D W E N H : ℝ)
    (hx : X+N ≤ W+H+E) (hr : 0 ≤ X-3*W+4*D) :
    N ≤ H+2*(2*D-W)+E := by linarith

theorem polarization (X U Y t a b c eps : ℝ)
    (ht : 0 < t) (hu : 0 ≤ U) (hx : a-eps ≤ X)
    (hp : X+2*t*Y+t^2*U ≤ a+2*t*b+t^2*c+eps)
    (hm : X-2*t*Y+t^2*U ≤ a-2*t*b+t^2*c+eps) :
    |Y-b| ≤ t*c/2+eps/t := by
  have h := mul_nonneg (sq_nonneg t) hu
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    rw [mul_neg, mul_add, mul_div_cancel₀ _ ht.ne']
    linarith
  · apply le_of_mul_le_mul_left _ ht
    rw [mul_add, mul_div_cancel₀ _ ht.ne']
    linarith

theorem shell_cost (a b c d s : ℝ) (hs : 0 < s) :
    (a-c)^2 + s*(b-d/s)^2 =
      a^2+s*b^2-2*(a*c+b*d)+c^2+d^2/s := by
  field_simp
  ring

theorem shell_coefficient (x : ℝ) :
    2*3*x - (3/2)*x - (12/8)*x = 3*x := by
  linarith

theorem dual_square (h u a : ℝ) :
    (h-u)^2-2*h*a+a^2+2*u*a = (h-u-a)^2 := by ring

theorem link_square (h u v c : ℝ) (hc : 0 < c) :
    c*u^2-2*v*u*h+v^2/c*h^2 = c*(u-v/c*h)^2 := by
  field_simp
  ring

theorem profile_conclusion (D P E M H K c Z err : ℝ)
    (he : 0 ≤ E) (hm : 0 < M)
    (hl : P*E-M*H ≤ D) (hu : D+Z ≤ K/4*E+err) (hc : c*M ≤ P-K/4) :
    c*E+(Z-err)/M ≤ H := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_right hc he]

theorem trace_cost (x l a : ℝ) (hl : 0 < l) (ha : 0 < a) :
    x/4 - a*x^2/(8*l) ≤ l/(8*a) := by
  field_simp
  nlinarith [sq_nonneg (l-a*x)]

theorem linear_absorption (u t p : ℝ) (hp : 0 < p) :
    t*u/p-u^2/p ≤ t^2/(4*p) := by
  field_simp
  nlinarith [sq_nonneg (t-2*u)]

theorem sphere_moments :
    (1-(4:ℝ)*3/24 = 1/2) ∧
    (1-2*(4:ℝ)*3/24+(4*105+12*9)/1920 = 11/40) := by
  norm_num

theorem cutoff_cost :
    let l : ℝ := 1/64
    let v : ℝ := 11/40
    1/2+1+11/10+(1+2*l)^3*(v/(12*l)+1/4+4*l/5+2*v*l/(5*(8*l^2))) =
       71584969/13107200 := by
  norm_num

theorem gain_fraction :
    let b : ℝ := 1/88
    let H : ℝ := 71584969/13107200
    24*(b/8-H*b^2) = 217782693/12687769600 ∧
       1716/100000 < 24*(b/8-H*b^2) := by
  norm_num

theorem witness_norm :
    (1:ℝ)/8+1/88+3*(1+2*(1/64))^4*(1/88)^2 < 14/100 := by
  norm_num

theorem fixed_rate (I M P K : ℝ) (hm : 0 < M)
    (hm' : M ≤ (14/100)*I) (hp : 2*I*(1+1716/100000) ≤ 4*P)
    (hk : K ≤ 2*I*(1+17/1000)) :
    1/2000 < (4*P-K)/(4*M) := by
  rw [lt_div_iff₀ (by positivity : 0 < 4*M)]
  linarith

theorem vector_dual (x u e a c b : ℝ) (hc : 0 < c) (h : u*a = e*b) :
    6*(x-u)^2 + c*e^2 - (2*x*a - a^2/6 - b^2/c) =
      6*(x-u-a/6)^2 + c*(e-b/c)^2 := by
  field_simp
  nlinarith [show u*a*c=e*b*c from congrArg (fun z : ℝ => z*c) h]

theorem maxwell_bare (K F P : ℝ) (hw : (4:ℝ)*F/6 ≤ K/6)
    (hs : P < F) : 4*P < K := by linarith

theorem two_scales : ((3:ℝ)^2/8 < 3^2/6) := by norm_num

theorem slice_product (b s : ℝ) :
    (2*b-s)^3*(4*b^2+6*b*s+s^2)/30 =
       16*b^5/15-4*b^3*s^2/3+2*b^2*s^3/3-s^5/30 := by ring

theorem slice_lower (b s : ℝ) (hs : 0 ≤ s) :
    4*b^3*s^2/3-2*b^2*s^3/3 ≤
       16*b^5/15-(2*b-s)^3*(4*b^2+6*b*s+s^2)/30 := by
  rw [slice_product]
  linarith [show 0 ≤ s^5 by positivity]

theorem slice_long (b s : ℝ) (hs : 2*b ≤ s) :
    4*b^3*s^2/3 - 2*b^2*s^3/3 ≤ 0 := by
  have h := mul_nonneg (sq_nonneg (b*s)) (sub_nonneg.mpr hs)
  linarith

theorem overlap_ratio (p : ℝ) (hp : 31/10 < p) :
    31/100 < 1-32/(15*p) := by
  have h : 0 < 15*p := by linarith
  rw [lt_sub_comm, div_lt_iff₀ h]
  linarith

theorem mixed_cancellation (W D N K V U e : ℝ)
    (hl : 3*W-4*D+3/10*N ≤ U)
    (hu : D+V-3/40*N ≤ K/4+e) :
    3*W-K+4*V-4*e ≤ U := by linarith

end UnifiedTheory.Audit.WilsonShellResamplingBounds
