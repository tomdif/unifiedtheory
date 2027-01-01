/-
  Finite quadratic estimates, midpoint defect and compensation.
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
namespace UnifiedTheory.Audit.WilsonChartRowBounds
open Finset
open scoped RealInnerProductSpace


theorem moment_bound (z a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : z^2 ≤ a*z+b^2) : z ≤ a+b := by
  by_contra! hn
  have hq : 0 < (z-a-b)*(z+b) := mul_pos (by linarith) (by linarith)
  nlinarith only [hq, h, mul_nonneg ha hb]

theorem symmetric_cost (w x c : ℝ) (hc : 0 ≤ c) :
    2*c*|w*x| ≤ c*w^2+c*x^2 := by
  rw [abs_mul]
  nlinarith only [mul_nonneg hc (sq_nonneg (|w|-|x|)),
    congrArg (fun t : ℝ => c*t) (sq_abs w),
    congrArg (fun t : ℝ => c*t) (sq_abs x)]

theorem line_budget (q L : ℝ) (h : L ≤ q^6) :
    q^2*L ≤ q^8 ∧ L^2 ≤ q^12 ∨ L < 0 := by
  by_cases hh : L < 0
  · exact Or.inr hh
  have hu := mul_le_mul_of_nonneg_left h (sq_nonneg q)
  have hv := mul_self_le_mul_self (le_of_not_gt hh) h
  left
  constructor <;> nlinarith only [hu,hv]

theorem midpoint_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    1-‖(1/2:ℝ) • (x+y)‖^2 = ‖x-y‖^2/4 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_sub_sq_real,hx,hy]
  ring

theorem rotation_trace (x y z t : ℝ) (h : x^2+y^2+z^2+t^2=1) :
    ((x^2+y^2-z^2-t^2)+(x^2+z^2-y^2-t^2)+(x^2+t^2-y^2-z^2))/3
        = 1-4/3*(y^2+z^2+t^2) := by linarith

theorem attenuation_formula (r a : ℝ) (hr : 0 < r) :
    1-2*((1/(2*r^2)-1+a)/(1/(2*r^2))^2)=1-4*r^2+8*r^4*(1-a) := by
  field_simp
  ring

theorem product_telescope {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |(∏ i ∈ s, a i)-(∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i-b i| := by
  classical
  have hu (t : Finset ι) : |∏ i ∈ t, a i| ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi,abs_mul]
      exact mul_le_one₀ (ha i) (abs_nonneg _) ih
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    set u := ∏ j ∈ s, a j
    set v := ∏ j ∈ s, b j
    rw [show a i*u-b i*v=(a i-b i)*u+b i*(u-v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hu s))
      ((mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans ih)

theorem noise_replacement (a c w e : ℝ) (hc : 0 < c)
    (hw : |w| ≤ 1) (hv : |a-c| ≤ e) :
    |w*(a/c-1)| ≤ e/c := by
  rw [abs_mul,div_sub_one (ne_of_gt hc),abs_div,abs_of_pos hc]
  exact (mul_le_of_le_one_left (by positivity) hw).trans
    (div_le_div_of_nonneg_right hv hc.le)

end UnifiedTheory.Audit.WilsonChartRowBounds

