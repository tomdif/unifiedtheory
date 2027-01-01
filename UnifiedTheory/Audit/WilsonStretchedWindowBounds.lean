/-
  Numerical exponents for growing orders and stretched windows.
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
namespace UnifiedTheory.Audit.WilsonStretchedWindowBounds
open Finset
open scoped RealInnerProductSpace

theorem joining_margin :
    let d : ℝ := 1/100000
    let x : ℝ := 1/128
    10*x+18*d+x/2 < 11*x ∧ 23*x/2+2*d < 12*x ∧ 12*x < 1/10 := by norm_num

theorem tail_margin :
    let d : ℝ := 1/100000
    let x : ℝ := 1/128
    x/6 > 3*d ∧ 6*d < x/4 ∧ 23*x/2-3*(5*x-x) < 0 ∧ -1+24*x < 0 := by norm_num

theorem substitution_cost (m : ℝ) (h : 0 ≤ m) :
    (5/100000)*400*(m+1)-m+(2*m+4)/10 ≤ -3*m/4+1/2 := by linarith

theorem simple_cost (m : ℝ) (h : 1 ≤ m) :
    (5/100000)*400*(m+1)-m+(2*m)/10 ≤ -7*m/10 := by linarith

theorem price_cost (m : ℝ) (h : 1 ≤ m) :
    (5/100000)*400*(m+1)-m+(m+2)/10 ≤ -3*m/5 := by linarith

theorem series_cost (m : ℝ) (h : 1 ≤ m) :
    (5/100000)*300*(m+1)-m ≤ -9*m/10 ∧
    (5/100000)*1024*m-m ≤ -9*m/10 := by constructor <;> linarith

theorem long_product_cost (m k : ℝ) (h : 0 ≤ m) (hk : 2 ≤ k) :
    (5/100000)*1400*(m+k+1)-m+(2*m+2*k+2)/10 ≤ -7*m/10+k := by linarith

theorem contact_margin : 2*(1-(5:ℝ)/4) < -1/3 := by norm_num

theorem centering_margin (j k : ℕ) (h : j < k) : 4*k+1 ≤ 4*j+5*(k-j) := by omega

theorem separation_count (n i k : ℕ) (hi : i ≤ n) :
    256*(n-i)+600*i+24*n+(n+1)+4*k ≤ 626*n+1+4*k := by omega

end UnifiedTheory.Audit.WilsonStretchedWindowBounds

