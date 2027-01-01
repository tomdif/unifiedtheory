/-
  Order trees for the quantitative flow and the linear vertex count.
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
namespace UnifiedTheory.Audit.WilsonOrderTreeBounds
open Finset
open scoped RealInnerProductSpace

/-- An order budget, a nonnegative secondary weight, and the total size. -/
inductive Budget : ℕ → ℕ → ℕ → Prop
  | bare {d w : ℕ} (hd : 0 < d) : Budget d w 1
  | single {d w v a : ℕ} (h : v < w) (child : Budget d v a) : Budget d w (a+1)
  | split {d f u v a b : ℕ} (x : Budget d u a) (y : Budget f v b) :
      Budget (d+f) (u+v) (a+b+1)

theorem size_bound {d w a : ℕ} (tree : Budget d w a) : a+1 ≤ 2*d+w := by
  induction tree with
  | bare h => omega
  | single h _ ih => omega
  | split _ _ ih ik => omega

theorem order_linear {d w a k : ℕ} (tree : Budget d w a)
    (hd : 0 < d) (hk : 0 < k) (hw : w ≤ 2*(d+1-k)+3) :
    a ≤ 4*d+2 ∧ a ≤ 6*d := by
  have := size_bound tree
  omega

theorem contraction_rank (d k e : ℕ) (h : k+2 ≤ d+1) :
    2*(d+1-(k+2))+3*e < 2*(d+1-k)+3*e := by omega

theorem gauge_rank (d : ℕ) (hd : 2 ≤ d) :
    2*(d+1-3) < 2*(d+1-1) := by omega

theorem price_rank (d : ℕ) (hd : 1 ≤ d) :
    2*(d+1-1) < 2*(d+1-2)+3 := by omega

theorem product_rank (d f l m k p q : ℕ)
    (hl : l ≤ d+1) (hm : m ≤ f+1) (hk : l+m=k+1) :
    (2*(d+1-l)+3*p)+(2*(f+1-m)+3*q)=
      2*(d+f+1-k)+3*(p+q) := by omega

theorem product_radius (d f a c : ℕ) (hd : c ≤ a*d) (hf : c ≤ a*f) :
    (a*d-c)+c+(a*f-c) = a*(d+f)-c := by
  rw [mul_add]
  omega

theorem exponent_allowance (d a : ℕ) (ha : a ≤ 6*d) : 32*a ≤ 256*d := by omega

theorem single_mark_chain (n k h p z : ℕ) (hp : p ≤ n)
    (hh : 2*h ≤ 2*n+2*k) (hz : z ≤ p+1) :
    h+p+1 ≤ 2*n+k+1 ∧ z ≤ n+1 := by omega

theorem mark_log_budget (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) :
    256*(n-i)+600*i+24*n+(n+1) ≤ 626*n := by omega

end UnifiedTheory.Audit.WilsonOrderTreeBounds

