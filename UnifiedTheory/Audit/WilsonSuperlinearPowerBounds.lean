/-
  Exact margins for the transfer, cross terms, inverse curl and chart reuse.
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
namespace UnifiedTheory.Audit.WilsonSuperlinearPowerBounds
open Finset
open scoped RealInnerProductSpace


theorem transfer (s L t m : ℝ)
    (hs : s=99/100) (hl : L ≤ 51/50) (ht : t= -(2/5)) (hm : m=1/20) :
    -1+L-s/2 < t ∧ t+m < -(1/10) ∧ t/2 < -(1/10) ∧
    2*(L-s)-1/10 < -(3/100) ∧ -4+3*L < 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem wall_residual (s L t m : ℝ)
    (hs : s=99/100) (hl : L ≤ 51/50) (ht : t= -(2/5)) (hm : m=1/20) :
    -1+m+L-s < -(91/100) ∧ -2+L < -(91/100) ∧
    m+L-2*s ≤ -(91/100) ∧ -1+t < -(91/100) := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem far_split (s L m a h : ℝ)
    (hs : s=99/100) (hl : L ≤ 51/50) (hm : m=1/20)
    (ha : a=2/5) (hh : h=9/40) :
    -1+m+h-a < -(107/100) ∧ -1+2*m+L-s-h < -(107/100) := by
  constructor <;> linarith

theorem weighted_remainder (s L m r : ℝ) (hs : s=99/100) (hl : L ≤ 51/50)
    (hm : m=1/20) (hr : 4/5 ≤ r) :
    2*m+L-r-2*s ≤ -(83/50) ∧ m-2+L-r < -(107/100) ∧
    (m-1+L-3*r)/2 ≤ -(233/200) ∧ (m-3*r)/2 ≤ -(233/200) := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem leading_derivative (m r d : ℝ) (hm : m=1/20)
    (hr : 4/5 ≤ r) (hd : d=1/8) :
    -1+4*d+m-r < -(107/100) ∧ -1-d < -(107/100) := by
  constructor <;> linarith

theorem inverse_curl (L t r m : ℝ)
    (hl : L ≤ 51/50) (ht : t ≤ 4/5) (hr : 4/5 ≤ r) (hm : m=1/20) :
    -1+m+t ≤ -(3/20) ∧ -1+2*L-107/100 ≤ -(3/100) ∧
    -2+2*t ≤ -(2/5) ∧ -2+2*L+m-r ≤ -(71/100) ∧
    -3+2*L ≤ -(24/25) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem reassemble (s L d e : ℝ) (hd : 0 < d)
    (hs : s=51/50) (hl : L ≤ 38/25-d) (he : e=d/10) :
    2*(L-s)-1+e < -d ∧ L-s+e-s < 0 := by
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonSuperlinearPowerBounds

