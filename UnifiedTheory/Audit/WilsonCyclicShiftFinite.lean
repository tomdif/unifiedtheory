/-
  Algebraic part of the equal-volume pressure argument and iteration.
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
namespace UnifiedTheory.Audit.WilsonCyclicShiftFinite
open Finset
open scoped RealInnerProductSpace


theorem step_det (q : ℤ) : q*0-1*(-1)=1 := by ring

theorem exchange (T X Y v q : ℤ) (h : q*v=X) :
    (q*T, q*v-X, q*Y) = (q*T,0,q*Y) := by rw [h, sub_self]

theorem nested_shifts (q u : ℤ) :
    q*(q^3*u) = q^4*u ∧ q*(q^2*u)=q^3*u ∧ q*(q*u)=q^2*u := by
  constructor
  · ring
  constructor <;> ring

theorem preserved_volume (q t : ℝ) :
    t*(q^4*t)^3=(q^3*t)^4 := by ring

theorem three_drops (a b c d loss : ℝ)
    (h1 : a-loss ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    a ≤ d+loss := by linarith

theorem short_trace (a c x h loss : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hh : h+a*c ≤ x+loss) : h ≤ x+loss := by
  linarith [mul_nonneg ha hc]

theorem three_periods (c x y f a : ℝ)
    (h1 : x ≤ a*f) (h2 : y-x ≤ a*f) (h3 : c-y ≤ a*f) :
    c ≤ 3*a*f := by linarith

theorem growth (c x y f a loss b : ℝ)
    (ha : 0 ≤ a) (hc : c ≤ 3*a*f) (hy : y ≤ x+15*c)
    (hf : f ≤ b+loss) (hb : 1+x ≤ b) :
    1+y ≤ (1+45*a)*b+45*a*loss := by
  nlinarith [mul_le_mul_of_nonneg_left hf ha]

theorem new_max (a b y loss : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ loss)
    (h : 1+y ≤ (1+45*a)*b+45*a*loss) :
    max b (1+y) ≤ (1+45*a)*b+45*a*loss := by
  apply max_le _ h
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hl]

theorem iterated (b l r a x c : ℝ) (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hl : 0 ≤ l) (h : c ≤ (1+45*a)*b+45*a*l) (hb : b ≤ r*x) :
    c ≤ (1+45*a)*r*(x+45*a*l) := by
  have h' : 1 ≤ (1+45*a)*r := by nlinarith
  have hi := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+45*a by linarith)
  have hj := mul_le_mul_of_nonneg_right h' (show 0 ≤ 45*a*l by positivity)
  linarith

theorem chord_increment (x y z b l : ℝ)
    (hc : 3*y ≤ 2*x+b) (hl : b ≤ z+l) :
    2*(y-x) ≤ z-y+l := by linarith

theorem increment_iterate (d e l r b : ℝ)
    (h : 2*d ≤ e+l) (hr : e ≤ r+b) :
    d ≤ l/2+r/2+b/2 := by linarith

theorem increment_series (d L : ℕ → ℝ) (hd : ∀ i, 2*d i ≤ d (i+1)+L i)
    (j n : ℕ) :
    d j ≤ (1/2:ℝ)^n*d (j+n)+
              ∑ i ∈ range n, (1/2:ℝ)^(i+1)*L (j+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_succ j n, pow_succ]
    simp only [Nat.succ_eq_add_one]
    have aux := mul_le_mul_of_nonneg_left (hd (j+n))
       (show 0 ≤ (1/2:ℝ)^n by positivity)
    linarith

theorem schedule_ceil (j q : ℝ) (hj : j^3 ≤ q^4) :
    j^3 ≤ q^4 ∧ j^3 ≤ (q^2)^2 := by
  exact ⟨hj, by nlinarith⟩

theorem scale_error (j q : ℝ) (hj : 0 < j) (hq : 0 < q) (h : j^3 ≤ q^4) :
    j/q^4 ≤ 1/j^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem clear_error (ε p e f : ℝ) (hp : 0 ≤ p)
    (he : p ≤ e) (hε : 4*ε ≤ p) (hf : e-2*ε ≤ f) : p/2 ≤ f ∧ 0 ≤ f := by
  constructor <;> linarith

theorem error_between (x a b : ℝ) (ha : a ≤ x) (hb : b ≤ 1-x) :
    a+b ≤ 1 := by linarith

end UnifiedTheory.Audit.WilsonCyclicShiftFinite

