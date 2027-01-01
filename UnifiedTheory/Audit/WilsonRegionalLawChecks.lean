/-
  Finite domination, path inequalities and weak spectral arithmetic.
  No Wilson or continuum estimates are assumed as axioms here.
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
namespace UnifiedTheory.Audit.WilsonRegionalLawChecks
open Finset
open scoped RealInnerProductSpace

theorem copied_density (p q w C : ℝ) (hq : 0 < q) (hw : 0 ≤ w)
    (h : p ≤ C*q) : w*p/q ≤ C*w := by
  rw [div_le_iff₀ hq]
  nlinarith [mul_le_mul_of_nonneg_left h hw]

theorem retain_future {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℝ) (p : α → β → ℝ) (c : α → ℝ)
    (b : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (ha : ∀ i, a i ≤ c i) (hb : ∀ i j, b i j ≤ a i * p i j) :
    ∑ i, ∑ j, b i j ≤ ∑ i, ∑ j, c i * p i j := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (hb i j).trans (mul_le_mul_of_nonneg_right (ha i) (hp i j))

theorem summed_decisions {α β : Type*} [Fintype α] [Fintype β]
    (F : α → β → ℝ) (r : α → β) (C : ℝ)
    (hp : ∀ i j, 0 ≤ F i j) (h : ∑ i, ∑ j, F i j ≤ C) :
    ∑ i, F i (r i) ≤ C := by
  apply le_trans _ h
  refine sum_le_sum fun i _ => ?_
  exact single_le_sum (f := F i) (fun j _ => hp i j) (mem_univ (r i))

theorem path_length (f : ℕ → ℝ) (n : ℕ) :
    (f n - f 0)^2 ≤ (n:ℝ) * ∑ i ∈ range n, (f (i+1)-f i)^2 := by
  have h : (∑ i ∈ range n, (f (i+1)-f i))^2 ≤
      ((range n).card:ℝ) * ∑ i ∈ range n, (f (i+1)-f i)^2 :=
    sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => f (i+1)-f i)
  rw [sum_range_sub f,card_range] at h
  exact h

theorem edge_compare (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by nlinarith [sq_nonneg (x+y-2*z)]

theorem mean_path {α : Type*} [Fintype α]
    (f : α → ℕ → ℝ) (p : α → ℝ) (n : ℕ) (hp : ∀ i, 0 ≤ p i) :
    ∑ w, p w * (f w n - f w 0)^2 ≤
      (n:ℝ) * ∑ j ∈ range n, ∑ w, p w * (f w (j+1)-f w j)^2 := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun w _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (path_length (f w) n) (hp w))
  rw [← mul_sum]
  exact le_of_eq (mul_left_comm _ _ _)

theorem path_constant (e m v w loss : ℝ) (h : 2*e ≤ 48*v + 4*loss)
    (hv : v ≤ 3*w) (hw : w ≤ 4*m) :
    e ≤ 288*m + 2*loss := by linarith

theorem tolerated_growth :
    (10:ℝ)/200 + 16*31/10*200/1000000 < 1/2 := by norm_num

theorem covering_margin :
    (1:ℝ)/2 + 16/1000 < 5/8 ∧ 7/8 + 2/1000 < (1:ℝ) := by norm_num

theorem loss_total (a b c : ℝ) (hb : b ≤ a) (hc : c ≤ a) :
    4*a+8*b+8*c ≤ 20*a := by linarith

theorem one_heat_test {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) (h : ⟪x,y⟫ = ⟪x,z⟫) (hx : ‖x‖ ≤ 1) : ⟪x,y⟫ ≤ ‖z‖ := by
  rw [h]
  exact (real_inner_le_norm x z).trans
    (by simpa using mul_le_mul_of_nonneg_right hx (norm_nonneg z))

theorem two_rates (x y r : ℝ) :
    (x-r*y)-(y-r*x) = (1+r)*(x-y) ∧
    (x-r*y)+(y-r*x) = (1-r)*(x+y) := by
  constructor <;> ring

theorem obstruction (x g a : ℝ) (hx : 0 < x) (hg : x < g) (ha : 0 < a) :
    x^2*a < g*(x*a) := by
  nlinarith [mul_lt_mul_of_pos_right hg (mul_pos hx ha)]

end UnifiedTheory.Audit.WilsonRegionalLawChecks
