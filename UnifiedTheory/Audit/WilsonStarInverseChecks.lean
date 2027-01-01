/-
  Octahedral subgraph excess and deterministic compressed counting inequalities.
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
namespace UnifiedTheory.Audit.WilsonStarInverseChecks
open Finset
open scoped RealInnerProductSpace


/-- A component with at least three vertices in the tripartite graph. -/
theorem component_excess :
    ∀ a b c : Fin 3, 3 ≤ a.val+b.val+c.val →
      a.val*b.val+a.val*c.val+b.val*c.val+3 ≤ 3*(a.val+b.val+c.val-1) := by
  decide

theorem pair_excess :
    ∀ a b c : Fin 3, 2 = a.val+b.val+c.val →
      a.val*b.val+a.val*c.val+b.val*c.val+2 ≤ 3*(a.val+b.val+c.val-1) := by
  decide

theorem split_components (r s a b : ℕ) (ha : a+2 ≤ 3*r) (hb : b+2 ≤ 3*s) :
    a+b+4 ≤ 3*(r+s) := by omega

theorem dyadic_count (rank edges : ℕ → ℕ) (mult : ℕ → ℕ)
    (h : ∀ i, edges i + (2+mult i) ≤ 3*rank i) (n : ℕ) :
    (∑ i ∈ range n, edges i)+2*n+(∑ i ∈ range n, mult i) ≤
      3*(∑ i ∈ range n, rank i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have hh := h n
    omega

theorem two_vertex_budget (a b x : ℝ)  (h : a^2+b^2 ≤ 2*x) :
    a^2 ≤ 2*x ∧ b^2 ≤ 2*x := by
  constructor <;> nlinarith

theorem weak_overlap (m t u v : ℝ) (ht : 0 < t)
    (hm : m ≤ t) (hu : 2*t*u ≤ m) (hv : u+v=1) : 1 ≤ 2*v := by
  by_contra! h
  nlinarith

theorem count_small {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ 2*v i) :
    (s.card : ℝ) ≤ 2*∑ i ∈ s, v i := by
  have hh := sum_le_sum h
  rw [← mul_sum] at hh
  simpa using hh

theorem complete_square (x w b : ℝ) (hb : 0 < b) :
    2*w*x-b*x^2 ≤ w^2/b := by
  apply (le_div_iff₀ hb).mpr
  nlinarith [sq_nonneg (w-b*x)]

theorem variational_inverse {ι : Type*} (s : Finset ι) (x w b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) :
    ∑ i ∈ s, (2*w i*x i-b i*(x i)^2) ≤ ∑ i ∈ s, (w i)^2/b i :=
  sum_le_sum fun i hi => complete_square _ _ _ (hb i hi)

theorem inverse_trace_cost {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (C : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, b i ≤ C) :
    ∑ i ∈ s, a i*b i ≤ (∑ i ∈ s, a i)*C := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (ha i hi)

theorem pivot_contribution (r c d e : ℝ) 
    (h : 1 ≤ r+c+d+e) (hc : c ≤ 1/6) (hd : d ≤ 1/6) (he : e ≤ 1/6) :
    1/2 ≤ r := by linarith

end UnifiedTheory.Audit.WilsonStarInverseChecks
