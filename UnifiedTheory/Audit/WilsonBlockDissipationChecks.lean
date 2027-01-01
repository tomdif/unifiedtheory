/-
  Scalar inequalities for compactness, variance transfer and projection dissipation.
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
namespace UnifiedTheory.Audit.WilsonBlockDissipationChecks
open Finset
open scoped RealInnerProductSpace


theorem finite_gram (x y z : ℝ) :
   x-2*y+z=(x-y)+(z-y) := by ring

theorem coefficient_limit (v r z : ℝ) (he : r ≤ v)
    (hz : z ≤ 1) :
    z*v ≤ z*r+v-r := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr he)]

theorem weak_dissipation (g v e n r : ℝ)
    (hg : 0 < g) (he : 0 ≤ e)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hc : e^2 ≤ v*n)
    (h : g*v ≤ e+r) : g*e-g*r ≤ n := by
  by_cases hh : e+r=0
  · have h' : e=r := by linarith
    rw [h',sub_self]
    exact hn
  have hpos : 0 < e+r := lt_of_le_of_ne (add_nonneg he hr) (Ne.symm hh)
  apply le_of_mul_le_mul_right _ hpos
  have h₁ : g*e^2 ≤ g*(v*n) := mul_le_mul_of_nonneg_left hc hg.le
  have h₂ : g*v*n ≤ (e+r)*n := mul_le_mul_of_nonneg_right h hn
  nlinarith [mul_nonneg hg.le (sq_nonneg r)]

theorem missed_cost (v c z : ℝ) (hv : 0 < v)
    (h : v^2 ≤ z*v+c*0) : v ≤ z := by
  nlinarith

theorem variance_log (x y : ℝ) : x*y ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x-y)]

theorem bounded_cov (x y u : ℝ) (hx : 0 ≤ x) (h : y ≤ u) :
    x*y ≤ x*u := mul_le_mul_of_nonneg_left h hx

theorem gap_disjoint (x y s : ℝ) (hx : s ≤ x) (hy : s ≤ y) :
    2*s ≤ x+y := by linarith

theorem tensor_term (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
    1-x ≤ 1-x*y := by nlinarith

theorem regular_split (v w e : ℝ)
    (h : v ≤ w) (he' : e ≤ 1) : e*v ≤ w ∨ v < 0 := by
  by_cases hv : 0 ≤ v
  · left
    nlinarith
  · exact Or.inr (lt_of_not_ge hv)

theorem power_convex (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]

theorem shell_low (x y : ℝ) :
    x^2+(x-y)^2 ≥ y^2/2 := by nlinarith [sq_nonneg (2*x-y)]

theorem hermite_step (a b : ℝ) :
    (a+b)^2-a^2-b^2=2*a*b := by ring


theorem rate_generators (k : ℕ) :
    (∃ (a b : ℕ), 3*a+4*b=k) ↔ k=0 ∨ k=3 ∨ k=4 ∨ 6≤k := by
  constructor
  · rintro ⟨a,b,h⟩
    have ha : a=0 ∨ a=1 ∨ 2≤a := by omega
    have hb : b=0 ∨ b=1 ∨ 2≤b := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> omega
  · intro h
    by_cases hk : k < 6
    · rcases h with h | h | h | h
      · exact ⟨0,0,by omega⟩
      · exact ⟨1,0,by omega⟩
      · exact ⟨0,1,by omega⟩
      · omega
    have hh : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases hh with ha | ha | ha
    · exact ⟨k/3,0,by omega⟩
    · exact ⟨(k-4)/3,1,by omega⟩
    · exact ⟨(k-8)/3,2,by omega⟩

theorem rate_sum {ι : Type} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i=0 ∨ f i=3 ∨ f i=4 ∨ 6≤f i) :
    (∃ (a b : ℕ), 3*a+4*b=∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,hab⟩ := (rate_generators (f i)).2 (h i (mem_insert_self i s))
    obtain ⟨c,d,hcd⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi]
    exact ⟨a+c,b+d,by omega⟩

theorem heat_absorption (v u g z r : ℝ) (hv : 0 < v)
    (hu : 0 ≤ u) (h : v^2 ≤ u*(v+g*z)) (h' : g*z ≤ r*v) :
    v ≤ u*(1+r) := by
  apply le_of_mul_le_mul_right _ hv
  nlinarith [mul_le_mul_of_nonneg_left h' hu]

end UnifiedTheory.Audit.WilsonBlockDissipationChecks
