/-
  Dimensions, determinant arithmetic and weighted recovery in the spacetime chart.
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
namespace UnifiedTheory.Audit.WilsonSpacetimeChartChecks
open Finset
open scoped RealInnerProductSpace


theorem count_tally : (41:ℕ)*6 = 246 ∧ 41*3-19 = 104 ∧
    (104:ℕ)*8-104 = 728 ∧ (204:ℕ)*3 = 612 := by decide

theorem nonzero_residue :
    (4997199793249085501076282702240551423555847233440325564255564464128 : ℕ) % 101 = 33
    := by decide

theorem degree_cost (h : ℝ) (hh : 0 < h) :
    h^832/h^104=h^728 := by
  apply (div_eq_iff (by positivity : h^104 ≠ 0)).mpr
  rw [← pow_add]

theorem coefficient_charges (h c x : ℝ) (hh : 0 < h)
    (h0 : c*h^832 ≤ x) :
    c*h^728 ≤ x/h^104 := by
  apply (le_div_iff₀ (by positivity : 0 < h^104)).mpr
  rw [mul_assoc, ← pow_add]
  exact h0

theorem good_coefficient (h c x : ℝ) (hh : 0 < h)
    (h0 : c*h^104 ≤ x) : c ≤ x/h^104 :=
  (le_div_iff₀ (by positivity : 0 < h^104)).mpr h0

theorem adjacency_bound (r w x b : ℝ)
    (h : x ≤ r*w) (hr : 0 ≤ r) (hw : w ≤ b) : x ≤ r*b :=
  le_trans h (mul_le_mul_of_nonneg_left hw hr)

theorem average_derivative {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i := sum_nonneg h

theorem parameter_reserve (m j : ℝ) (hm : 1 ≤ m) (hj : 0 ≤ j)
    (hu : j ≤ m) :
    3/2 ≤ 2-j/(2*m^2) ∧ 2-j/(2*m^2) ≤ 2 := by
  have hm' : 0 < m := by linarith
  have h : j/(2*m^2) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*m^2)).mpr
    nlinarith
  constructor
  · linarith
  · have hh : 0 ≤ j/(2*m^2) := by positivity
    linarith

theorem nonrelation (C x v : ℝ) (hv : v=0) (h : x^2 ≤ C*v) : x=0 := by
  rw [hv,mul_zero] at h
  nlinarith

end UnifiedTheory.Audit.WilsonSpacetimeChartChecks
