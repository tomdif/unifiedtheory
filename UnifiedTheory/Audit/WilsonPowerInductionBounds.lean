/-
  Color and inversion bookkeeping, longitudinal testing and marked constant bounds.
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
namespace UnifiedTheory.Audit.WilsonPowerInductionBounds
open Finset
open scoped RealInnerProductSpace

theorem odd_link_parity (k x c : ℕ) (h : k = x+2*c) : k%2 = x%2 := by omega

theorem color_forbidden (x y z : ℝ) (h : (x,y,z) = (x,-y,-z))
    (k : (x,y,z) = (-x,y,-z)) : x=0 ∧ y=0 ∧ z=0 := by
  simp only [Prod.mk.injEq] at h k
  exact ⟨by linarith, by linarith, by linarith⟩

theorem price_two (x c : ℕ) (h : x+2*c=2) : (x=2 ∧ c=0) ∨ (x=0 ∧ c=1) := by omega

theorem quadratic_force (x c : ℕ) (h : x+2*c=3) :
    (x=3 ∧ c=0) ∨ (x=1 ∧ c=1) := by omega

theorem scale_count (k needs : ℕ) (h : 2 ≤ k) (hn : needs ≤ 4) :
    k + (needs-k) ≥ needs ∧ needs-k ≤ 2 := by omega

theorem gain_one (c d u r : ℝ) (hu : 0 < u) (hr : 0 < r) :
    (u/r)^2*c*(u/r)*d/u^3 = c*d/r^3 := by field_simp

theorem gain_two (c u r : ℝ) (hu : 0 < u) (hr : 0 < r) :
    (u/r)^3*c*(u/r)/u^4 = c/r^4 := by field_simp

theorem m_column (u : ℝ) (hu : 0 < u) : (1/u^2)*(u*(1/u^4))=1/u^5 := by field_simp

theorem longitudinal_mass (a p e z r : ℝ) (hr : 0 < r) (hp : 1 ≤ p*r^3)
    (h : |a| *p ≤ e+z) (h₀ : (e+z)*r^5 ≤ 1) :
    |a| *r^2 ≤ 1 := by
  calc
    |a| *r^2 ≤ |a| *r^2 * (p*r^3) := le_mul_of_one_le_right (by positivity) hp
    _ = |a| *p*r^5 := by ring
    _ ≤ (e+z)*r^5 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := h₀

theorem scalar_price (a c r M : ℝ) (ha : |a| *r^2 ≤ M) (hc : c^2*r^2 ≤ 1) :
    |a*c^2/2| *r^4 ≤ M/2 := by
  have h : |a| *r^2*(c^2*r^2) ≤ |a| *r^2 :=
    mul_le_of_le_one_right (by positivity) hc
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg c),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h,ha]

end UnifiedTheory.Audit.WilsonPowerInductionBounds

