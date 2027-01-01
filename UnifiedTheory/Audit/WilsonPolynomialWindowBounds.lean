/-
  Chart, product and positive spectral inequalities on the polynomial window.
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
namespace UnifiedTheory.Audit.WilsonPolynomialWindowBounds
open Finset
open scoped RealInnerProductSpace

theorem chart_powers :
    let x : ℝ := 1/256
    10*x+x/4 < 11*x ∧ 12*x < (1/10)/2 ∧ 11*x-12*x < 0 ∧ -1+24*x < 0 := by
  norm_num

theorem chart_advance (k a : ℝ) (ha : a ≤ k) :
    a+5/256 < k+1 ∧ a+1/256 > a := by constructor <;> linarith

theorem terminal_loss (k d : ℝ) (hk : 1 ≤ k) (h : d = 6*(k+2)) :
    d > 3*(k+1)+1 := by linarith

theorem propagation (a b k : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hk : 0 ≤ k) (h : 0 ≤ b) : k*a^2*b ≤ k*a*b := by
  have hu : a^2 ≤ a := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hk) h

theorem product_precision (k j p : ℝ) (hk : 1 ≤ k) (hj : 0 ≤ j) (hp : 2 ≤ p) :
    (8*p+20)*(k+j+3) > 4*p*k+2*j+2 := by nlinarith

theorem product_length (k j : ℝ) : 2*(k-(k+j+2)) < -2*j-2 := by linarith

theorem scalar_atom (a c u : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a+c ≤ u) : 0 ≤ a ∧ a ≤ u := by exact ⟨ha,by linarith⟩

theorem laplace_two_times {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (q : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hu : ∀ i ∈ s, x i ≤ q) :
    ∑ i ∈ s, p i * (x i)^2 ≤ q * ∑ i ∈ s, p i * x i := by
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hb := mul_le_mul_of_nonneg_right (hu i hi) (mul_nonneg (hp i hi) (hx i hi))
  linarith only [hb]

theorem marginal_normalization :
    (3:ℝ)/512*4*(1/3-2/5+1/7)*5040 = 9 := by norm_num

theorem tail_tightness {ι : Type*} (s : Finset ι) (p h : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hh : ∀ i ∈ s, h i ≤ 1/2) :
    ∑ i ∈ s, p i ≤ 2 * ∑ i ∈ s, p i * (1-h i) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by nlinarith [hp i hi,hh i hi]

end UnifiedTheory.Audit.WilsonPolynomialWindowBounds

