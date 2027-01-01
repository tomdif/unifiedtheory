/-
Numerical steps for WILSON_SPIN_BUNDLES.md. Characters, the selection of a
tree, the Haar integrals and the rational graph search are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSpinBundles

/-- N distinct elements of a common step-two progression need this much room. -/
theorem fusion_length {x y z D N lo hi : ℤ}
    (a : D-z+1 ≤ lo) (b : hi ≤ x+y-1) (c : lo+2*(N-1) ≤ hi) :
    D+2*N ≤ x+y+z := by omega

theorem short_interval {x y N lo hi : ℤ}
    (a : y-x+1 ≤ lo) (b : hi ≤ x+y-1) (c : lo+2*(N-1) ≤ hi) :
    N ≤ x := by omega

/-- Sorted dimensions x ≤ y ≤ z. -/
theorem multiplicity {x y z D N : ℝ} (hn : 1 ≤ N)
    (nx : N ≤ x) (xy : x ≤ y) (yz : y ≤ z) (hd : D+2*N ≤ x+y+z) :
    D*N ≤ x*(y+z-1) := by
  have nn : 0 ≤ N := by linarith
  have a : 0 ≤ x-N := by linarith
  have b : 0 ≤ y+z-2*N := by linarith
  have c : 0 ≤ x := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hd nn, mul_nonneg a b,
    mul_le_mul_of_nonneg_left hn c]

theorem two_large {y z : ℝ} (hy : 2 ≤ y) (hz : 2 ≤ z) :
    4*(y+z-1) ≤ 3*y*z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]

theorem three_large {y z : ℝ} (hy : 3 ≤ y) (hz : 3 ≤ z) :
    9*(y+z-1) ≤ 5*y*z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)]

theorem triple_cost {x y z D N : ℝ} (hy : 2 ≤ y) (hn : 1 ≤ N)
    (nx : N ≤ x) (xy : x ≤ y) (yz : y ≤ z) (hd : D+2*N ≤ x+y+z) :
    4*D*N ≤ 3*x*y*z := by
  have h := mul_le_mul_of_nonneg_left (two_large hy (hy.trans yz))
    (show 0 ≤ x by linarith)
  linarith only [h, multiplicity hn nx xy yz hd]

theorem at_least_two_high {x y z D N : ℝ} (hy : 3 ≤ y) (hn : 1 ≤ N)
    (nx : N ≤ x) (xy : x ≤ y) (yz : y ≤ z) (hd : D+2*N ≤ x+y+z) :
    16*D*N ≤ 9*x*y*z := by
  have hx : 0 ≤ x := by linarith
  have h := mul_le_mul_of_nonneg_left (three_large hy (hy.trans yz)) hx
  have h0 : 0 ≤ x*y*z := by
    have h1 : 0 ≤ y := by linarith
    have h2 : 0 ≤ z := by linarith
    positivity
  linarith only [h, multiplicity hn nx xy yz hd, h0]

/-- Two additional fundamental labels and two factors b and l. -/
theorem singleton_channel {b D : ℝ} (hb : 2 ≤ b) (hd : D ≤ b+2) :
    16*D ≤ 9*(4*b) := by linarith

theorem singleton_center {b : ℝ} (hb : 2 ≤ b) :
    16*(2*b) ≤ 9*(4*b) := by linarith

theorem top_exit {b l D : ℝ} (hb : 2 ≤ b) (hl : 2 ≤ l) (hd : D ≤ b+l+1) :
    16*D ≤ 9*(4*b*l) := by
  linarith [two_large hb hl]

theorem boundary_exit {b l D N : ℝ} (hb : 2 ≤ b) (hl : 2 ≤ l)
    (hd : D ≤ b+l-1) (h0 : 0 ≤ D) (hm : N ≤ 3) :
    16*D*N ≤ 9*(4*b*l) := by
  linarith only [mul_le_mul_of_nonneg_left hm h0, two_large hb hl, hd]

theorem interior_exit {b l D : ℝ} (hb : 3 ≤ b) (hl : 3 ≤ l)
    (hd : D ≤ b+l-3) : 16*D*4 ≤ 9*(4*b*l) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl)]

theorem fundamental_other {D l : ℝ} (hl : 2 ≤ l) (hd : D ≤ l+1) :
    4*D ≤ 3*(2*l) := by linarith

theorem fundamental_cuts {ι : Type*} (s : Finset ι) (k : ι → ℕ) (unused : ℕ)
    (h : s.card+2*unused ≤ ∑ i ∈ s, k i) (h' : s.card < 2*unused) :
    ∃ i ∈ s, 3 ≤ k i := by
  by_contra hnone
  have hu : ∀ i ∈ s, k i ≤ 2 := by
    intro i hi
    have hneg : ¬ 3 ≤ k i := fun a => hnone ⟨i, hi, a⟩
    omega
  have hb := Finset.sum_le_sum hu
  simp only [Finset.sum_const, smul_eq_mul] at hb
  omega

theorem small_threshold_slack (j m p : ℕ) (hlo : 2 ≤ j) (hu : j ≤ 7)
    (hp : j ≤ 4+p) (hm : 2*m+2*p ≤ j*(j-1)) :
    7*m+17 ≤ 24*(j-1) := by
  interval_cases j <;> norm_num at * <;> omega

theorem split_contraction {a b h i : ℝ}
    (hh : h = a+3*b) (hi : i = a) : 3*b = h-i := by linarith

theorem split_upper {a b h : ℝ} (hab : b ≤ a)
    (hh : h = a+3*b) : 4*(3*b) ≤ 3*h := by linarith

theorem bonus_power (d : ℕ) :
    (((3:ℚ)/4)^d)^24 = (3/4)^(24*d) := by
  rw [← pow_mul, Nat.mul_comm]

theorem two_bonuses : ((3:ℚ)/4)^2 = 9/16 := by norm_num

end UnifiedTheory.Audit.WilsonSpinBundles

