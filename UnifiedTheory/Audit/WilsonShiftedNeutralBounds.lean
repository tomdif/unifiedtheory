/-
  Scalar inequalities in the neutral cube of side eighteen times the clock.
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
namespace UnifiedTheory.Audit.WilsonShiftedNeutralBounds
open Finset
open scoped RealInnerProductSpace


theorem sum_tail_three (x y z t r : ℝ) (hx : x ≤ 1) (hy : y ≤ 1)
    (hs : x+y+z+t=3) (hr : r ≤ z*t)
    (hxy : y ≤ x) (hyz : z ≤ y) :
    x^2 + y^2 + z^2 + r ≤ x+y+z := by
  have h : t=(1-x)+(1-y)+(1-z) := by linarith
  rw [h] at hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x-z),
             mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hyz)]

theorem three_leader_loss (x y z t : ℝ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hs : x+y+z+t=3) :
    (1-t)*t ≤ x*(1-x)+y*(1-y)+z*(1-z) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
             mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz),
             mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz),
             congrArg (fun u : ℝ => u^2) (show t=3-x-y-z by linarith)]

theorem small_tail (r : ℝ) (h : 0 ≤ r) (hr : r^3 ≤ 3*(1245/100000))
    (he : r^2-r^3+(1-r^3)*r^3/3 ≤ 1245/100000) :
    r^3 < 157/100000 := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a^3 ≤ b^3 :=
    fun _ _ ha hab => pow_le_pow_left₀ ha hab _
  have h12 : r ≤ 1/2 := by
    by_contra! hgt
    linarith [mono (1/2) r (by norm_num) hgt.le]
  have hh : r < 11622/100000 := by
    by_contra! hid
    let x : ℝ := 11622/100000
    have hx : 0 ≤ x := by unfold x; norm_num
    have h1 : x ≤ r := hid
    have h2 : r^3+x^3 ≤ 1/4 := by
      linarith [mono x r hx h1]
    have h3 : 0 ≤ r+x-(3/4)*(r^2+r*x+x^2) := by
      nlinarith [mul_nonneg h (sub_nonneg.mpr h12),
                 mul_nonneg hx (sub_nonneg.mpr h12),
                 (show x^2 ≤ x/2 by nlinarith)]
    have hd : x^2-x^3+(1-x^3)*x^3/3 ≤ r^2-r^3+(1-r^3)*r^3/3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h3,
                 mul_nonneg (sub_nonneg.mpr (mono x r hx h1)) (sub_nonneg.mpr h2)]
    unfold x at hd
    linarith
  linarith [mono r _ h hh.le]

theorem star_weights (p u v w : ℝ)
    (ha : p-u-v+w ≤ p+u-v-w) (hb : p-3*u+3*v-w ≤ p-u-v+w)
    (hc : 0 ≤ p-3*u+3*v-w) :
    w ≤ u ∧ v ≤ u ∧ 2*u-p ≤ v := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem three_leaders (p u v t e : ℝ)
    (hp : p ≤ 1+e) (huv : v ≤ u) (hv : 2*u-p ≤ v)
    (hh : 1-t ≤ u ∨ 1-t ≤ v) :
    1-t ≤ u ∧ 1-2*t-e ≤ v := by
  rcases hh with h|h <;> exact ⟨by linarith, by linarith⟩

theorem ordinary_choice (u v w K : ℝ) (hw : w ≤ u) (hv : v ≤ u)
    (h : 2*u+v ≤ K) : 3*u+3*v+w ≤ (7/3)*K := by
  linarith

theorem magnetic_choice (x y z w K : ℝ) (hw : 0 ≤ w)
    (hy : y ≤ x+w) (hz : z ≤ x+w) (h : 2*x+y+2*w ≤ K) :
    3*x+3*y+z ≤ (7/3)*K := by
  linarith

theorem uniform_choice (p x y z w K : ℝ)
    (hp : p ≤ (17/50)^12) (hk : K ≤ 134973/10000000)
    (hc : (y ≤ x ∧ z ≤ x ∧ 2*x+y ≤ K) ∨
          (0 ≤ w ∧ y ≤ x+w ∧ z ≤ x+w ∧ 2*x+y+2*w ≤ K)) :
    p+3*x+3*y+z < 315/10000 := by
  have h : 3*x+3*y+z ≤ (7/3)*K := by
    rcases hc with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩
    · exact ordinary_choice _ _ _ _ h2 h1 h3
    · exact magnetic_choice _ _ _ _ _ h1 h2 h3 h4
  linarith

theorem numerical_weight :
    (17/50:ℝ)^12+(7/3)*(134973/10000000) < 315/10000 := by norm_num

end UnifiedTheory.Audit.WilsonShiftedNeutralBounds
