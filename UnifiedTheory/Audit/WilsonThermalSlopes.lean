/-
Finite comparisons from WILSON_THERMAL_SLOPES. No formalization of the
transfer operator, the harmonic expansion, or the interval evaluations.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open Finset

namespace UnifiedTheory.Audit.WilsonThermalSlopes

theorem align_nonconstant {ι : Type*} (t : Finset ι) (v w s : ι → ℝ)
    (m c : ℝ) (h : ∀ i ∈ t, v i ≤ w i) (hs : ∀ i ∈ t, m ≤ s i)
    (hmax : c + ∑ i ∈ t, w i * s i ≤ m * (1 + ∑ i ∈ t, w i)) :
    c + ∑ i ∈ t, v i * s i ≤ m * (1 + ∑ i ∈ t, v i) := by
  have hk : ∑ i ∈ t, (v i * s i - v i * m) ≤ ∑ i ∈ t, (w i * s i - w i * m) := by
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_right (h i hi) (sub_nonneg.mpr (hs i hi))
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul] at hk
  linarith

theorem conditional_tail (a : ℝ) (h : a ≤ 2043/1000) :
    ((50:ℝ)/49)^3 * a/4 < 2/3 := by linarith

theorem spherical_initial (w : ℝ) (h : 6 ≤ w) :
    1 ≤ w^2/24 ∧ w/4 ≤ w^2/24 := by
  constructor <;> nlinarith [sq_nonneg (w-6)]

theorem spherical_after (w k : ℝ) (h : w ≤ 8) (hk : 2 ≤ k) :
    w/(2*k+4) ≤ 1 := by
  rw [div_le_iff₀ (by linarith : 0 < 2*k+4)]
  linarith

theorem gaussian_input : (6:ℝ)*(1021/1000)<6166/1000 ∧
    (6166:ℝ)/1000<8 := by norm_num

theorem paired_adjacent (a b x : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (1-b*x)*(1+b*x) ≤ (1-a*x)*(1+a*x) := by
  have h : a^2 ≤ b^2 := by nlinarith [mul_self_le_mul_self ha hab]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem energy_bound (A B E : ℝ) (ha : A ≤ 108/1000*648) (hb : B ≤ 5)
    (hj : 3*E ≤ A+B) : E ≤ 39/1000*648 := by linarith

theorem magnetic_moment (p q l e s h : ℝ) (hh : 0 < h)
    (hl : l = p-e) (hv : q-p ≤ h*s) (x : ℝ) (hx : h*x ≤ q-l) :
    x ≤ s+e/h := by
  rw [add_comm s, ← sub_le_iff_le_add, le_div_iff₀ hh]
  linarith

theorem electric_moment (p q l e v s : ℝ) (hl : l = p-e)
    (hv : q-p ≤ s) (hj : v ≤ q-2*l) : v ≤ s-p+2*e := by linarith

theorem degree_ratio (j d a b : ℝ) (hj : 2 ≤ j) (hb : 0 ≤ b)
    (hd : j*a + (j-1)*b ≤ d) : j*(a+b/2) ≤ d := by nlinarith

theorem slope_up (m u v e r t p : ℝ)
    (hm : m ≤ u+643/1000*v-r)
    (hu : u ≤ 534/1000+e/(3/5)) (hv : v ≤ 576/1000*t-p+2*e)
    (he : e ≤ 39/1000) (hr : 244/1000 ≤ r)
    (ht : t ≤ 1021/1000) (hp : 127/1000 ≤ p) : m < 71/100 := by linarith

theorem slope_down (m r e a b u p : ℝ) (hr : 244/1000 ≤ r)
    (ha : a ≤ 2*(454/1000)-r) (hp : 127/1000 ≤ p) (he : e ≤ 39/1000)
    (hb : 0 < b) (hb' : b ≤ 1021/1000) (hu : p-e ≤ b*u) (hm : m ≤ a-u) :
    m < 58/100 := by
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ b*u) hb
  linarith [mul_le_mul_of_nonneg_right hb' hu0]

theorem thermal_identity {ι : Type*} (t : Finset ι) (r m : ι → ℝ) (m0 : ℝ) :
    ∑ i ∈ t, (r i)^4*(m i - m0) =
      (∑ i ∈ t, (r i)^4*m i) - (∑ i ∈ t, (r i)^4)*m0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]

theorem crossed_band (x y s h : ℝ) (h1 : y-x ≤ s*h)
    (h2 : s*h < 97/10000) : y-x < 97/10000 := h1.trans_lt h2

theorem certified_radii :
    (4:ℝ)*648*(58/100)*(64/10000000)<97/10000 ∧
    (4:ℝ)*648*(71/100)*(52/10000000)<97/10000 := by norm_num

end UnifiedTheory.Audit.WilsonThermalSlopes
