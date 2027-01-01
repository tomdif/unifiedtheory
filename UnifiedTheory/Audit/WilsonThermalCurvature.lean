/-
Selected finite reductions from WILSON_THERMAL_CURVATURE and
WILSON_SEPARATED_VARIANCE. The continuum and Gibbs estimates are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonThermalCurvature

theorem first_difference (n m k : ℝ) :
    2*(n*m)-2*n*k=2*n*(m-k) := by ring

theorem second_difference (n z w r s : ℝ) :
    2*(n*(z+r))-2*n*(w+s)=2*n*((z-w)+r-s) := by ring

theorem centered_bias (a b x y : ℝ) :
    (a-x)*(b-x) = (a-y)*(b-y) + (y-x)*((a-y)+(b-y)) + (y-x)^2 := by ring

theorem normalized_slope (x : ℝ) (hx : 0 ≤ x) :
    0 < (2/3:ℝ)-(2/3)^2/(1+(2/3)*x) := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem curvature_up (f u v x d t r ell q : ℝ)
    (hf : 0 ≤ f) (hu : 0 ≤ u) (hq : 0 ≤ q) (hd : d ≤ t) :
    f*(u*d+(u^2+v)*x^2)+q*(d-ell*r) ≤
    f*(u*t+(u^2+v)*x^2)+q*(t-ell*r) := by
  linarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hf hu),
            mul_le_mul_of_nonneg_left hd hq]

theorem tent (a b c x y z : ℝ) (h : a < b) (k : b < c)
    (j : ℝ) (hj : j = (z-y)/(c-b)-(y-x)/(b-a)) :
    j*((c-b)*(b-a)) = (b-a)*(z-y)-(c-b)*(y-x) := by
  have h₁ : 0 < b-a := sub_pos.mpr h
  have h₂ : 0 < c-b := sub_pos.mpr k
  rw [hj]
  field_simp

theorem upper_endpoint (m b x y s r eps : ℝ) (h : 0 < b)
    (he : 0 < eps) (hs : 1-eps/4 ≤ s) (hy : y-m ≤ eps*b/4)
    (hr : s-(y-x)/b ≤ r) (ht : r ≤ 1-eps) : x < m := by
  by_contra! hg
  have ha : (y-x)/b ≤ eps/4 := by
    rw [div_le_iff₀ h]
    linarith
  linarith

theorem grid_rise (s : ℕ → ℝ) (j : ℕ) :
    s j - s 0 ≤ ∑ i ∈ range j, max (s (i+1)-s i) 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    linarith [le_max_left (s (j+1)-s j) 0]

theorem anchor_between (b maxB y₀ y₁ : ℝ) (hb : 0 < b) (hm : maxB ≤ 2*b)
    (hd : 1/2 ≤ y₁-y₀) : maxB * (1/(4*b)) ≤ y₁-y₀ := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hd hb.le]

theorem contact (n a δ near far u v : ℝ) :
    2*n*((near-far-a*δ^2)+a*δ^2+u-v) = 2*n*((near+u)-(far+v)) := by ring

theorem orthogonal (g c d v : ℝ) (hv : v ≠ 0) :
    g - c*(d/v) - (c/v)*d + (c/v)*(d/v)*v =
      g-(c/v)*d := by
  field_simp
  ring

theorem residual (u w h : ℝ) (hh : h ≠ 0) :
    u-2*(w/h)*w+(w/h)^2*h = u-w^2/h := by
  field_simp
  ring

theorem paired_bound (n x y z δ m c r gap : ℝ)
    (hn : 0 < n) (hx : x=2*n*δ)
    (hy : y=2*n*(z+m*δ^2+gap)) (hc : z-c*δ ≤ r) :
    y ≤ c*x+m/(2*n)*x^2+2*n*(r+gap) := by
  have h : m/(2*n)*x^2=2*n*m*δ^2 := by
    rw [hx]
    field_simp
  rw [h,hx,hy]
  linarith [mul_le_mul_of_nonneg_left hc hn.le]

theorem separated_tails (n a u v m j : ℝ)
    (hu : u ≤ (n-a)*m) (hv : (2*n-a)*j ≤ v) :
    u-v ≤ (n-a)*m-(2*n-a)*j := by linarith

theorem small_slope_hit (s d x g r : ℝ) (h : g ≤ x)
    (hd : s*d ≤ r-x) (h₁ : r-g < s*d) : False := by linarith

theorem one_band (k c u v : ℝ) (hk : 0 < k)
    (h : c ≤ k*(v-u)) : c/k ≤ v-u := by
  rw [div_le_iff₀ hk]
  linarith

theorem many_bands {ι : Type*} (s : Finset ι) (k e : ι → ℝ)
    (c m g : ℝ) (hk : ∀ i ∈ s, 0 < k i) (he : ∀ i ∈ s, c ≤ k i*e i)
    (hh : ∑ i ∈ s, e i ≤ m-g) : ∑ i ∈ s, c / k i ≤ m-g := by
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  rw [div_le_iff₀ (hk i hi)]
  linarith [he i hi]

theorem harmonic (s : Finset ℕ) (k c : ℝ) :
    (∑ i ∈ s, c / (k * (1 + (i:ℝ)))) = (c/k) * ∑ i ∈ s, 1 / (1 + (i:ℝ)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  ring

end UnifiedTheory.Audit.WilsonThermalCurvature
