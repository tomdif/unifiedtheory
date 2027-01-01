/-
  Abstract projection estimate and constants of a Wilson midpoint test.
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
namespace UnifiedTheory.Audit.WilsonMidpointTransferBounds
open Finset
open scoped RealInnerProductSpace

theorem crossing (x y z : ℝ) :
    (x-y)^2/2+2*(z-(x+y)/2)^2=(z-x)^2+(z-y)^2 := by ring

theorem mean_center (a b c e : ℝ) :
    (a-e)-(b-e)=a-b ∧ (b-e)-(c-e)=b-c := by constructor <;> ring

theorem projected_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f p G : E) (c : ℝ) (h1 : ⟪G, f⟫ = c) (h2 : ⟪G, p⟫ = ‖p‖^2)
    (h3 : ⟪f, p⟫ = ‖p‖^2) :
    (c-‖p‖^2)^2 ≤ (‖G‖^2-‖p‖^2)*(‖f‖^2-‖p‖^2) := by
  have hp : ⟪p, f⟫ = ‖p‖^2 := (real_inner_comm f p).trans h3
  have h4 : ⟪G-p, f-p⟫ = c-‖p‖^2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, hp,
        real_inner_self_eq_norm_sq]
    ring
  have h5 : ‖G-p‖^2 = ‖G‖^2-‖p‖^2 := by
    rw [norm_sub_sq_real, h2]
    ring
  have h6 : ‖f-p‖^2 = ‖f‖^2-‖p‖^2 := by
    rw [norm_sub_sq_real, h3]
    ring
  have hh := abs_real_inner_le_norm (G-p) (f-p)
  rw [h4] at hh
  rw [← h5, ← h6, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem gram_completion (x d r : ℝ) :
    d^2-4*(1+r)*(d*x-(1+r)*x^2)=(2*(1+r)*x-d)^2 := by ring

theorem contraction (a b c v e r : ℝ) (hr : 0 ≤ r)
    (ha : b ≤ a) (hv : b ≤ v)
    (hg : (c-b)^2 ≤ (v-b)*(a-b)) (hp : r*(v-e) ≤ c-v) :
    (1+2*r)^2*(b-e) ≤ a-e := by
  have h : r*(b-e)+(1+r)*(v-b) ≤ c-b := by linarith
  have hr1 : 0 ≤ 1+r := by linarith
  have hr4 : 0 ≤ 4*(1+r) := by linarith
  rcases ha.eq_or_lt with he|he
  · have hc : c = b := by
      subst a
      nlinarith [sq_nonneg (c-b)]
    have h0 : r*(b-e) ≤ 0 := by
      nlinarith [mul_nonneg hr1 (sub_nonneg.mpr hv)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr4 h0]
  · have hd : 0 < a-b := by linarith
    have hh : (a-b)*(r*(b-e)) ≤ (a-b)*(c-b)-(1+r)*(c-b)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h hd.le,
        mul_le_mul_of_nonneg_left hg hr1]
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [mul_le_mul_of_nonneg_left hh hr4,
      gram_completion (c-b) (a-b) r, sq_nonneg (2*(1+r)*(c-b)-(a-b))]

theorem noise_price (b k u : ℝ) (hb : 0 < b) :
    1+2*((1-u)/(4*b)*k) = 1+(1-u)*k/(2*b) := by
  field_simp
  ring

theorem normalized_deficit (a b e r : ℝ) (hr : 0 ≤ r)
    (h : (1+2*r)^2*(b-e) ≤ a-e) :
    b ≤ 1/(1+2*r)^2*a+(1-1/(1+2*r)^2)*e := by
  have h1 : 0 < 1+2*r := by linarith
  field_simp
  linarith

theorem step_error (z : ℝ) (hz : 0 ≤ z) :
    1-1/(1+z/2)^2 ≤ z := by
  have hp : 0 < 1+z/2 := by linarith
  field_simp
  nlinarith [sq_nonneg z, mul_nonneg hz (sq_nonneg z)]

theorem accumulated_error (a b e v q z n : ℝ) (hn : 0 < n)
    (he : 0 ≤ e) (hv : v*z ≤ e)
    (hq : 1-q ≤ z/n) (hq1 : q ≤ 1) (hb : b ≤ q*a+(1-q)*v) :
    b ≤ q*a+e/n := by
  rcases le_total v 0 with h|h
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq1) h,
      div_nonneg he hn.le]
  · have hh := mul_le_mul_of_nonneg_right hq h
    rw [div_mul_eq_mul_div] at hh
    rw [mul_comm v z] at hv
    exact hb.trans (add_le_add le_rfl (hh.trans (div_le_div_of_nonneg_right hv hn.le)))

theorem telescope (n : ℕ) (a q e p : ℕ → ℝ)
    (h : ∀ j < n, a (j+1) ≤ q j*a j+e j)
    (hp : ∀ j < n, p j = p (j+1)*q j) (hs : ∀ j ≤ n, 0 ≤ p j) :
    p n*a n ≤ p 0*a 0+∑ j ∈ range n, p (j+1)*e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hh := ih (fun j hj => h j (by omega)) (fun j hj => hp j (by omega))
      (fun j hj => hs j (by omega))
    rw [hp n (by omega)] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left (h n (by omega))
      (hs (n+1) le_rfl)]

theorem conditional_loss (b a : ℝ) : a-(a-b)=b := by ring

theorem far_gain (c u e : ℝ) (hu : 0 ≤ u) (he : 0 ≤ e)
    (h : c^2 ≤ u*(c+e)) : c ≤ u+e := by
  by_contra! hn
  nlinarith [mul_pos (show 0 < c-u-e by linarith) (show 0 < c by linarith),
     mul_nonneg he (show 0 ≤ c-u by linarith)]

theorem static_weight (u v s t q : ℝ) (hq : q ≤ 1)
    (hs : s ≤ t) (h : v-s ≤ q*(u-s)) : v-t ≤ q*(u-t) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs)]

theorem gaussian_loss (a c b : ℝ) :
    a*c*(a^2+c^2+2*b)-b*(a^2+c^2)-2*a^2*c^2=(a*c-b)*(a-c)^2 := by ring

theorem gaussian_ratio (a c b : ℝ) (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) :
    1 + (4*(a*c-b^2)/(a+c+2*b))/(2*b) =
      (b*(a+c)+2*a*c)/(b*(a+c+2*b)) := by
  field_simp
  ring

theorem massless_midpoint (i n : ℝ) (hn : 0 < n) :
    (i*(3*n-i)+2*i*(3*n-i-1)+(i+1)*(3*n-i-1))/(4*3*n) =
        (i+1/2)*(3*n-i-1/2)/(3*n)-1/4 := by
  field_simp
  ring

theorem brownian_profile (t : ℝ) (ht : 0 < t) (hs : t < 3) :
    1/t+1/(3-t)=3/(t*(3-t)) := by
  have h : 0 < 3-t := by linarith
  field_simp
  ring

theorem angle_example : ((2:ℝ)/5)^2=4/25 ∧ 1-((2:ℝ)/5)^2=21/25 ∧
    (1/2:ℝ)*(2+1/2)=1/(2*(2/5)) := by norm_num

end UnifiedTheory.Audit.WilsonMidpointTransferBounds
