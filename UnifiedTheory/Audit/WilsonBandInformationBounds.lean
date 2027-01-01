/-
  Discrete cancellations and threshold for the Wilson band tests.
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
namespace UnifiedTheory.Audit.WilsonBandInformationBounds
open Finset
open scoped RealInnerProductSpace


theorem ward_minimum (u a b r : ℝ)
    (h : u*a + (1-u)*b = 0) (ha : |a| ≤ r) (hb : |b| ≤ r)
    (hu : 0 ≤ u) (hv : u ≤ 1) : |u*a| ≤ min u (1-u)*r := by
  rcases le_total u (1-u) with hw | hw
  · rw [min_eq_left hw, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left ha hu
  · rw [min_eq_right hw, show u*a = -((1-u)*b) by linarith,
        abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
    exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hv)

theorem weight_energy (c b w : ℝ) (hw : (1+12*b^2)*w = c) :
    w^2+12*b^2*w^2 = c*w := by
  rw [← hw]
  ring

theorem projection_interval (u a b : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hab : a ≤ b) : a ≤ a + u*(b-a) ∧ a+u*(b-a) ≤ b := by
  constructor
  · nlinarith
  · nlinarith

theorem step_estimate (g a b K : ℝ) (ha : 0 ≤ a) (hb : a ≤ g)
    (hp : K^2*(b-a)^2 = 1+a^2) : K^2*(b-a)^2 ≤ 1 + g^2 := by
  rw [hp]
  nlinarith

theorem interior_cancellation {ι : Type*} (s : Finset ι) (d p g : ι → ℝ)
    (K : ℝ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (h : ∀ i ∈ s, K^2*(p i)^2 ≤ 1+(g i)^2) :
    K^2*(∑ i ∈ s, d i*(p i)^2) ≤
      (∑ i ∈ s, d i) + ∑ i ∈ s, d i*(g i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hm := mul_le_mul_of_nonneg_left (h i hi) (hd i hi)
  linarith

theorem two_candidates (A V K f e P G : ℝ)
    (hl : A*f^2+G ≤ K^2*P+e*f^2)
    (hu : K^2*P ≤ V-A+G) :
    A ≤ (V+e*f^2)/(1+f^2) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 1+f^2)).mpr
  nlinarith

theorem profile_bound (A e f r V : ℝ) (he : 0 ≤ e) (hv : V ≤ 1)
    (hr : r^2 ≤ 1+f^2) (hp : 0 < r)
    (h : A ≤ (V+e*f^2)/(1+f^2)) :
    A ≤ e + 1/r^2 := by
  refine h.trans (le_trans (b := e+1/(1+f^2)) ?_ ?_)
  · apply (div_le_iff₀ (by positivity : (0:ℝ)<1+f^2)).mpr
    rw [add_mul, div_mul_cancel₀ _ (by positivity : 1+f^2 ≠ 0)]
    nlinarith
  · exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hr) _

theorem determinant_square (A B x y u v : ℝ)
    (hu : u^2 = 1+x^2) (hv : v^2 = 1+y^2) :
    (A*x^2+B*y^2)*(A+B+(A*x^2+B*y^2))-A*B*(x*v+y*u)^2 =
      (A*x*u-B*y*v)^2 := by
  rw [show A+B+(A*x^2+B*y^2) = A*u^2+B*v^2 by rw [hu,hv]; ring]
  ring

theorem determinant_bound (A B x y u v D : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : u^2 = 1+x^2) (hv : v^2 = 1+y^2)
    (h : A*x^2+B*y^2 ≤ D) (ht : D+A+B ≤ 1) :
    A*B*(x*v+y*u)^2 ≤ D := by
  have hd : 0 ≤ A*x^2+B*y^2 := by positivity
  have hm := mul_le_mul h (show A+B+(A*x^2+B*y^2) ≤ 1 by linarith)
    (show 0 ≤ A+B+(A*x^2+B*y^2) by positivity) (hd.trans h)
  linarith [determinant_square A B x y u v hu hv, sq_nonneg (A*x*u-B*y*v)]

theorem adjusted_cost (A B x y e D : ℝ) (he : 0 ≤ e)
    (h : A*x^2+B*y^2 ≤ D+e*(x+y)^2) :
    (A-2*e)*x^2+(B-2*e)*y^2 ≤ D := by
  nlinarith [mul_nonneg he (sq_nonneg (x-y))]

theorem odds_drop (a b t : ℝ) (ha : a < 1) (hb : b < 1)
    (h : a*(1-b)*t^2 ≤ b-a) :
    a/(1-a) ≤ b/(1-b)/(1+t^2) := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1-a) (by positivity : 0 < 1+t^2)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-b)]
  linarith

theorem pressure_target (a b t R : ℝ) (ha : 0 ≤ a) (hr : 0 < R)
    (hb : 1 ≤ (1-b)*R) (ht : 1023*(R-1) ≤ 1+t^2)
    (h : a*(1-b)*t^2 ≤ b-a) : a ≤ 1/1024 := by
  have hm := mul_le_mul_of_nonneg_left h hr.le
  have hq := mul_le_mul_of_nonneg_right hb (show 0 ≤ a*t^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < R+t^2 by positivity)
  linarith

theorem two_value_denominator (p t : ℝ) :
    2*p*(1-p)+(1-2*p)*t ≤ (1+t^2)/2 := by
  nlinarith [sq_nonneg (2*p-1+t)]

theorem candidate_loss (t v d : ℝ) (hv : 0 ≤ v)
    (h : t^2 ≤ v*d) (hd : d ≤ (1+t^2)/2) :
    2*t^2/(1+t^2) ≤ v := by
  apply (div_le_iff₀ (by positivity : (0:ℝ)<1+t^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hd hv]

theorem tangent (t : ℝ) (ht : t ≤ 1) :
    (2:ℝ)/1025 + (4*(1/32)/(1+(1/32)^2)^2)*(t-1/32)
      ≤ 2*t^2/(1+t^2) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+t^2)).mpr
  have hm := mul_nonneg (sq_nonneg (t-1/32))
    (show 0 ≤ 1-(1/32:ℝ)^2-2*(1/32)*t by linarith)
  nlinarith

theorem threshold (d v : ℝ)
    (hs : 2/1025 + (4*(1/32)/(1+(1/32)^2)^2)*(d-1/32) ≤ v)
    (hv : v ≤ 1/10000 + (4/93)^2) : d < 1/32 := by
  linarith

theorem speed_lower :
    (1759/200:ℝ)^2 < 128*(31415/10000)/(3*(17321/10000)) := by
  norm_num

theorem time_lower :
    (96/25:ℝ) < (7/16-1/4096)*(1759/200-(1759/200)^2/8192) := by
  norm_num

theorem cosh_polynomial (t : ℝ) (h : t = 96/25) :
    93/4 < 1+t^2/2+t^4/24+t^6/720+t^8/40320+t^10/3628800 := by
  rw [h]
  norm_num

theorem threshold_margin :
    (1/10000:ℝ)+(4/93)^2 < 2/1025 := by norm_num

end UnifiedTheory.Audit.WilsonBandInformationBounds

