/-
Finite steps of WILSON_TRANSLATION_AFFINITY and WILSON_POLYNOMIAL_TUBES.
The Wilson transfers, Haar integration and analytic limits are external.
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
namespace UnifiedTheory.Audit.WilsonTranslationAffinity


theorem holder_step {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, (u i)^2*(v i)^4)^2 ≤
    (∑ i ∈ s, (v i)^2*(u i)^4)*(∑ i ∈ s, (v i)^6) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => v i * (u i)^2) (fun i => (v i)^3)
  have f : ∀ i, v i * (u i)^2 * (v i)^3 = (u i)^2*(v i)^4 := by intro i; ring
  have g : ∀ i, (v i * (u i)^2)^2 = (v i)^2*(u i)^4 := by intro i; ring
  have k : ∀ i, ((v i)^3)^2 = (v i)^6 := by intro i; ring
  simp_rw [f, g, k] at h
  exact h

theorem eliminate_aux (S T A B : ℝ) (ha : 0 ≤ A) (hs : 0 ≤ S)
    (h : S^2 ≤ T*B) (k : T^2 ≤ S*A) :
    S^3 ≤ A*B^2 := by
  rcases eq_or_lt_of_le hs with hzero | hpos
  · rw [← hzero]
    rw [zero_pow (by decide : (3:ℕ) ≠ 0)]
    positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    S * S^3 = (S^2)^2 := by ring
    _ ≤ (T*B)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = T^2*B^2 := by ring
    _ ≤ S*A*B^2 := mul_le_mul_of_nonneg_right k (sq_nonneg _)
    _ = S*(A*B^2) := by ring

theorem finite_holder {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, (u i)^2*(v i)^4)^3 ≤
    (∑ i ∈ s, (u i)^6)*(∑ i ∈ s, (v i)^6)^2 := by
  exact eliminate_aux _ _ _ _ (sum_nonneg (fun i _ => by positivity))
    (sum_nonneg (fun i _ => by positivity)) (holder_step s u v) (holder_step s v u)

theorem orthogonal_phases (a b x y : ℝ) :
    a*(a*x+b*y)-b*(-b*x+a*y)=(a^2+b^2)*x ∧
    b*(a*x+b*y)+a*(-b*x+a*y)=(a^2+b^2)*y := by
  constructor <;> ring

theorem chord_pair (a b x y : ℝ)
    (hx : 8*x^2 ≤ 1-a) (hy : 8*y^2 ≤ 1-b) :
    8*(x^2+y^2) ≤ 2-a-b := by linarith

theorem density_cost (A z I : ℝ) (hz : z ≤ 1) (hi : I^2 ≤ 2)
    (h : A ≤ 2*(1-z)*I^2) : A ≤ 4*(1-z) := by
  nlinarith only [h, mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hz)]

theorem squared_chord (b x r : ℝ) (hx : 0 ≤ x) (hr : 1/2 ≤ r)
    (hc : 4*r*x ≤ b) : 8*r*x^2 ≤ b^2 := by
  have hr0 : 0 ≤ r := by linarith
  have h : (4*r*x)^2 ≤ b^2 := pow_le_pow_left₀ (by positivity) hc 2
  nlinarith only [h, mul_nonneg (show 0 ≤ 2*r-1 by linarith)
    (show 0 ≤ r*x^2 by positivity)]

theorem sinc_pair (u v x y : ℝ) (h : 1-u ≤ x) (k : 1-v ≤ y)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    1-u*v ≤ x+y := by nlinarith

theorem correction (a r s c : ℝ) (ha : a ≤ 4*(1-r*s)) (hc : r*(1-s) ≤ c) :
    r ≤ 1-a/4+c := by linarith

theorem perron_weight {ι : Type*} (s : Finset ι) (w : ι → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, w i ≤ m)
    (ht : ∑ i ∈ s, w i = 1) : ∑ i ∈ s, (w i)^2 ≤ m := by
  calc
    (∑ i ∈ s, (w i)^2) ≤ ∑ i ∈ s, m*w i := by
      apply sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hm i hi) (hp i hi)
    _ = m := by rw [← Finset.mul_sum, ht, mul_one]

theorem relative_weight (a D c d r w : ℝ)
    (hh : d = a/4-D-c) (hd : 0 ≤ d)
    (hD : D < 1) (hw : 1-D ≤ w) (hw' : w ≤ 1)
    (hr : r ≤ 1-a/4+c) : r/w ≤ 1-d := by
  apply (div_le_iff₀ (show 0 < w by linarith)).mpr
  nlinarith only [hh, hw, hr, mul_le_mul_of_nonneg_left hw' hd]

theorem residual_zero (D w v : ℝ) (hw : 1-D ≤ w)
    (hD : D ≤ 1/4) (hv : v ≤ D) : v/w ≤ 1/3 := by
  rw [div_le_iff₀ (show 0 < w by linarith)]
  linarith

theorem short_spacing (B w x : ℝ) (hb : 0 < B) (hx : 0 ≤ x) :
    (1+3*w/4)*(B*(1-3*w/4))*x ≤ B*x := by
  nlinarith only [show 0 ≤ B*w^2*x by positivity]

theorem small_clock (L δ t : ℝ) (hl : 0 < L) (ht : 0 < t)
    (h : t*δ*L^2 ≤ 2) : L*δ/2 ≤ 1/(t*L) := by
  rw [le_div_iff₀ (by positivity : 0 < t*L)]
  nlinarith only [h]

theorem moment_drop (x y a b : ℝ) (hx : 1 ≤ x) (ha : 0 ≤ a) :
    (a*x+b*y)-(a*x^4+b*y^4) ≤ b*y*(1-y^3) := by
  have h : x ≤ x^4 := by
    have hx0 : 0 ≤ x := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ x*(x^2+x+1) by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h ha]

end UnifiedTheory.Audit.WilsonTranslationAffinity

