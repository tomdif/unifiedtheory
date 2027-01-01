/-
Scalar checks for WILSON_BESSEL_FIELD_SCORE. The hypotheses involving
conditional means, the transfer, Bessel ratios and intervals are external.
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
namespace UnifiedTheory.Audit.WilsonBesselFieldScore

theorem four_product (a b c d : ℝ) :
    4*(a*b*c*d) ≤ a^4+b^4+c^4+d^4 := by
  nlinarith only [sq_nonneg (a^2-b^2), sq_nonneg (c^2-d^2), sq_nonneg (a*b-c*d)]

theorem field_fourth (h r w : ℝ) (hr : 0 ≤ r) (h3 : r^3 ≤ 7458/100000*h) :
    (r*w)^4 ≤ 7458/100000*w^4*(h*r) := by
  nlinarith only [mul_le_mul_of_nonneg_right h3
    (mul_nonneg hr (show 0 ≤ w^4 from by positivity))]

theorem restored (c d w r m f : ℝ) (hf : f ≤ d)
    (hs : 0 ≤ w-m*c) (he : m*(1+c*d) = r+w*d) :
    r-m+(w-m*c)*f ≤ 0 := by
  nlinarith only [he, mul_le_mul_of_nonneg_left hf hs]

theorem two_kinds (c d w e a b r m f g : ℝ) (hf : f ≤ d) (hg : g ≤ a)
    (hs : 0 ≤ w-m*c) (ht : 0 ≤ b-m*e)
    (he : m*(1+(c*d+e*a)/2) = r+(w*d+b*a)/2) :
    r-m+((w-m*c)*f+(b-m*e)*g)/2 ≤ 0 := by
  nlinarith only [he, mul_le_mul_of_nonneg_left hf hs, mul_le_mul_of_nonneg_left hg ht]

theorem omitted_ratio (a : ℝ) (ha : a ≤ 121/100) :
    ((40:ℝ)/39)^3*a/4 < 2/3 := by linarith

theorem aggregate {ι : Type*} (s : Finset ι) (G f x : ι → ℝ)
    (h : ∀ i ∈ s, G i ≤ 141424/100000*f i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hv : ∑ i ∈ s, f i*x i ≤ 191773/1000000) :
    ∑ i ∈ s, G i*x i ≤ 141424/100000*(191773/1000000) := by
  calc
    _ ≤ ∑ i ∈ s, (141424/100000)*(f i*x i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i hi) (hx i hi)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hv (by norm_num)

theorem second_trace :
    (141424:ℝ)/100000*(191773/1000000) +
      (107809+36820+3045+5565+16630+3*4350+3*1360+560)/1000000 < 459/1000 := by
  norm_num

theorem tilt {ι : Type*} (s : Finset ι) (p d v : ι → ℝ) (K E u : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hd : ∀ i ∈ s, d i ≤ K*v i)
    (hK : 0 ≤ K) (h : ∑ i ∈ s, p i*v i ≤ E+u) :
    ∑ i ∈ s, p i*d i ≤ K*(E+u) := by
  calc
    _ ≤ ∑ i ∈ s, K*(p i*v i) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hd i hi) (hp i hi)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h hK

theorem energy (E v u L : ℝ) (hL : 0 < L) (hj : 2*E ≤ v-u) :
    E/L ≤ (v-u)/(2*L) := by
  rw [div_le_div_iff₀ hL (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hj hL.le]

theorem down (m v E x y s : ℝ) (hx : x ≤ 361572358/10^9)
    (hy : 244573835/10^9 ≤ y) (hs : 225571099/10^9 ≤ s)
    (he : E ≤ 3422692/10^9) (hm : m ≤ 2*x-y) (hv : s-E/(17/100) ≤ v) :
    m-v ≤ 273134/10^6 := by linarith

theorem up (m v u : ℝ) (hm : 244573835/10^9 ≤ m)
    (hv : v ≤ 408464357/10^9) (hu : u ≤ 160093499/10^9) :
    v+u-m ≤ 323985/10^6 := by linarith

theorem baseline :
    (2592:ℝ)*(273134/10^6)*(409/10^7)<28987/10^6 ∧
    (2592:ℝ)*(323985/10^6)*(345/10^7)<28987/10^6 := by norm_num

end UnifiedTheory.Audit.WilsonBesselFieldScore
