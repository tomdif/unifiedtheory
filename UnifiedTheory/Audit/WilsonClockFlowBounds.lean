/-
  Bessel comparison, fusion bounds and rounded parameter tables.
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
namespace UnifiedTheory.Audit.WilsonClockFlowBounds
open Finset
open scoped RealInnerProductSpace


theorem order_comparison (b : ℝ) :
    4*(4+b^2)*(b+2)^2-(2*b^2+3*b+8)^2=b*(4*b^2-9*b+16) := by ring

theorem order_comparison_pos (b : ℝ) (h : 0 < b) :
    0 < b*(4*b^2-9*b+16) := by
  apply mul_pos h
  nlinarith [sq_nonneg (8*b-9)]

theorem clock_variation (h₁ h₂ a₁ a₂ a b : ℝ) :
    (b-(a₁+a-1)*h₁)-(b-(a₂+a-1)*h₂) =
        (1-a₁-a)*(h₁-h₂)+(a₂-a₁)*h₂ := by ring

theorem upper_branch (b : ℝ) (hb : 4 ≤ b) : 5*b*(3/4)^2 < 4*(2*b-5) := by
  linarith

theorem lower_branch (b y : ℝ) (hb : 0 < b) (hu : b ≤ 4) (hy : 0 ≤ y)
    (hh : y^2=25+4*b^2) :
    b^3/4 < 4*(y-5) := by
  have h₁ : y < 10 := by nlinarith
  have h₂ : b*(y+5) < 64 := by nlinarith
  have h₃ := mul_lt_mul_of_pos_left h₂ (sq_pos_of_pos hb)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ y+5 by linarith)
  nlinarith only [h₃,hh]

theorem chord_fourth (x : ℝ) :
    (2*(1-x))^2=5-8*x+(4*x^2-1) := by ring

theorem third_moment (m2 m3 m4 b : ℝ)
    (h2 : m2 ≤ 4) (h4 : m4*b^2 ≤ 96) (hp : 0 ≤ m4)
    (h : m3^2 ≤ m2*m4) : m3*b < 20 := by
  have hs : (m3*b)^2 ≤ 384 := by
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg b),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hp (sq_nonneg b)), h4]
  nlinarith

theorem heat_difference (u v w : ℝ) :
    1-u-v+w=(1-u)*(1-v)+w-u*v := by ring

theorem fusion_mean (d w L : ℝ) (h : 6*d ≤ w*L) : 5*d/3 ≤ 5*w*L/18 := by
  linarith

theorem absolute_price (mean neg mass f : ℝ)
    (hm : mean ≤ 5*mass*(1-f)/18) (hn : 2*neg ≤ f*mass/3)
    (h : 0 ≤ mass) (hf : f ≤ 1) : mean+2*neg ≤ mass/3 := by
  nlinarith [mul_nonneg h (sub_nonneg.mpr hf)]

theorem summed_weight (s t c u : ℝ) (hs : 12*s ≤ t) (h : 0 ≤ u-c) : (-u+c)*t ≤ -12*(u-c)*s := by
  nlinarith [mul_le_mul_of_nonneg_left hs h]

theorem period_exclusion (a r s t b : ℝ)
    (h : 0 < b) (hs : s ≤ t) (hh : r ≤ 2*s)
    (hl : a ≤ r*b) (hu : 2*b*t < a) : False := by
  nlinarith

theorem limiting_quadratic (u d : ℝ) :
    12*(u/2-u^2/12-2*d)=9-24*d-(u-3)^2 := by ring

/-- The table uses d in thousandths, u and g in hundredths, exponential
    upper endpoints in millionths. The separate rational replay checks
    the exponential endpoints from a Taylor bound. -/
def clockCertificate (b D U G L E : ℚ) : Prop :=
  let u := U/100
  let d := D/1000
  let x := u-24*d/b
  let a := 1/2-5/(8*b^2)
  let H := 1/2+1/b
  let loss := H*x^2/6+5*x^3/(12*b)+(6/b^2)*(L/1000000-1-x-x^2/2-x^3/6)
  let slope := H*u/3+5*u^2/(4*b)+(6/b^2)*(E/1000000-1-u-u^2/2)
  0 < x ∧ x ≤ u ∧ u ≤ 3 ∧ 2*d < a*x-loss ∧ 0 < G ∧ G/100 < 12*(a-slope)

theorem certificate_6 : clockCertificate 6 100 89 113 1632317 2435130 := by
  norm_num [clockCertificate]

theorem certificate_8 : clockCertificate 8 125 100 126 1868246 2718282 := by
  norm_num [clockCertificate]

theorem certificate_10 : clockCertificate 10 150 113 106 2159767 3095657 := by
  norm_num [clockCertificate]

theorem certificate_12 : clockCertificate 12 170 124 90 2459604 3455614 := by
  norm_num [clockCertificate]

theorem certificate_16 : clockCertificate 16 200 142 68 3064855 4137121 := by
  norm_num [clockCertificate]

theorem certificate_20 : clockCertificate 20 220 154 64 3582282 4664591 := by
  norm_num [clockCertificate]

theorem certificate_24 : clockCertificate 24 230 156 96 3781044 4758822 := by
  norm_num [clockCertificate]

theorem certificate_32 : clockCertificate 32 250 166 108 4360122 5259311 := by
  norm_num [clockCertificate]

theorem certificate_64 : clockCertificate 64 300 209 61 7224659 8084916 := by
  norm_num [clockCertificate]

theorem certificate_100 : clockCertificate 100 320 224 65 8698930 9393332 := by
  norm_num [clockCertificate]

theorem certificate_200 : clockCertificate 200 340 236 80 10167538 10590952 := by
  norm_num [clockCertificate]

theorem certificate_256 : clockCertificate 256 350 255 47 12393691 12807104 := by
  norm_num [clockCertificate]

theorem certificate_500 : clockCertificate 500 360 263 50 13636091 13873770 := by
  norm_num [clockCertificate]

theorem certificate_1000 : clockCertificate 1000 365 265 58 14030591 14154039 := by
  norm_num [clockCertificate]

theorem certificate_2000 : clockCertificate 2000 370 277 39 15887935 15958635 := by
  norm_num [clockCertificate]

theorem certificate_10000 : clockCertificate 10000 374 291 16 18340329 18356799 := by
  norm_num [clockCertificate]

end UnifiedTheory.Audit.WilsonClockFlowBounds
