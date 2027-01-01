/-
  Finite computations for WILSON_ONE_STEP_SIGN_RECORD.md.
  These deductions do not formalize Haar integrals, operator limits or a gap.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonOneStepSignRecord
open Real Finset

theorem sign_pair (x y : ℝ) :
    (1+x/2)/2*((1+y/2)/2) + (1-x/2)/2*((1-y/2)/2) = (1+x*y/4)/2 := by
  ring

theorem product_channel (p q r s t u v w : ℝ) :
    (p*q/4+r*s/4+t*u/4+v*w/4)/4 = (p*q+r*s+t*u+v*w)/16 := by
  ring

theorem quaternion_scalar (p q r s t u v w : ℝ) :
    (p*q/4-r*s/4-t*u/4-v*w/4)/4 = (p*q-r*s-t*u-v*w)/16 := by
  ring

theorem matching_rate (x y z b : ℝ) :
    2048*b/4*((1+z*x/16)/2)*((1+z*y/16)/2)
      = 128*b*(1+z*x/16)*(1+z*y/16) := by ring

theorem kinetic_price (x y b : ℝ) :
    128*b*((1+x/16)*(1+y/16)-1) + 128*b*((1-x/16)*(1-y/16)-1) = b*x*y := by
  ring

theorem agreement_saving (p q : ℝ) :
    p*q+(1-p)*(1-q)= (1+(2*p-1)*(2*q-1))/2 := by ring

theorem no_mark_cancellation (x c : ℝ) :
    exp x * exp (-c-x) = exp (-c) := by
  rw [← exp_add]
  congr 1
  ring

theorem label_split (x y : ℝ) (n : ℕ) : (x*y)^n = x^n*y^n := by
  rw [mul_pow]

theorem uniform_demand (b : ℝ) :
    6*(2048*b/4) = 3072*b ∧ 3072*b=(3:ℝ)/4*(4096*b) := by
  constructor <;> ring

theorem supply_exponent {m d : ℝ} (hd : d ≤ 3*m/4) :
    d*(8/7-1)+m*(7/8-1) ≤ -m/56 := by linarith

theorem supply_margin {b t m : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : 4096*b+1024*t ≤ m) :
    3072*b ≤ 3*m/4 ∧ -m/56 ≤ -18*t := by constructor <;> linarith

theorem slot_count (n : ℕ) :
    4*(3*(2*n)^3+3*(2*n)^3+(2*n)^3) = 224*n^3 := by ring

theorem union_exponent {n : ℝ} (hn : 0 < n) :
    224*n^3/n^18=224/n^15 := by field_simp

theorem side_lengths {m a b : ℕ}
    (hg : a+b+2 ≤ m) : 1 ≤ m-a-b-1 ∧ (m-a-b-1)+(m+a+b+1)=2*m := by
  omega

theorem symmetric_lengths (m : ℕ) (hm : 2 ≤ m) :
    (m-1-1)+1+(m+1-1)+1=2*m := by omega

theorem weighted_product_ceiling {ι : Type} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∑ i ∈ s, a i ≤ 1) (hb : ∑ i ∈ s, b i ≤ 1)
    (h : ∀ i ∈ s, 2*c i ≤ a i + b i) :
    ∑ i ∈ s, c i ≤ 1 := by
  have hx := sum_le_sum h
  rw [← mul_sum, sum_add_distrib] at hx
  linarith

theorem gram_term {u v w r : ℝ} (h : w^2=u*v) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hr : 0 ≤ r) : 2*(r*w) ≤ r*u+r*v := by
  have hw : 2*w ≤ u+v := by nlinarith only [sq_nonneg (u-v),hu,hv,h]
  linarith only [mul_le_mul_of_nonneg_left hw hr]

theorem root_variation {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ |x^2-y^2| := by
  rcases le_total x y with h | h
  · have := neg_le_abs (x^2-y^2)
    nlinarith only [this,mul_nonneg hx (sub_nonneg.mpr h)]
  · have := le_abs_self (x^2-y^2)
    nlinarith only [this,mul_nonneg hy (sub_nonneg.mpr h)]

theorem trace_target : (1-(4082:ℚ)/10^5)^2*(1+8698/10^5) > 1 := by norm_num

theorem remaining_cost {a b e d y : ℝ} (h : a ≤ b) (hu : b ≤ y+e)
    (hl : y-d ≤ a) : 0 ≤ b-a ∧ b-a ≤ e+d := by
  constructor <;> linarith

theorem thin_shapes :
    (2*72+36 : ℕ)=12*15 ∧ 2*144+432=12*60 ∧ 2*48+144=12*20 := by norm_num

theorem thin_rates :
    (15:ℚ)/(4*7^6)=15/470596 ∧ (60:ℚ)/(4*7^6)=60/470596 ∧
    (20:ℚ)/(4*7^6)=20/470596 := by norm_num

end UnifiedTheory.Audit.WilsonOneStepSignRecord
