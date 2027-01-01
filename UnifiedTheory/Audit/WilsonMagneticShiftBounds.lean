/-
  Cochain algebra, signs and input constants for the two shifted traces.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMagneticShiftBounds
open Finset
open scoped RealInnerProductSpace


abbrev F := ZMod 2

theorem modtwo_add (x : F) : x+x=0 :=
  (show ∀ y : F, y+y=0 by decide) x

theorem carry_rule (i j : F) : i-j=i+j :=
  (show ∀ x y : F, x-y=x+y by decide) i j

theorem face_repair (hi hj a b : F) :
    a*hj+(hi+a)*b = (hi+a)*(hj+b)+hi*hj := by
  rw [← carry_rule ((hi+a)*(hj+b))]
  ring

theorem lift_j (hj ai bi aj : F) :
    ai*hj+bi*(hj+aj)+(ai+bi)*hj=bi*aj := by
  rw [← carry_rule (ai*hj+bi*(hj+aj))]
  ring

theorem lift_i (hi ai bi aj bj : F) :
    (hi+ai)*aj+(hi+ai+bi)*bj+(hi+ai+bi)*(aj+bj)=bi*aj := by
  rw [← carry_rule ((hi+ai)*aj+(hi+ai+bi)*bj)]
  calc
    _ = 0-bi*aj := by ring
    _ = _ := by rw [carry_rule, zero_add]

theorem spatial_period (a b : F) : a*b+b*a=0 := by
  rw [mul_comm b a, modtwo_add]

theorem matching_period (a b c : F) :
    (c*b+b*c=0) ∧ (c*a+a*c=0) ∧ (b*a+a*b=0) :=
  ⟨spatial_period _ _, spatial_period _ _, spatial_period _ _⟩

theorem swap_pair (x y z a b c : F) :
    x*a+y*b+z*c=x*a+c*z+b*y := by ring

theorem shear_pair (x y z a b c d : F) :
    x*a+(y+d*c)*b+(z+d*b)*c=x*a+y*b+z*c := by
  calc
    _=x*a+y*b+z*c+((d*b*c)+(d*b*c)) := by ring
    _=_ := by rw [modtwo_add, add_zero]

theorem rotate_pair (x y z a b c u v : F) :
    (x+u*y+v*z)*a+y*(b+u*a)+z*(c+v*a)=x*a+y*b+z*c := by
  calc
    _=x*a+y*b+z*c+((u*y*a+v*z*a)+(u*y*a+v*z*a)) := by ring
    _=_ := by rw [modtwo_add, add_zero]

theorem opposite_nontrivial (j s : ℤ) (hj : Odd j) (hs : Even s)
    (k : ℤ) : 2*j ≠ k*(2*s) := by
  obtain ⟨a,ha⟩ := hj
  obtain ⟨b,hb⟩ := hs
  rintro he
  have h : 2*(k*b-a) = 1 := by
    rw [ha,hb] at he
    linarith
  have h' : k*b-a ≤ 0 ∨ 1 ≤ k*b-a := by omega
  rcases h' with h1|h1 <;> linarith

theorem purity_price (u : ℝ) (hu : 5573/100000 ≤ u) (hv : u ≤ 1) :
    1+u^2 < (9/10)*(1+u)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem match_tolerance :
    (1+5573/100000:ℝ)*(1+7/2*(845/100000)) < 1+8698/100000 := by
  norm_num

theorem shifted_error (c p x : ℝ) (hc : 1 ≤ c) (hpp : p ≤ x)
    (hpm : -p ≤ x) :
    |c*(1+p)-1| ≤ c*(1+x)-1 := by
  have hc0 : 0 ≤ c := by linarith
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hpm hc0]
  · linarith [mul_le_mul_of_nonneg_left hpp hc0]

end UnifiedTheory.Audit.WilsonMagneticShiftBounds
