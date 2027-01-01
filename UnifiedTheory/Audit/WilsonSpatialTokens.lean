/-
  Exact coin and count algebra for WILSON_SPATIAL_TOKENS.md.
  The probability coupling and transfer argument are separate.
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
namespace UnifiedTheory.Audit.WilsonSpatialTokens
open Real Finset

private def w (a : ℝ) := 17/32 - 15*a/16
private def g (a u r : ℝ) :=
    (r^2-1)*(1-u)/2+(r^3-1)*a*(1-u)
private def f (a u r : ℝ) :=
    r^2-1+(r-1)*(r^2*(11*a/4)*(1+u)+r^3*a/2+
      r^4*a*(1+u^2)/4+r^5*a*(1+10*u+5*u^2)/32)

theorem trial_acceptance (a m : ℝ) :
    ((1+m)/2)^2+((1-m)/2)^2 -
      4*a*(((1+m)/2)^2*((1-m)/2)+((1-m)/2)^2*((1+m)/2)) =
      (1+m^2)/2-a*(1-m^2) := by ring

theorem signed_mass (a m : ℝ) :
    let p := (1+m)/2
    let q := (1-m)/2
    p^2-q^2-4*a*(p^2*q-q^2*p)-a*(p^6-q^6)-3*a*(p^2*q^3-q^2*p^3) =
      (1-a)*m := by
  dsimp
  ring

theorem average_acceptance (a : ℝ) {x y z u : ℝ} (h : x+y+z+u = 1/4) :
    ((1+x)/2-a*(1-x)+(1+y)/2-a*(1-y)+(1+z)/2-a*(1-z)+(1+u)/2-a*(1-u))/4 =
      17/32-15*a/16 := by
  linear_combination (1/8+a/4)*h

theorem path_response {m v a W : ℝ} :
    ((1-a)*(m/2)/(4*W))*(v/2) = ((1-a)/(16*W))*(m*v) := by ring

theorem fourth_reading (a m : ℝ) :
    let p := (1+m)/2
    let q := (1-m)/2
    a/2*(p^3+q^3+3*(p^2*q+q^2*p)) = a/2 := by
  dsimp
  ring

theorem fifth_reading (a m : ℝ) :
    let p := (1+m)/2
    let q := (1-m)/2
    a/2*(p^4+q^4+6*p^2*q^2) = a*(1+(m^2)^2)/4 := by
  dsimp
  ring

theorem sixth_reading (a m : ℝ) :
    let p := (1+m)/2
    let q := (1-m)/2
    a/2*(p^5+q^5) = a*(1+10*m^2+5*(m^2)^2)/32 := by
  dsimp
  ring

theorem tail_series (r a b c d : ℝ) :
    r^2*(1-a)+r^3*(a-b)+r^4*(b-c)+r^5*(c-d)+r^6*d-1 =
      r^2-1+(r-1)*(r^2*a+r^3*b+r^4*c+r^5*d) := by ring

theorem renewal {F G W M : ℝ} (h : M = W+(F-G)/4 + (1-W+G/4)*M)
    (hp : 0 < 4*W-G) :
    M-1 = F/(4*W-G) := by
  rw [eq_div_iff hp.ne']
  linear_combination 4*h

theorem chord_check (a r u : ℝ) :
    (1-4*u)*f a 0 r + 4*u*f a (1/4) r - f a u r =
      (r-1)*a*(r^4/4+5*r^5/32)*u*(1/4-u) := by
  unfold f
  ring

theorem chord_inequality {a r u : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hu : 0 ≤ u) (hh : u ≤ 1/4) :
    f a u r ≤ (1-4*u)*f a 0 r + 4*u*f a (1/4) r := by
  rw [← sub_nonneg, chord_check]
  have h1 := sub_nonneg.mpr hr
  have h2 := sub_nonneg.mpr hh
  have h3 : 0 ≤ r := by linarith
  positivity

theorem mixed_denominator (a r u : ℝ) :
    (1-4*u)*(4*w a-g a 0 r)+4*u*(4*w a-g a (1/4) r) = 4*w a-g a u r := by
  unfold g
  ring

theorem slot_certificate {a r c Q : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hc : 0 ≤ c)
    (h0 : c*f a 0 r ≤ Q*(4*w a-g a 0 r))
    (h1 : c*f a (1/4) r ≤ Q*(4*w a-g a (1/4) r))
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/4) :
    c*f a u r ≤ Q*(4*w a-g a u r) := by
  refine (mul_le_mul_of_nonneg_left (chord_inequality ha hr hu hh) hc).trans ?_
  rw [←mixed_denominator]
  linarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-4*u by linarith),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*u by positivity)]

theorem matched_kinetic (x y b r : ℝ) (hr : r ≠ 0) :
    (8*b/r^2)/16 * ((1+r*x)*(1+r*y)+(1-r*x)*(1-r*y)-2) =
    b*x*y := by
  field_simp
  ring

theorem count_log {u b D L C t : ℝ} (ht : 0 < t)
    (hu : D*b+L ≤ u) (hc : C ≤ t*D*b) : C-t*u ≤ -t*L := by
  linarith only [hc,mul_le_mul_of_nonneg_left hu ht.le]

theorem fifth_calibration :
    let a : ℝ := 3/35
    let r : ℝ := 512/467
    let c : ℝ := 255025/512
    let Q := (1-1/r)*(4096/5)
    (1-a)/(16*w a) = 64/505 ∧ 8/((64/505 : ℝ)^2) = c ∧
    0 < 4*w a - g a 0 r ∧ 0 < 4*w a - g a (1/4) r ∧
    c*f a 0 r ≤ Q*(4*w a-g a 0 r) ∧
    c*f a (1/4) r ≤ Q*(4*w a-g a (1/4) r) ∧
    3*c/2*(r-1) ≤ Q ∧ (1-1/r)*(1024/5) = 18 := by
  norm_num [w, g, f]

theorem short_calibration :
    let a : ℝ := 1/10
    let r : ℝ := 21/20
    let c : ℝ := 39200/81
    let Q := (1-1/r)*(768)
    (1-a)/(16*w a) = 9/70 ∧ 8/((9/70 : ℝ)^2) = c ∧
    0 < 4*w a - g a 0 r ∧ 0 < 4*w a - g a (1/4) r ∧
    c*f a 0 r ≤ Q*(4*w a-g a 0 r) ∧
    c*f a (1/4) r ≤ Q*(4*w a-g a (1/4) r) ∧
    3*c/2*(r-1) ≤ Q ∧ (1-1/r)*(84) = 4 := by
  norm_num [w, g, f]

theorem double_calibration :
    let a : ℝ := 1/14
    let r : ℝ := 17/16
    let c : ℝ := 512
    let Q := (1-1/r)*(816)
    (1-a)/(16*w a) = 1/8 ∧ 8/((1/8 : ℝ)^2) = c ∧
    0 < 4*w a - g a 0 r ∧ 0 < 4*w a - g a (1/4) r ∧
    c*f a 0 r ≤ Q*(4*w a-g a 0 r) ∧
    c*f a (1/4) r ≤ Q*(4*w a-g a (1/4) r) ∧
    3*c/2*(r-1) ≤ Q ∧ (1-1/r)*(306) = 18 := by
  norm_num [w, g, f]

end UnifiedTheory.Audit.WilsonSpatialTokens
