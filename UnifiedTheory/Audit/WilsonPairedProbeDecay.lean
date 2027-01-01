/-
  Deductions for WILSON_PAIRED_PROBE_DECAY.md. These checks leave the
  conditional measures, flow estimates and lattice limits as analytic inputs.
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
namespace UnifiedTheory.Audit.WilsonPairedProbeDecay
open Finset Real

theorem radial_substitution (s c : ℝ) (h : s^2+c^2 = 1) :
    1-2*s^2 = c^2-s^2 ∧ (2*s*c)^2*2 = 8*s^2*c^2 := by
  constructor
  · linarith
  · ring

theorem radial_loss {s c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1)
    (h : s^2+c^2 = 1) : 0 ≤ 1-c ∧ 1-c ≤ s^2 := by
  constructor
  · linarith
  · nlinarith only [h,mul_nonneg hc (sub_nonneg.mpr hu)]

/-- The terms of odd degree cancel, including at the other orientation. -/
theorem pair_expansion (a b c d x y z w : ℝ) :
    ((a+x)*(b+y)*(c+z)*(d+w)+(a-x)*(b-y)*(c-z)*(d-w))/2 =
    a*b*c*d + x*y*c*d+x*b*z*d+x*b*c*w+a*y*z*d+a*y*c*w+a*b*z*w+x*y*z*w := by
  ring

theorem paired_score {u : ℝ} (hl : -1 ≤ u) (hh : u ≤ 1) (n k : ℝ) :
    (n-k)/(2-u)-k/(2+u) = (n*u-2*(2*k-n))/(4-u^2) := by
  have hp : 0 < 2+u := by linarith
  have hm : 0 < 2-u := by linarith
  have hd : 0 < 4-u^2 := by nlinarith only [mul_pos hp hm]
  field_simp
  ring

theorem signal_hessian {u n k : ℝ} (hl : -1 ≤ u) (hh : u ≤ 1)
    (hk : 0 ≤ k) (hn : k ≤ n) :
    n/9 ≤ k/(2+u)^2+(n-k)/(2-u)^2 := by
  have h1 : (2+u)^2 ≤ 9 := by nlinarith
  have h2 : (2-u)^2 ≤ 9 := by nlinarith
  have p : 0 < 2+u := by linarith
  have q : 0 < 2-u := by linarith
  have a := div_le_div_of_nonneg_left hk (pow_pos p 2) h1
  have b := div_le_div_of_nonneg_left (sub_nonneg.mpr hn) (pow_pos q 2) h2
  linarith

theorem tangent_curvature {t a b v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    (ha : t*v/18 ≤ a) (hb : b ≤ 2*t/(3*200)) :
    t*v/10 ≤ 2*a-2*b*v := by
  nlinarith only [ha,mul_le_mul_of_nonneg_right hb hv,mul_nonneg ht hv]

theorem even_remainder (A B C D E x : ℝ) :
    (A+B*x+C*x^2+D*x^3+E*x^4)+(A-B*x+C*x^2-D*x^3+E*x^4) =
      2*(A+C*x^2+E*x^4) := by ring

theorem face_curvature {b δ c d u : ℝ} (hb : 0 ≤ b)
    (hc : |c| ≤ δ) : -2*b*δ*|d| ≤ 2*b*u^2+2*b*c*d := by
  have hi := mul_le_mul_of_nonneg_right hc (abs_nonneg d)
  rw [← abs_mul] at hi
  have h := (abs_le.mp hi).1
  nlinarith only [mul_le_mul_of_nonneg_left h hb, mul_nonneg hb (sq_nonneg u)]

theorem scale {t b : ℝ} (hb : 0 < b) (ht : 0 < t) (c : ℝ) :
    t*(c*t/b) = c*(t^2/b) ∧ b*(c*t/b)^2 = c^2*(t^2/b) ∧
    t*(b/t) = b := by
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem symmetric_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x/y+y/x)/2-1 = (x-y)^2/(2*x*y) := by field_simp; ring

theorem weighted_sum {ι : Type*} (s : Finset ι) (m u : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ m i) {c C : ℝ} (hc : 0 ≤ c)
    (hm : ∑ i ∈ s, m i ≤ C) (hu : ∀ i ∈ s, |u i| ≤ c) :
    |∑ i ∈ s, m i*u i| ≤ C*c := by
  calc
    _ ≤ ∑ i ∈ s, |m i*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, m i*c := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (h i hi)]
      exact mul_le_mul_of_nonneg_left (hu i hi) (h i hi)
    _ ≤ C*c := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hm hc

theorem spread {a m e : ℝ} (ha : 0 ≤ a) (he : e ≤ m/2) :
    -2*(m*a-e*a) ≤ -m*a := by
  linarith only [mul_le_mul_of_nonneg_right he ha]

theorem telescope (H : ℕ → ℝ) (n : ℕ) :
    H 0 + ∑ j ∈ range n, (H (j+1)-H j) = H n := by
  rw [Finset.sum_range_sub]
  ring

theorem indicator {h f w : ℝ} (hl : h ≤ f) (hu : f-h ≤ w) :
    0 ≤ 1-Real.exp (h-f) ∧ 1-Real.exp (h-f) ≤ w := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hl))
  · linarith only [Real.add_one_le_exp (h-f),hu]

theorem series_bound {b q : ℝ} (hb : 0 ≤ b)
    (hu : q ≤ 1/2) : (b+q)/(1-q) ≤ 2*b+1 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-q)]
  nlinarith only [hu,mul_le_mul_of_nonneg_left hu hb]

theorem spacing {d w R x : ℝ} (hR : 0 < R)
    (hw : 1024*R*x ≤ w) (hd : w/2-1 ≤ d) (hr : 1 ≤ R) :
    512*x-1 ≤ d/R := by
  rw [le_div_iff₀ hR]
  linarith

theorem trace_shift {x : ℝ} (h : |x| ≤ 2) : x^2 ≤ 2*|x| := by
  have a := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  rwa [← sq,sq_abs] at a

theorem exponent_slack : (4:ℤ)-500+100+1 < -390 ∧
    (4:ℝ)/3*(1/2) = 2/3 := by norm_num

end UnifiedTheory.Audit.WilsonPairedProbeDecay
