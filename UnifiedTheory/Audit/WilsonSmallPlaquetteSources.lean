/-
  Finite steps of WILSON_SMALL_PLAQUETTE_SOURCES.md.
  The Gaussian, transfer and pressure comparisons are not part of this audit.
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
namespace UnifiedTheory.Audit.WilsonSmallPlaquetteSources
open Real Finset

theorem ball_image {r : ℝ} : 2*r/(1+r^2) ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (1-r)]

theorem tangent_differential (v w t : ℝ) :
    (2*v*(1+1) - 2*w*(2*t))/(1+1)^2 = v-t*w := by ring

theorem projected_norm {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∑ i ∈ s, (u i)^2 = 1) (hv : ∑ i ∈ s, (v i)^2 = 1)
    {a : ℝ} (ha : ∑ i ∈ s, u i*v i = a) :
    ∑ i ∈ s, (v i-a*u i)^2 = 1-a^2 := by
  have h (i : ι) : (v i-a*u i)^2 = (v i)^2 - (u i*v i)*(2*a) + (u i)^2*a^2 := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ←sum_mul, hu, hv, ha]
  ring

theorem tangential_price (w : ℝ) : 1-w^2 ≤ 2*(1-w) := by
  linarith only [sq_nonneg (1-w)]

theorem two_gradients (a b : ℝ) : ((a+b)/2)^2 ≤ (a^2+b^2)/2 := by
  linarith only [sq_nonneg (a-b)]

theorem plus_crossing (f g : ℝ) : (f-g)/2+(f-g)/2 = f-g := by ring

theorem log_price {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    -Real.log (1-x) ≤ 2*x := by
  have hp : 0 < 1-x := by linarith
  have h : -Real.log (1-x) ≤ (1-x)⁻¹-1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (by positivity)
  refine h.trans ?_
  rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hp]
  linarith only [mul_nonneg hx (sub_nonneg.mpr hh)]

theorem gaussian_price {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/4) :
    -2*Real.log (1-2*x) ≤ 8*x := by
  have h := log_price (x:=2*x) (by linarith) (by linarith)
  linarith

theorem face_price {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/4) :
    -(3/4)*Real.log (1-2*x) ≤ 3*x := by
  linarith only [gaussian_price hx hh]

theorem small_source {b c a : ℝ} (hb : 0 < b)
    (ha : |a| ≤ c/b) : |b*a| ≤ c := by
  rw [abs_mul, abs_of_pos hb, mul_comm]
  exact (le_div_iff₀ hb).mp ha

theorem variance_scale {b : ℝ} (t : ℝ) (hb : 0 < b) :
    (b*t)^2/b^2 = t^2 := by field_simp

end UnifiedTheory.Audit.WilsonSmallPlaquetteSources
