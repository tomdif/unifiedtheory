/-
Algebra of the normalized edge clock. Integral and kinetic arguments are in
PRIMITIVE_CLOCK_DYNAMICS.md. The variable u is the squared radius product.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.PrimitiveClock

theorem unit_probability (u : ℝ) :
    1/4 - (1-u)*u = (u-1/2)^2 := by ring

theorem maximizer (u : ℝ) :
    (1-u)*u ≤ 1/4 ∧ ((1-u)*u=1/4 ↔ u=1/2) := by
  have h := unit_probability u
  refine ⟨by nlinarith [sq_nonneg (u-1/2)],?_⟩
  constructor
  · intro hh
    rw [hh,sub_self] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  · intro hh
    rw [hh]
    norm_num

theorem cell_optimum (u v : ℝ) :
    (1-u)*u+(1-v)*v=1/2 ↔ u=1/2 ∧ v=1/2 := by
  constructor
  · intro h
    have hs := (maximizer u).1
    have ht := (maximizer v).1
    exact ⟨(maximizer u).2.mp (by linarith),(maximizer v).2.mp (by linarith)⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem geometric_tail (u : ℝ) (j : ℕ) :
    (1-u)*u^j = u^j-u^(j+1) := by rw [pow_succ]; ring

theorem misidentified (u : ℝ) :
    4/27 - (1-u)*u^2=(u-2/3)^2*(u+1/3) := by ring

theorem wrong_step {u : ℝ} (hu : 0 ≤ u) :
    (1-u)*u^2=4/27 ↔ u=2/3 := by
  constructor
  · intro h
    have hc := misidentified u
    rw [h,sub_self] at hc
    have he := (mul_eq_zero.mp hc.symm).resolve_right (by linarith : u+1/3≠0)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · intro h
    rw [h]
    norm_num

theorem midpoint_unique {x y z : ℝ} (hy : 0 < y)
    (hl : x*y=1/2) (hr : y*z=1/2) : x=z := by
  apply mul_right_cancel₀ hy.ne'
  rw [hl,mul_comm z,hr]

theorem ratio_crank {x y s : ℝ} (hs : 0 < s) :
    (s*x)*(y/s)=x*y := by field_simp

/-- Expansion of the radially contracted hyperbolic separation. -/
theorem contraction (s t c q : ℝ) :
    t*(1-2*s*c+s^2*q)-s*(1-2*t*c+t^2*q)=(t-s)*(1-s*t*q) := by ring

theorem strict_contraction {s t c q : ℝ} (hst : s<t) (h : s*t*q<1)
    (hs : 0<1-2*s*c+s^2*q) (ht : 0<1-2*t*c+t^2*q) :
    s/(1-2*s*c+s^2*q) < t/(1-2*t*c+t^2*q) := by
  rw [div_lt_div_iff₀ hs ht, ← sub_pos, contraction]
  exact mul_pos (by linarith) (by linarith)

theorem primitive_response {p : ℝ} (hp : 0<p) (n : ℕ) :
    (p^(n+1))/(p^n)=p := by
  rw [pow_succ]
  field_simp

theorem primitive_visibility (v u : ℝ) :
    (1-u)*u*v^2 - (1-u)*u^2 = (1-u)*u*(v^2-u) := by ring

end UnifiedTheory.Audit.PrimitiveClock
