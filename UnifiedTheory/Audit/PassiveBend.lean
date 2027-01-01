/-
Scalar inputs to the bend measure, count experiment and change of clock.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.PassiveBend
open Filter Topology

theorem disagreement (u : ℝ) :
    u*(1-u)+(1-u)*u=1/2-2*(u-1/2)^2 := by ring

theorem activity (u z t : ℝ) :
    z*(t*(u^2+(1-u)^2)+2*u*(1-u)) =
    z*(1+t)/2 - 2*z*(1-t)*(u-1/2)^2 := by ring

theorem strength_pos {z t : ℝ} (hz : 0<z) (ht : t<1) :
    0 < 2*z*(1-t) := mul_pos (by positivity) (by linarith)

theorem bias_offset (u d : ℝ) :
    (u+d)*(1-(u-d))+(u-d)*(1-(u+d)) =
      1/2-2*(u-1/2)^2+2*d^2 := by ring

theorem gate_offset (u d : ℝ) :
    (u+d)*(1-u)+u*(1-(u+d))=1/2+d^2/2-2*(u-(1-d)/2)^2 := by ring

theorem two_lag (j : ℝ) :
    (j+1)*(j+2)*(j+3)*(j+4)/4=6*((j+1)*(j+2)*(j+3)*(j+4)/24) := by ring

def bias (w : ℝ) := 6*w/(1+4*w+w^2)

theorem bounds : bias (1/4)=8/11 ∧ bias (9/16)=864/913 := by
  unfold bias
  norm_num

theorem strict_growth {x y : ℝ} (hx : 0<x) (hxy : x<y) (hy : y<1) :
    bias x < bias y := by
  have h : x*y<1 := lt_trans (mul_lt_of_lt_one_right hx hy) (lt_trans hxy hy)
  have hp : 0<y := lt_trans hx hxy
  unfold bias
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hh : 0 < 6*(y-x)*(1-x*y) := by
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  linarith only [hh]

theorem powers_decay {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun n : ℕ => (a/b)^n) atTop (𝓝 0) := by
  have h := lt_of_le_of_lt ha hab
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one h).mpr hab)

theorem face_power (c : ℝ) (n : ℕ) :
    (c^(2*n))^4=c^(8*n) := by
  rw [← pow_mul,show 2*n*4=8*n by ring]

theorem matched_rate {g c : ℝ} (hg : 0<g) (hc : 0<c) (n : ℕ) :
    2*(c^(2*n))^4/(2*g^2*c^(8*n))=1/g^2 := by
  rw [face_power]
  field_simp

end UnifiedTheory.Audit.PassiveBend
