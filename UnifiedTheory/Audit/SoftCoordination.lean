/-
Real-variable identities for soft coordination. The comparison of heat
operators, Gaussian moments and limiting spectra is in the written note.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.SoftCoordination
open Filter Topology

theorem product_cost (u v : ℝ) :
    1/2-((1-u)*u+(1-v)*v)=(u-1/2)^2+(v-1/2)^2 := by ring

theorem raw_lock (x y : ℝ) :
    1/16 - (1-x)*(1-y)*x*y =
      (x-1/2)^2/4+x*(1-x)*(y-1/2)^2 := by ring

/-- Gram matrix of the two gradients along the reciprocal family. -/
theorem normal_modes (a b l : ℝ) :
    (a^2+b^2-l)^2-(b^2)^2=(a^2-l)*(a^2+2*b^2-l) := by ring

theorem zero_mode (a b : ℝ) :
    (a*b+b*(-a))^2+(b*(-a)+a*b)^2=0 := by ring

theorem ground_transform (d u f : ℝ) :
    (d+u*f/2)^2=d^2+u*f*d+(u^2/4)*f^2 := by ring

theorem moment_step {m low en g : ℝ} (hg : 0 < g)
    (h : 2*g*m ≤ low+g*m+en/g) :
    m ≤ low/g+en/g^2 := by
  rw [← mul_le_mul_iff_right₀ hg]
  have e : g*(low/g+en/g^2)=low+en/g := by field_simp
  rw [e]
  linarith

theorem soft_scale (L x g : ℝ) :
    L^2/(g*x)/x=L^2/(g*x^2) := by ring

theorem explicit_rate {L x : ℝ} (hl : 0<L) (hx : 0<x) :
    L^2/((L^3/x^2)*x)=x/L := by field_simp

theorem relative_step {q L x : ℝ} (hx : 0<x) (he : |q|≤x/L) :
    |q/x| ≤ 1/L := by
  rw [abs_div,abs_of_pos hx,div_le_iff₀ hx]
  simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using he

theorem accumulated {T L x n : ℝ} (hl : 0<L) (ht : n*x ≤ T) :
    n*(x/L) ≤ T/L := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht hl.le

theorem detuning_ratio (N : ℕ) :
    ((4/13:ℝ)^(2*N))/(10/13:ℝ)^(2*N)=(2/5:ℝ)^(2*N) := by
  rw [← div_pow]
  norm_num

theorem sign_change {v d e : ℝ} (hd : 0<d) :
    e < v*d ↔ e/d < v := (div_lt_iff₀ hd).symm

end UnifiedTheory.Audit.SoftCoordination
