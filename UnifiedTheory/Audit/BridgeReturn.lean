/-
Algebra for the normalized radial return. The differential and integral
identities that supply the recurrence are proved in FREE_SHAPE_BRIDGE.md.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.BridgeReturn

theorem angular_split (z w a b : ℂ) :
    (1-z*a)*(1-w*b)+(z-w)*(a-b)=(1-z*b)*(1-w*a) := by ring

theorem kernel_step (z w a : ℂ) :
    (1-z*a)*w-z*(1-a*w)=w-z := by ring

theorem derivative_gap (u f f' m : ℝ) :
    u*(f'+m/2*f) = (u*f'+(1-m/2)*u*f)+(m-1)*u*f := by ring

theorem integrate_step {d e p m c : ℝ}
    (h : -d + (m-1)*p = c*(-e)) :
    d = (m-1)*p + c*e := by linarith

theorem ratio_cancel {k : ℝ} (hk : k ≠ -1) (h : k ≠ 3) (g : k ≠ 1) :
    ((k-3)/(k+1))/((k-2)^2-1)=1/(k^2-1) := by
  have h1 : k^2-1 ≠ 0 := by
    rw [show k^2-1=(k-1)*(k+1) by ring]
    exact mul_ne_zero (by intro hab; apply sub_eq_zero.mp at hab; contradiction) (by intro hab; apply hk; linarith)
  have h2 : (k-2)^2-1 ≠ 0 := by
    rw [show (k-2)^2-1=(k-3)*(k-1) by ring]
    exact mul_ne_zero (by intro hab; apply sub_eq_zero.mp at hab; contradiction) (by intro hab; apply g; linarith)
  have h3 : k+1 ≠ 0 := by intro he; apply hk; linarith
  field_simp
  ring

theorem square_budget (m : ℝ) :
    8*(m-1)+(m-3)^2=(m+1)^2 := by ring

theorem propagate {b t p q r : ℝ} (hb : 0≤b)
    (h : p≤q) (hu : r=(1-b)*t+b*p) (hq : q≤t) : r ≤ t := by
  rw [hu]
  linarith only [mul_le_mul_of_nonneg_left (h.trans hq) hb]

theorem monotone_ratio {m : ℝ} (hm : 3≤m) :
    (m-3)/(m-1) ≤ 1 ∧ 0 ≤ (m-3)/(m-1) := by
  have h : 0<m-1 := by linarith
  exact ⟨(div_le_iff₀ h).2 (by linarith),div_nonneg (by linarith) h.le⟩

theorem base_four {p : ℝ} (h : p < 11) :
    2/9 < 5/6-p/18 := by linarith

theorem coefficient_ratio {z x y : ℝ} (hz : 0<z) (hxy : x<y) :
    x/z < y/z := by exact div_lt_div_of_pos_right hxy hz

end UnifiedTheory.Audit.BridgeReturn
