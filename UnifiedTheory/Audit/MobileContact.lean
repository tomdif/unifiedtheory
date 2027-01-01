/-
Scalar lemmas for the mobile contact. The spectral, trace and entropy
inequalities are written in MOVING_MARKER_QUANTA.md.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.MobileContact

/-- The two circular charges have opposite signs and identical geometric law. -/
theorem geometric_difference (r : ℝ) (hr : 0 ≤ r) (h : r < 1) :
    (1-r)^2/(1-r^2)=(1-r)/(1+r) := by
  have hm : 0 < 1-r := by linarith
  rw [show 1-r^2=(1-r)*(1+r) by ring]
  field_simp

theorem charge_factor (r f : ℝ) (hr : 0 ≤ r) (hf : 0 ≤ f) :
    (1+ (r/(1+r))*(1-f))/((1+2*r)*(1-(r/(1+r))*(1-f))) =
    (1+(2-f)*r)/((1+2*r)*(1+f*r)) := by
  have d : 1-(r/(1+r))*(1-f)=(1+f*r)/(1+r) := by field_simp; ring
  rw [d]
  field_simp
  ring

theorem charge_bound (r f : ℝ) (hr : 0 ≤ r) (hf : 0 ≤ f) :
    (1+(2-f)*r)/((1+2*r)*(1+f*r)) ≤ 1/(1+f*r) := by
  field_simp
  nlinarith

/-- The resolvent after a contact detuning. -/
theorem shifted (d t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) :
    (1/d)/(1+t*(1/d))=1/(d+t) := by field_simp

/-- In a trial coherent product state the extra cost at the contact separates
into a mean effective charge and a Poisson variance. -/
theorem conditional_cost (a z p m : ℝ) :
    z^2-2*z*a*(p-m)+a^2*(p^2+p+m^2+m-2*p*m) =
    (z-a*(p-m))^2+a^2*(p+m) := by ring

theorem localization_balance (k r : ℝ) (hr : 0 < r) :
    k*(1/r)*(2*r^2)+k*(2*r)=4*k*r := by
  field_simp
  ring

theorem common_width (D k : ℝ) (hd : 0 < D) (hk : 0 ≤ k) :
    (1/D^2)*(D/(D+k))^2=1/(D+k)^2 ∧
    (1/D^2)*(D/(D+k))=1/(D*(D+k)) := by
  constructor <;> field_simp

/-- An elementary limit test for a scale ratio when L grows. -/
theorem hierarchy {x L : ℝ} (hx : 0 < x) (hl : 1 ≤ L) (h : x ≤ 1) :
    x^2/L^2 ≤ x/L := by
  have hp : 0 < L := by linarith
  field_simp
  nlinarith

/-- A squared-width comparison gives both bounds on the unit defect. -/
theorem same_profile {D M A B u v : ℝ}
    (hm : 0 < M) (ha : 0 < A) (hb : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hD : u*A ≤ D) (HD : D ≤ v*A) (hM : u*B ≤ M) (HM : M ≤ v*B) :
    (u*A)/(v*B) ≤ D/M ∧ D/M ≤ (v*A)/(u*B) := by
  constructor
  · exact div_le_div₀ (le_trans (by positivity) hD) hD hm HM
  · exact div_le_div₀ (by positivity) HD (by positivity) hM

end UnifiedTheory.Audit.MobileContact
