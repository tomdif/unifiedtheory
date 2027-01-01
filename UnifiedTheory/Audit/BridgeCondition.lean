/-
Positive conditioning and calibration identities. The uniform angular
bound, Abel inversion and geometric trace asymptotics are analytic inputs.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.BridgeCondition

theorem tilted_budget {p m : ℝ} (h : 0<p+m-2) :
    4*(m-1)*(p-1)/(p+m-2)^2+((p-m)/(p+m-2))^2=1 := by
  field_simp
  ring

theorem normalization {d t : ℝ} (g : 2*t<1)
    (hl : 1-2*t ≤ d) : 0<d := by linarith

theorem total_variation {e d t : ℝ} (ht : 0≤t) (hs : 2*t<1)
    (hl : 1-2*t ≤ d) (he : e ≤ 4*t) :
    e/(2*d) ≤ 2*t/(1-2*t) := by
  have hp : 0<d := normalization hs hl
  have h' : 0<1-2*t := by linarith
  rw [div_le_div_iff₀ (by positivity) h']
  linarith only [mul_le_mul_of_nonneg_right he h'.le, mul_le_mul_of_nonneg_left hl ht]

theorem positive_tilt {a b c r : ℝ} (hb : 0<b) (ha : a ≤ c*b)
    (hr : 0≤r) : r*a/b ≤ r*c := by
  rw [div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left ha hr]

theorem mix {a b y : ℝ} (h : b<a) :
    (y-b)/(a-b)*a+(1-(y-b)/(a-b))*b=y := by
  have hp : 0<a-b := by linarith
  field_simp
  ring

theorem mix_valid {a b y : ℝ} (h : b<a) (hl : b≤y) (hu : y≤a) :
    0 ≤ (y-b)/(a-b) ∧ (y-b)/(a-b) ≤ 1 := by
  have hp : 0<a-b := by linarith
  exact ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).2 (by linarith)⟩

theorem growth {a b c : ℝ} (h : 0<a) (g : a≤b) (p : b^2≤a*c) :
    b≤c := by
  apply le_of_mul_le_mul_left _ h
  nlinarith only [p,mul_le_mul_of_nonneg_right g (le_trans h.le g)]

theorem falls {a b c d : ℝ} (h : 0<a) (g : a≤b)
    (hc : 0≤c) (hd : d≤c) : d/b ≤ c/a := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le h g) h]
  linarith only [mul_le_mul_of_nonneg_left g hc,mul_le_mul_of_nonneg_right hd h.le]

theorem coefficient {x g d : ℝ} (hg : 0<g) (hd : 0<d)
    (hx : x=2*g^2*d^4) : 2*d^4/x=1/g^2 := by
  rw [hx]
  field_simp

theorem hybrid {a x r : ℝ} (ha : 0<a) (hx : 0<x) :
    (2*(r*a)^4/x)/(2*a^4/x)=r^4 := by
  field_simp

end UnifiedTheory.Audit.BridgeCondition
