/-
Scalar reductions for the moving-marker test. The Hilbert-space model, integrals
and passage from the lab basis to the oscillator basis are in the written note.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.MarkerFourQuanta
open Filter Topology

theorem shear_sum (x y : ℝ) :
    ((x^2-y^2)/4)^2+(2*x*y/4)^2=(x^2+y^2)^2/16 := by ring

theorem no_positive_cancellation {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < u+v ∧ ¬(∀ x y : ℝ, u*(x^2-y^2)^2+v*(2*x*y)^2=0) := by
  refine ⟨by linarith,?_⟩
  intro h
  have hh := h 1 0
  norm_num at hh
  linarith

/-- Gaussian expectations of the first two nontrivial radial Laguerre states. -/
theorem radial {a b : ℝ} (h : a+b=1) :
    1-(a+b)=0 ∧ 1-2*(a+b)+(3*a^2+2*a*b+3*b^2)/2=(a-b)^2/2 := by
  constructor
  · linarith
  · linarith only [h,congrArg (fun t => t^2) h]

theorem whitener {z : ℝ} (hz : 0 < z) :
    1/(1+z)+z/(1+z)=1 ∧
    (1/(1+z)-z/(1+z))^2=1-4*z/(1+z)^2 := by
  constructor <;> field_simp
  ring

/-- d is inverse temporal concentration. These are the zeroth and fourth
components after radial averaging, in the normalization of the scalar kernel. -/
def vacuum (d : ℝ) := (1-d)/(1-d/2)
def fourth (d : ℝ) := d*(1-d)/(2*(1-d/2)*(1+d/2))

theorem integrated (B : ℝ) (h : 1 < B) :
    (B-1)/2*(1/(B-1/2)-1/(B+1/2))=fourth (1/B) := by
  have hb : 0 < B := by linarith
  have hm : 0 < B-1/2 := by linarith
  have ht : 0 < 1-1/B/2 := by
    field_simp
    linarith
  have hh : 0 < 2*B-1 := by linarith
  have h2 : 0 < -1+B*2 := by linarith
  unfold fourth
  field_simp
  ring_nf
  field_simp
  all_goals ring

theorem ratio {d : ℝ} (hd : 0 < d) (h : d < 1) :
    fourth d / vacuum d = d/(2+d) := by
  have hp : 0 < 1-d/2 := by linarith
  have hn : 0 < 1-d := by linarith
  have hx : 0 < 2-d := by linarith
  unfold fourth vacuum
  field_simp

theorem continuum :
    Tendsto (fun d : ℝ => -fourth d/d) (𝓝[≠] 0) (𝓝 (-(1/2))) := by
  have hn : Continuous (fun d : ℝ => -(1-d)) := by fun_prop
  have hb : Continuous (fun d : ℝ => 2*(1-d/2)*(1+d/2)) := by fun_prop
  have hh := (hn.continuousAt (x := 0)).tendsto.div hb.continuousAt.tendsto (by norm_num)
  norm_num at hh
  refine (hh.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hnz : d ≠ 0 := hd
  change (d-1)/(2*(1-d/2)*(1+d/2)) = _
  rw [show d-1 = -(1-d) by ring]
  unfold fourth
  rw [show -(d*(1-d)/(2*(1-d/2)*(1+d/2))) =
    (-(1-d)/(2*(1-d/2)*(1+d/2)))*d by ring, mul_div_cancel_right₀ _ hnz]

theorem neutral_channel (p m : ℕ) :
    (p+2:ℤ)-(m+2) = (p:ℤ)-m ∧ (p+2)+(m+2)=p+m+4 := by
  constructor <;> omega

theorem balanced_growth {x : ℝ} (hx : 0 < x) :
    0 < (x+1)*(x+2)/4 ∧ x^2/4 < (x+1)*(x+2)/4 := by
  exact ⟨by positivity,by linarith⟩

end UnifiedTheory.Audit.MarkerFourQuanta
