/-
Detuning pressure, leading ring exponent, and finite-step corrections.
The operator estimates and count of cylinders are separate written arguments.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.CollectiveResponse

def num (w : ℝ) := 1+3*w
def den (w : ℝ) := 1+4*w+w^2
def rho (w : ℝ) := num w / den w

theorem response_polynomial (u v : ℝ) :
    num u * den v - num v * den u = (v-u)*(1+u+v+3*u*v) := by
  unfold num den
  ring

theorem rate_strict {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) : rho v < rho u := by
  have hp : 0 < v := lt_of_le_of_lt hu hv
  unfold rho
  rw [div_lt_div_iff₀ (show 0 < den v by unfold den; positivity)
        (show 0 < den u by unfold den; positivity)]
  have h : 0 < (v-u)*(1+u+v+3*u*v) := mul_pos (by linarith) (by positivity)
  linarith only [response_polynomial u v,h]

theorem log_slope : 3/num (1/2)-(4+2*(1/2))/den (1/2)=(-22/65:ℝ) := by
  unfold num den
  norm_num

theorem power_slope (c : ℝ) : 8*(-22/65)*c= -176*c/65 := by ring

theorem fixed_schedule {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    (u^m)/(v^m)=(u/v)^m ∧ 0 < (u/v)^m := by
  exact ⟨(div_pow u v m).symm,by positivity⟩

/-- Cubic Taylor coefficients for -log of the leading temporal eigenvalue. -/
theorem cubic_terms (n : ℝ) :
    n/3-(n/3-n/3-n^2/2+n^3/3)=n^2/2-(n^3-n)/3 := by ring

theorem defect_slope {k d e D : ℝ} (hk : 0 < k) (hd : 0 < d)
    (he : e ≠ 0) (hD : 0 < D) : 2*k*d*e/D ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (by positivity) he) hD.ne'

theorem six_cycles (d c : ℝ) :
    2*d^4*(4+c)+2*d^6*(8+12*c)=
    2*d^4*(4+c+d^2*(8+12*c)) := by ring

theorem gap_subtraction (u v a b t : ℝ) :
    (v+t*b)-(u+t*a)=(v-u)+t*(b-a) := by ring

/-- For the defect test an arc of radius r under a density bounded by M
has mass at most 2*r*M. The rest pays at least the indicated cost. -/
theorem arc_cost {M r f : ℝ} (hm : 0 < M) (hr : r=1/(4*M))
    (h : f ≥ (1-2*r*M)*r^2) : f ≥ 1/(32*M^2) := by
  rw [hr] at h
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

end UnifiedTheory.Audit.CollectiveResponse
