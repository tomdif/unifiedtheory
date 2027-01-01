/-
Symmetry tests of the stationary, time-reversal invariant quadratic coupling.
Endpoint exchange and reflection are imposed in the midpoint axes.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.OscillatorSymmetry

def form (a b c d u v x y : ℝ) := a*u*x+b*u*y+c*v*x+d*v*y

theorem midpoint_axes {a b c d : ℝ}
    (refl : ∀ u v x y, form a b c d u (-v) x (-y)=form a b c d u v x y)
    (swap : ∀ u v x y, form a b c d y x v u=form a b c d u v x y) :
    b=0 ∧ c=0 ∧ a=d := by
  unfold form at *
  exact ⟨by linarith only [refl 1 0 0 1],by linarith only [refl 0 1 1 0],
    by linarith only [swap 1 0 1 0]⟩

theorem scalar_shape {a b c d : ℝ}
    (refl : ∀ u v x y, form a b c d u (-v) x (-y)=form a b c d u v x y)
    (swap : ∀ u v x y, form a b c d y x v u=form a b c d u v x y) (u v x y : ℝ) :
    form a b c d u v x y = a*(u*x+v*y) := by
  obtain ⟨hb,hc,hd⟩ := midpoint_axes refl swap
  unfold form
  rw [hb,hc,←hd]
  ring

/-- No other time-even quadratic coupling survives in the midpoint axes.
Along the first axis the endpoint widths are z, 1/z. -/
theorem quarter_lock {k l z : ℝ} (hz : z ≠ 0)
    (h : ∀ u v x y : ℝ, k*(v/z)*(z*y) + l*(-z*u)*(-x/z) = k*u*x+l*v*y) :
    k=l := by
  have q := h 1 0 1 0
  field_simp at q
  linarith

/-- A discrete symmetry implies a continuous one for any real quadratic form,
by polarization on the orbit span of v and Fv. -/
theorem quarter_implies_circle (B : ℝ → ℝ → ℝ) (a b c : ℝ)
    (quadratic : ∀ u v, B u v = a*u^2+2*b*u*v+c*v^2)
    (quarter : ∀ u v, B v (-u) = B u v)
    (x y : ℝ) (h : x^2+y^2=1) : B x y = B 1 0 := by
  have q := quarter 1 0
  have w := quarter 1 1
  simp only [quadratic] at q w
  have ha : a=c := by linarith
  have hb : b=0 := by linarith
  rw [quadratic,quadratic,hb,←ha]
  linarith only [congrArg (fun t => a*t) h]

theorem quartic_escape (x y : ℝ) :
    y^4-6*y^2*(-x)^2+(-x)^4=x^4-6*x^2*y^2+y^4 := by ring

theorem distinct_quartic :
    let f := fun x y : ℝ => x^4-6*x^2*y^2+y^4
    (3:ℝ)^2+4^2=5^2 ∧ f 3 4 ≠ f 5 0 := by norm_num

/-- The endpoint sum is the negative derivative of an energy difference
under coordinate exchange. -/
theorem mixing_derivative (a b x y t : ℝ) :
    a*(x-t*y)^2-b*(y+t*x)^2 =
      (a*x^2-b*y^2)-2*t*(a+b)*x*y+t^2*(a*y^2-b*x^2) := by ring

end UnifiedTheory.Audit.OscillatorSymmetry
