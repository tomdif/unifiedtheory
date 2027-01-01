/-
Two local gates, winding selection and endpoint reflection algebra.
The normalized character and the Hamiltonian interpretation are in the note.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WindingSelector

theorem exit_channels (x y : ℝ) :
    (1-x)+x*(1-y)=1-x*y := by ring

theorem unit_count (x y : ℝ) :
    x*y*(1-x)+x*y*x*(1-y)=1/4-(x*y-1/2)^2 := by ring

theorem gate_preserves_norm {x y : ℝ} (h : x^2+y^2=1) (a b : ℝ) :
    (x*a-y*b)^2+(y*a+x*b)^2=a^2+b^2 := by
  linarith only [congrArg (fun t => t*(a^2+b^2)) h]

theorem last_bin (p : ℝ) (n : ℕ) :
    p^n*(1-p)+p^(n+1)=p^n := by rw [pow_succ]; ring

theorem conditional_bias {x y : ℝ} (h : x*y≠1) :
    1-x*y = (1-x)+x*(1-y) ∧
    ((1-x)*(1-y))/(1-x*y)*(1-x*y)=(1-x)*(1-y) := by
  constructor
  · ring
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

/-- A reflection with first row (-x,-y) and second row (-y,x). -/
def refl (x y a b : ℝ) : ℝ × ℝ := (-x*a-y*b,-y*a+x*b)

theorem reflection_squared {x y : ℝ} (h : x^2+y^2=1) (a b : ℝ) :
    refl x y (refl x y a b).1 (refl x y a b).2=(a,b) := by
  unfold refl
  apply Prod.ext
  · dsimp
    linarith only [congrArg (fun t => t*a) h]
  · dsimp
    linarith only [congrArg (fun t => t*b) h]

theorem reflection_pair (x y u v a b : ℝ) :
    refl x y (refl u v a b).1 (refl u v a b).2 =
    ((x*u+y*v)*a-(y*u-x*v)*b,(y*u-x*v)*a+(x*u+y*v)*b) := by
  unfold refl
  apply Prod.ext <;> dsimp <;> ring

theorem paired_unit {x y u v : ℝ} (hx : x^2+y^2=1) (hu : u^2+v^2=1) :
    (x*u+y*v)^2+(y*u-x*v)^2=1 := by
  calc
    _ = (x^2+y^2)*(u^2+v^2) := by ring
    _ = 1 := by rw [hx,hu,one_mul]

theorem radial_cancellation (x y u v s t : ℝ) :
    ((s*x)*(t*u)+(s*y)*(t*v),(s*y)*(t*u)-(s*x)*(t*v)) =
      (s*t*(x*u+y*v),s*t*(y*u-x*v)) := by
  apply Prod.ext <;> dsimp <;> ring

theorem Cayley_diagonal (x y : ℝ) :
    ((1-x)^2+y^2)-(1-x^2-y^2) =
    -x*((1-x)^2+y^2+(1-x^2-y^2))+(-y)*(-2*y) := by ring

theorem Cayley_cross (x y : ℝ) :
    -2*y = -x*(-2*y)-y*((1+x)^2+y^2+(1-x^2-y^2)) := by ring

theorem positive_distance {a : ℝ} (ha : 0<a) :
    (1+a)^2-(1-a)^2=4*a ∧ 0<4*a := by
  exact ⟨by ring, by positivity⟩

end UnifiedTheory.Audit.WindingSelector
