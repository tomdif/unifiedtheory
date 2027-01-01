/-
Mixed response and the marker rotation in SHAPE_CLOCK_CONNECTION.md.
Positive widths v and w, horizontal difference b = u_dest - u_source.
The oscillator integral, the identification of the frames and the
existence of a spacetime metric are not assumed conclusions of this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ShapeClockConnection

def den (a b : ℝ) := a^2 + b^2
def edge (a b : ℝ) := -Real.log (den a b) / 2

theorem edge_du {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => edge a (b-t)) (b / den a b) 0 := by
  have nz : a^2 + (b-0)^2 ≠ 0 := by positivity
  have h := (((hasDerivAt_id' (0:ℝ)).const_sub b).fun_pow 2).const_add (a^2)
  convert ((h.log nz).neg.div_const 2) using 1
  unfold den
  ring

theorem edge_dv {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => edge t b) (-a / den a b) a := by
  have nz : a^2+b^2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id' a).fun_pow 2).add_const (b^2)
  convert ((h.log nz).neg.div_const 2) using 1
  unfold den
  ring

/-- The four mixed derivatives of the nonseparable part of log h.
Rows use the destination u,v, columns the source u,v. -/
theorem mixed {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => t / den a t) ((a^2-b^2)/(den a b)^2) b ∧
    HasDerivAt (fun t => -a / den a t) (2*a*b/(den a b)^2) b ∧
    HasDerivAt (fun t => b / den t b) (-(2*a*b)/(den a b)^2) a ∧
    HasDerivAt (fun t => -t / den t b) ((a^2-b^2)/(den a b)^2) a := by
  have nz : a^2+b^2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id' b).fun_pow 2).const_add (a^2)
  have k := ((hasDerivAt_id' a).fun_pow 2).add_const (b^2)
  unfold den
  refine ⟨?_,?_,?_,?_⟩
  · convert (hasDerivAt_id' b).fun_div h nz using 1
    ring
  · convert (hasDerivAt_const b (-a)).fun_div h nz using 1
    ring
  · convert (hasDerivAt_const a b).fun_div k nz using 1
    ring
  · convert (hasDerivAt_id' a).neg.fun_div k nz using 1
    simp only [Pi.neg_apply]
    ring

def atten (v w b : ℝ) := 4*v*w/den (v+w) b

theorem overlap_range {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (b : ℝ) :
    0 < atten v w b ∧ atten v w b ≤ 1 := by
  unfold atten den
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < (v+w)^2+b^2)).mpr
    nlinarith [sq_nonneg (v-w),sq_nonneg b]

theorem unit_link {a b : ℝ} (ha : 0 < a) :
    (a/Real.sqrt (den a b))^2 + (-b/Real.sqrt (den a b))^2 = 1 := by
  have hd : 0 < den a b := by unfold den; positivity
  rw [div_pow,div_pow,Real.sq_sqrt hd.le,← add_div,neg_sq]
  exact div_self hd.ne'

/-- Exact, finite separation film rule. The nonzero common attenuation
is kept on both sides. The normalized mixed response squares the phase. -/
theorem doubled_response {v w b : ℝ} (hv : 0 < v) (hw : 0 < w) :
    let a := v+w
    let d := den a b
    let x := a/Real.sqrt d
    let y := -b/Real.sqrt d
    4*v*w*((a^2-b^2)/d^2) = atten v w b*(x^2-y^2) ∧
    4*v*w*(-(2*a*b)/d^2) = atten v w b*(2*x*y) := by
  have hd : 0 < den (v+w) b := by unfold den; positivity
  dsimp only
  unfold atten
  constructor
  · rw [div_pow,div_pow,Real.sq_sqrt hd.le]
    ring
  · rw [mul_assoc (2:ℝ) (_ / _) _,div_mul_div_comm,← sq,Real.sq_sqrt hd.le]
    ring

/-- If M = [[a,b],[c,d]] has determinant one, multiplying this
candidate rotation numerator by I + Mᵀ M gives ‖(a+d,c-b)‖² M.
This identifies the Gaussian first-excitation integral. -/
theorem whiten {a b c d : ℝ} (det : a*d-b*c=1) :
    let u := a+d
    let v := c-b
    let x := 1+a^2+c^2
    let y := a*b+c*d
    let z := 1+b^2+d^2
    (u*x-v*y = (u^2+v^2)*a) ∧ (u*y-v*z = (u^2+v^2)*b) ∧
    (v*x+u*y = (u^2+v^2)*c) ∧ (v*y+u*z = (u^2+v^2)*d) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [congrArg (fun t => a*t) det,congrArg (fun t => b*t) det,
      congrArg (fun t => c*t) det,congrArg (fun t => d*t) det]

theorem gram_det {a b c d : ℝ} (det : a*d-b*c=1) :
    (1+a^2+c^2)*(1+b^2+d^2)-(a*b+c*d)^2 = (a+d)^2+(c-b)^2 := by
  linarith only [det,congrArg (fun t => t^2) det]

theorem vertical_rotation {u v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun w => -u/(2*w)) (u/(2*v^2)) v := by
  convert (hasDerivAt_const v (-u)).fun_div
    ((hasDerivAt_id' v).const_mul 2) (by positivity) using 1
  ring

/-- A=(0,1), B=(3/2,1), C=(0,2), A->B->C->A. -/
theorem triangle :
    let r := Real.sqrt 5
    let x := (4/5)*(2/r) - (-3/5)*(1/r)
    let y := (4/5)*(1/r) + (-3/5)*(2/r)
    x^2-y^2 = 117/125 ∧ 2*x*y = -44/125 ∧ y < 0 := by
  have e : Real.sqrt 5 ^2=5 := Real.sq_sqrt (by norm_num)
  have p : 0 < Real.sqrt 5 := by positivity
  dsimp only
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith only [e]
  · field_simp
    nlinarith only [e]
  · field_simp
    norm_num

/-- The vertical metric scale contributes equally to both diagonals.
In a transported orthonormal frame, its whole symmetric part cancels. -/
theorem split_velocity (l a b c d : ℝ) :
    a+l - ((a+l)+(a+l))/2 = 0 ∧
    d+l - ((d+l)+(d+l))/2 = 0 ∧
    c-(b+c)/2 = (c-b)/2 ∧ b-(c+b)/2 = -(c-b)/2 := by
  constructor
  · ring
  refine ⟨?_,?_,?_⟩ <;> ring

/-- Vacuum constraint diagnostic. X=(a,b), Y=(c,d) are the time
and space tangent vectors. The sign of F depends on orientation. -/
theorem constraint_identity (a b c d t : ℝ) :
    let E := t*(a^2+b^2+c^2+d^2)
    let M := 2*t*(a*c+b*d)
    let F := (a*d-b*c)/2
    E^2-M^2 = (t*(a^2+b^2-c^2-d^2))^2+16*t^2*F^2 := by
  dsimp only
  ring

theorem constraint_bound (a b c d t : ℝ) :
    16*t^2*((a*d-b*c)/2)^2 ≤
    (t*(a^2+b^2+c^2+d^2))^2-(2*t*(a*c+b*d))^2 := by
  rw [constraint_identity]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A field pulled back from one pair of shape coordinates has
vanishing four-dimensional Pfaffian, for any scalar multiplier. -/
theorem simple_curl (a b c d e f g h k : ℝ) :
    (k*(a*f-b*e))*(k*(c*h-d*g)) -
    (k*(a*g-c*e))*(k*(b*h-d*f)) +
    (k*(a*h-d*e))*(k*(b*g-c*f)) = 0 := by ring

end UnifiedTheory.Audit.ShapeClockConnection
