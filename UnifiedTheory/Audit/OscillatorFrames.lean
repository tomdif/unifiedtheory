/-
Coordinate proof of the endpoint identities for determinant-one shapes.
The coordinates a,b,c,d of M may be in arbitrary endpoint frames.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.OscillatorFrames

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def tr (X : Mat) : Mat := ⟨X.a,X.c,X.b,X.d⟩
def det (X : Mat) : ℝ := X.a*X.d-X.b*X.c
def adj (X : Mat) : Mat := ⟨X.d,-X.b,-X.c,X.a⟩
def mul (X Y : Mat) : Mat :=
  ⟨X.a*Y.a+X.b*Y.c,X.a*Y.b+X.b*Y.d,X.c*Y.a+X.d*Y.c,X.c*Y.b+X.d*Y.d⟩
def add (X Y : Mat) : Mat := ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.d+Y.d⟩
def sc (r : ℝ) (X : Mat) : Mat := ⟨r*X.a,r*X.b,r*X.c,r*X.d⟩
def unit : Mat := ⟨1,0,0,1⟩
def rot (x y : ℝ) : Mat := ⟨x,-y,y,x⟩
def symm (x y z : ℝ) : Mat := ⟨x,y,y,z⟩
def lap (A B : Mat) (h : ℝ) := sc (h/2) (add A B)
def action (S : Mat) (x y : ℝ) := (S.a*x+S.b*y,S.c*x+S.d*y)

theorem inverse (X : Mat) : mul (adj X) X = sc (det X) unit := by
  unfold mul adj sc det unit
  congr 1 <;> ring

theorem inverse_mean (A B : Mat) (h : ℝ) :
    adj (lap A B h) = lap (adj A) (adj B) h := by
  unfold lap sc add adj
  congr 1 <;> ring

theorem midpoint_det (A B : Mat) (h : ℝ) (e : h^2*det (add A B)=4) :
    det (lap A B h) = 1 := by
  unfold lap sc det
  unfold det at e
  linarith

/-- Polarization of Cayley-Hamilton in two dimensions, both block orders. -/
theorem anticommutator (A B : Mat) :
    add (mul (adj A) B) (mul (adj B) A) =
      sc (det (add A B) - det A - det B) unit ∧
    add (mul A (adj B)) (mul B (adj A)) =
      sc (det (add A B) - det A - det B) unit := by
  unfold mul sc det adj add unit
  constructor <;> congr 1 <;> ring

theorem relative_frame (X : Mat) (h : ℝ) :
    lap X (tr (adj X)) h = rot (h/2*(X.a+X.d)) (h/2*(X.c-X.b)) := by
  unfold lap sc add tr adj rot
  congr 1 <;> ring

theorem norm_formula (X : Mat) (d : det X = 1) :
    det (add unit (mul (tr X) X)) = (X.a+X.d)^2+(X.c-X.b)^2 := by
  unfold det add unit mul tr
  unfold det at d
  linarith only [congrArg (fun t => (t-1)^2) d]

theorem unit_circle (X : Mat) (h : ℝ) (d : det X=1)
    (e : h^2*det (add unit (mul (tr X) X))=4) :
    (h/2*(X.a+X.d))^2+(h/2*(X.c-X.b))^2=1 := by
  rw [norm_formula X d] at e
  linarith only [e]

/-- The balanced q and p coupling is unchanged by common free evolution. -/
theorem number_symmetry (a b c d x s : ℝ) (p : x^2+s^2=1) :
    (x*a+s*b)*(x*c+s*d)+(-s*a+x*b)*(-s*c+x*d)=a*c+b*d := by
  linarith only [congrArg (fun t => (a*c+b*d)*t) p]

theorem unequal_weights (u v : ℝ) :
    (∀ a b c d : ℝ, u*a*c+v*b*d = u*b*d+v*(-a)*(-c)) ↔ u=v := by
  constructor
  · intro h
    simpa using h 1 0 1 0
  · intro h
    rw [h]
    intros
    ring

/-- Replacing a momentum mismatch by the normalized inverse transpose. -/
theorem balanced_average (X : Mat) (h : ℝ) :
    lap (tr (adj X)) X h = lap X (tr (adj X)) h := by
  unfold lap sc add
  congr 1 <;> ring

end UnifiedTheory.Audit.OscillatorFrames
