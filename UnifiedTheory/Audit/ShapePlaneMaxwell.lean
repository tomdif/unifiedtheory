/-
Algebra of pullback fields and the missing vacuum directions.
No variational principle or continuum dynamics is assumed to follow from this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ShapePlaneMaxwell

variable {I : Type}

def blade (a b : I → ℝ) (i j : I) := a i*b j - b i*a j
def pair (a b c d : I → ℝ) (i j : I) := blade a b i j + blade c d i j
def pf (F : I → I → ℝ) (i j k l : I) :=
  F i j*F k l - F i k*F j l + F i l*F j k

theorem single (a b : I → ℝ) (i j k l : I) : pf (blade a b) i j k l = 0 := by
  unfold pf blade
  ring

theorem full_example (e f : ℝ) :
    pf (pair (fun i : Fin 4 => if i=0 then e else 0) (fun i => if i=1 then 1 else 0)
      (fun i => if i=2 then f else 0) (fun i => if i=3 then 1 else 0)) 0 1 2 3 = e*f := by
  norm_num [pf,pair,blade,
    show (0 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide]

def minor (a b c : I → ℝ) (i j k : I) :=
  a i * blade b c j k - a j * blade b c i k + a k * blade b c i j

/-- All 3 by 3 minors of the four gradients vanish on the flat locus.
This is a statement about the rank at the vacuum, not the rank of F nearby. -/
theorem vacuum_minors (a b c d : I → ℝ)
    (h : ∀ i j, pair a b c d i j = 0) (i j k : I) :
    minor a b c i j k = 0 ∧ minor a b d i j k = 0 ∧
    minor a c d i j k = 0 ∧ minor b c d i j k = 0 := by
  have aux (v : I → ℝ) :
      v i * pair a b c d j k - v j * pair a b c d i k +
      v k * pair a b c d i j = 0 := by simp [h]
  unfold minor blade
  unfold pair blade at aux
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aux c]
  · linarith only [aux d]
  · linarith only [aux a]
  · linarith only [aux b]

/-- Directional contraction after varying both pairs. -/
theorem contraction (a b c d : I → ℝ) (i j k l : I) (x y z w : ℝ)
    (h : ∀ v ∈ [a,b,c,d], x*v i + y*v j + z*v k + w*v l = 0) (m : I) :
    x*pair a b c d m i + y*pair a b c d m j +
    z*pair a b c d m k + w*pair a b c d m l = 0 := by
  unfold pair blade
  linarith only [congrArg (fun t => a m*t) (h b (by simp)),
    congrArg (fun t => b m*t) (h a (by simp)),
    congrArg (fun t => c m*t) (h d (by simp)),
    congrArg (fun t => d m*t) (h c (by simp))]

/-- For the antisymmetric 4 by 4 with E=(a,b,c), B=(d,e,f), every
component of a current in its kernel is killed by the Pfaffian. -/
theorem maxwell_on_full_rank {a b c d e f x y z w : ℝ}
    (p : a*d+b*e+c*f ≠ 0)
    (h0 : a*y+b*z+c*w = 0) (h1 : -a*x+f*z-e*w = 0)
    (h2 : -b*x-f*y+d*w = 0) (h3 : -c*x+e*y-d*z = 0) :
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by
  have u (r : ℝ) (q : (a*d+b*e+c*f)*r=0) := (mul_eq_zero.mp q).resolve_left p
  refine ⟨u _ ?_,u _ ?_,u _ ?_,u _ ?_⟩
  · linarith only [congrArg (d*·) h1,congrArg (e*·) h2,congrArg (f*·) h3]
  · linarith only [congrArg (d*·) h0,congrArg (c*·) h2,congrArg (b*·) h3]
  · linarith only [congrArg (e*·) h0,congrArg (c*·) h1,congrArg (a*·) h3]
  · linarith only [congrArg (f*·) h0,congrArg (b*·) h1,congrArg (a*·) h2]

/-- Any six prescribed components are an algebraic sum of two simple
forms on this chart. Permute axes to use another nonzero pivot. -/
theorem two_blades (a b c d e f : ℝ) (ha : a ≠ 0) :
    let r := fun i : Fin 4 => if i=0 then 1 else if i=1 then 0 else
      if i=2 then -f/a else e/a
    let s := fun i : Fin 4 => if i=0 then 0 else if i=1 then a else
      if i=2 then b else c
    let u := fun i : Fin 4 => if i=2 then 1 else (0:ℝ)
    let v := fun i : Fin 4 => if i=3 then (a*d+b*e+c*f)/a else 0
    let F := pair r s u v
    F 0 1 = a ∧ F 0 2 = b ∧ F 0 3 = c ∧ F 2 3 = d ∧ F 3 1 = e ∧ F 1 2 = f := by
  norm_num [pair,blade,
    show (0 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide]
  repeat' constructor
  all_goals field_simp
  all_goals ring

/-- An exact on-shell jet for the product shape wave equation. -/
theorem wave_jet {v s : ℝ} (hv : 0 < v) (h : v^2-s^2=1) :
    -v+(1+s^2)/v = 0 ∧ -(v^2-2*s^2)/(2*v^3) = (v^2-2)/(2*v^3) := by
  constructor
  · field_simp
    linarith
  · congr 1
    linarith

theorem electric_magnetic_test :
    let v := (5:ℝ)/4
    let s := (3:ℝ)/4
    v^2-s^2=1 ∧ s/(2*v^2)*(1/2)=3/25 ∧ (v^2-2)/(2*v^3)= -14/125 := by
  norm_num

/-- Product of electric and magnetic stiffness equals one exactly when
the two-clock test gives the ordinary momentum flux on all states. -/
theorem clock_product (E B : ℝ) :
    (∀ a b c d : ℝ, E*a*(B*d)-E*b*(B*c)=a*d-b*c) ↔ E*B=1 := by
  constructor
  · intro h
    simpa using h 1 0 0 1
  · intro h a b c d
    linarith only [congrArg (fun t => t*(a*d-b*c)) h]

end UnifiedTheory.Audit.ShapePlaneMaxwell
