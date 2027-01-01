/-
Real coordinates for the radial shape constraint. The disk connection and
the quantized model in COLLECTIVE_SHAPE_MOTION.md are inputs to this reduction.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.CollectiveRadii

theorem radial_cross (x y s t : ℝ) : (s*x)*(t*y)-(s*y)*(t*x)=0 := by ring

theorem neighbor_product (a b s : ℝ) (hs : 0 < s) :
    (a*s)*(b/s)=a*b := by field_simp

def normSq (p c d : ℝ) := (1-p*c)^2+(p*d)^2

theorem norm_identity (p c d : ℝ) (h : c^2+d^2=1) :
    normSq p c d=1-2*p*c+p^2 := by
  unfold normSq
  linarith only [congrArg (fun a => p^2*a) h]

theorem phase_test (p q c d : ℝ) :
    (1-p*c)*(q*d)-(1-q*c)*(p*d)=(q-p)*d := by ring

theorem phase_injective {p q c d : ℝ} (hd : d ≠ 0)
    (h : (1-p*c)*(q*d)=(1-q*c)*(p*d)) : p=q := by
  have he := phase_test p q c d
  rw [h,sub_self] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hd)).symm

theorem motion_test (p c d v : ℝ) :
    (1-p*c)*(v*d)-(p*d)*(-v*c)=v*d := by ring

theorem scale_propagation {a b c : ℝ} (hab : a*b=1) (hbc : b*c=1) :
    a=c := by
  calc
    a = a*(b*c) := by rw [hbc,mul_one]
    _ = c := by rw [← mul_assoc,hab,one_mul]

theorem odd_closure {s : ℝ} (hs : 0 < s) (h : s*s=1) : s=1 := by
  have h' : (s-1)*(s+1)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (by linarith))

/-- Multiply the four squared overlaps. a,b are the two squared radii,
D is the common squared modulus of each interior denominator. -/
theorem cell_cost (a b D : ℝ) :
    (1-a)*((1-a)*(1-b)/D)*((1-b)*(1-a)/D)*(1-a)=
      ((1-a)^2*(1-b)/D)^2 := by ring

theorem cost_cube {a b D : ℝ} (hd : 0 < D) :
    ((1-a)^2*(1-b)/D)^3=(1-a)^6*(1-b)^3*(D^3)⁻¹ := by
  field_simp

/-- The scalar cost changes with radius. -/
theorem unequal_factors {k s : ℝ} (hk : 0 < k) (hs : 1 < s) (ha : k*s < 1) :
    (1-k*s)^2*(1-k/s) < (1-k/s)^2*(1-k*s) := by
  have hs0 : 0 < s := by linarith
  have hu : k/s < k*s := by
    rw [div_lt_iff₀ hs0]
    exact lt_trans (show k < k*s by nlinarith) (lt_mul_of_one_lt_right (by positivity) hs)
  have hpos : 0 < (1-k*s)*(1-k/s)*(k*s-k/s) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith only [hpos]

end UnifiedTheory.Audit.CollectiveRadii
