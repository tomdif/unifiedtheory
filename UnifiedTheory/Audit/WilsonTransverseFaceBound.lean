/-
  Finite steps in WILSON_TRANSVERSE_FACE_BOUND.md.
  The Gaussian and Wilson integral arguments are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonTransverseFaceBound
open Real Finset

theorem projection_floor {x y : ℝ} (hx : 3/5 ≤ x) (hy : y ≤ 1/4) :
    7/20 ≤ x-y := by linarith

theorem four_occurrences (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem normalization {a : ℝ} (ha : 0 < a) (x y z w : ℝ) :
    (a*x)*(a*y)*(a*z)*(a*w)/a^4 = x*y*z*w := by
  field_simp

theorem midpoint_square (x y z : ℝ) :
    (x-z)^2+(y-z)^2 = (x-y)^2/2+2*(z-(x+y)/2)^2 := by ring

theorem opposite_noise {x y z e : ℝ} (h : 2*z = x+y+e) :
    2*z-x=y+e ∧ 2*z-y=x+e := by constructor <;> linarith

theorem mean_signs (x y : ℝ) :
    (x-y)/2-(y-x)/2=x-y ∧ (x-y)/2+(y-x)/2=0 := by
  constructor <;> ring

theorem pair_lipschitz {u v L : ℝ} (h : |u| ≤ L) (g : |v| ≤ L) :
    |(u+v)/2| ≤ L := by
  rw [abs_le] at *
  constructor <;> linarith

theorem rotation {s c : ℝ} (h : s^2+c^2=1) (x y : ℝ) :
    (c*x+s*y)^2+(-s*x+c*y)^2=x^2+y^2 := by
  linear_combination (x^2+y^2)*h

theorem concentration_constant (p a q b : ℝ) :
    (p/2)^2*(16*a*q)/(2*b) = 2*p^2*a*q/b := by ring

theorem row_bound {x y z k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    (h : x^2 ≤ y*z) (hu : y ≤ k) (hv : z ≤ k) : x ≤ k := by
  have h1 := mul_le_mul_of_nonneg_left hv hy
  have h2 := mul_le_mul_of_nonneg_right hu hk
  nlinarith only [h,h1,h2,hk]

theorem entropy_gradient {q d c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (h : b/(2*c)*q ≤ d+c/b*(b/(2*c))^2*q) :
    q ≤ 4*c/b*d := by
  field_simp at h ⊢
  linarith

theorem average_square {α : Type} (s : Finset α) (f : α → ℝ) (a : ℝ)
    (h : ∑ i ∈ s, f i = s.card*a) :
    s.card*a^2 ≤ ∑ i ∈ s, (f i)^2 := by
  have ht : 0 ≤ ∑ i ∈ s, (f i-a)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    h, sum_const, nsmul_eq_mul] at ht
  linarith

theorem local_average (x y w : ℝ) :
    (x-w)^2 ≤ 2*(x-y)^2+2*(y-w)^2 := by
  linarith only [sq_nonneg (x-2*y+w)]

end UnifiedTheory.Audit.WilsonTransverseFaceBound
