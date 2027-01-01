/-
  Coordinate and analytic bounds for one lightlike momentum.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonMellinClockBounds
open Finset
open scoped RealInnerProductSpace


theorem plus_ray_output (E p : ℝ) :
    ((E+p)+(E+p))/2=E+p ∧ ((E-p)+(p-E))/2=0 := by
  constructor <;> ring

theorem input_rotation (X Y d : ℝ) (hd : d^2=2) :
    d*(d*(X-Y)/2)/2=(X-Y)/2 := by
  nlinarith [congrArg (fun x : ℝ => x*(X-Y)) hd]

theorem positive_ray (E p : ℝ) (h : |p| ≤ E) :
    0 ≤ E+p ∧ 0 ≤ E-p := by
  rcases abs_le.mp h with ⟨h1,h2⟩
  constructor <;> linarith

theorem zero_ray_spectator (E p m s t : ℝ)
    (h : E^2-p^2=m^2+s^2+t^2) (hz : E+p=0) :
    m=0 ∧ s=0 ∧ t=0 := by
  have hh : m^2+s^2+t^2=0 := by
    nlinarith [congrArg (fun x : ℝ => x*(E-p)) hz]
  have hs := sq_nonneg s
  have ht := sq_nonneg t
  have hm := sq_nonneg m
  refine ⟨?_,?_,?_⟩
  · by_contra hne
    nlinarith [sq_pos_of_ne_zero hne]
  · by_contra hne
    nlinarith [sq_pos_of_ne_zero hne]
  · by_contra hne
    nlinarith [sq_pos_of_ne_zero hne]

theorem line_relation (E p m s t : ℝ)
    (h : E^2=m^2+p^2+s^2+t^2) :
    (E+p)*(E-p)=m^2+s^2+t^2 := by
  nlinarith

theorem real_kernel (a t : ℝ) (ha : 0 < a) :
    (a/(a^2+t^2))^2+(t/(a^2+t^2))^2=1/(a^2+t^2) := by
  field_simp

theorem chart_radius (R E z : ℝ) 
    (hE : 7*R/8 ≤ E) (hz : z ≤ R/16) : 14*z ≤ E := by
  linarith

theorem chart_square (E z : ℝ) (hE : 0 < E) (hz : 0 ≤ z)
    (h : 14*z ≤ E) : 2*E*z+z^2 < E^2/4 := by
  nlinarith [mul_le_mul_of_nonneg_left h hE.le,
    mul_le_mul_of_nonneg_left h hz, sq_pos_of_pos hE]

theorem chart_argument (E R z : ℝ)
    (h : R/2 ≤ E) (hz : z ≤ R/16) (he : 0 < E) :
    z/E ≤ 1/8 := by
  rw [div_le_iff₀ he]
  linarith

theorem radius_increment (x y a b : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : y^2-x^2=b^2-a^2) : (y-x)^2 ≤ (b-a)*(b+a) := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]

theorem energy_change (x y a b B : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (ha : a ≤ b) (hb : b ≤ B)
    (h : y^2-x^2=b^2-a^2) : (y-x)^2 ≤ 2*B*(b-a) := by
  have h1 := radius_increment x y a b hx hxy h
  nlinarith [mul_le_mul_of_nonneg_left (show b+a ≤ 2*B by linarith)
    (sub_nonneg.mpr ha)]

theorem radial_density_cost (r E f c : ℝ)
    (h : r ≤ E) (hf : 0 ≤ f)
    (hc : E^3*f ≤ c) : E*(E*r*f) ≤ c := by
  have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg E) hf)
  nlinarith

theorem spatial_even (p q h : ℝ) (hh : h=p^2+q^2) :
    h=(-p)^2+q^2 := by
  nlinarith

theorem one_zero_cost (t s m : ℝ) (hs : t ≠ s)
    (hm : 0 < m) : 0 < (t-s)^2*m := by
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)) hm

end UnifiedTheory.Audit.WilsonMellinClockBounds

