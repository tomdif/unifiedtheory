/-
  Scalar identities for matching invariant masses and carrying them between directions.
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
namespace UnifiedTheory.Audit.WilsonClockMassBounds
open Finset
open scoped RealInnerProductSpace


theorem mass_nonneg (a b : ℝ) (h : |b| ≤ a) :
    0 ≤ a^2-b^2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg b) h 2
  rw [sq_abs] at h1
  linarith

theorem normalized_axial (E p D q m : ℝ)
    (h : 2*(E^2-p^2)=D^2-q^2)
    (hm : E^2-p^2=m^2) : D^2=2*m^2+q^2 := by
  linarith

theorem normalized_diagonal (E p D q m : ℝ)
    (h : 2*(D^2-q^2)=(2*E)^2-(2*p)^2)
    (hm : D^2-q^2=2*m^2) : E^2=m^2+p^2 := by
  linarith

theorem spectator_mass_match (E p D q s : ℝ)
    (h : 2*(E^2-p^2)=D^2-q^2) :
    E^2-p^2-s=(D^2-q^2)/2-s := by
  linarith

theorem signed_lift_even (x : ℝ) (n : ℕ) :
    (x^(2*n)+(-x)^(2*n))/2=(x^2)^n := by
  rw [pow_mul, pow_mul, neg_sq]
  ring

theorem signed_lift_odd (x : ℝ) (n : ℕ) :
    (x^(2*n+1)+(-x)^(2*n+1))/2=0 := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
  ring

theorem squared_moment (X Y : ℝ) (n : ℕ) :
    (X^2-Y^2)^(n+1)=(X^2-Y^2)^n*X^2-(X^2-Y^2)^n*Y^2 := by
  rw [pow_succ]
  ring

theorem boost_parameter (c s a b : ℝ) (h : c^2-s^2=1) :
    (a*c+b*s)^2-(b*c+a*s)^2=a^2-b^2 := by
  calc
    _ = (a^2-b^2)*(c^2-s^2) := by ring
    _ = _ := by rw [h,mul_one]

theorem mass_from_parameter (c s m d : ℝ) (h : c^2-s^2=1)
    (hd : d^2=2) : (d*m*c)^2-(d*m*s)^2=2*m^2 := by
  calc
    _ = d^2*m^2*(c^2-s^2) := by ring
    _ = _ := by rw [hd,h]; ring

theorem null_identity (a u z : ℝ) (h : z^2=1) :
    (a*u)^2-(z*(a*u))^2=0 := by
  rw [mul_pow z, h]
  ring

theorem strict_overlap (u v e : ℝ) (he : 0 < e)
    (h : u ≤ v-2*e) (heq : v=u) : False := by
  linarith

theorem mass_preserved_after_shift (E p q r m s E' : ℝ)
    (h : E^2=m^2+p^2+q^2+r^2)
    (h' : E'^2-s^2=E^2-p^2) :
    E'^2=m^2+s^2+q^2+r^2 := by
  linarith

theorem three_axis_chain (E E1 E2 E3 p q r a b c m : ℝ)
    (h : E^2=m^2+p^2+q^2+r^2)
    (h1 : E1^2-a^2=E^2-p^2)
    (h2 : E2^2-b^2=E1^2-q^2)
    (h3 : E3^2-c^2=E2^2-r^2) : E3^2=m^2+a^2+b^2+c^2 := by
  linarith

theorem positive_witness (E m a b c : ℝ)
    (h : E^2=m^2+a^2+b^2+c^2) (he : 0 ≤ E) (ha : a ≠ 0) :
    0 < E := by
  nlinarith [sq_pos_of_ne_zero ha,sq_nonneg m,sq_nonneg b,sq_nonneg c]

theorem lightlike_iff (E p q s m : ℝ)
    (h : E^2=m^2+p^2+q^2+s^2) :
    E^2=p^2+q^2+s^2 ↔ m=0 := by
  constructor
  · intro he
    by_contra hm
    nlinarith [sq_pos_of_ne_zero hm]
  · intro hm
    rw [hm] at h
    linarith

theorem common_mass_bound (E P s m : ℝ) (h : E^2=m^2+P)
    (hs : 0 ≤ s) (he : s ≤ E) : s^2-P ≤ m^2 := by
  linarith [pow_le_pow_left₀ hs he 2]

end UnifiedTheory.Audit.WilsonClockMassBounds

