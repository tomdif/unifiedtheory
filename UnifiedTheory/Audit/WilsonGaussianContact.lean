/-
Finite computations for WILSON_GAUSSIAN_CONTACT.md. The geometry,
Gaussian forest expansion and infinite series are treated in the note.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonGaussianContact

/-- Cauchy bound used to charge the Hermite polynomial once. -/
theorem density_cs {ι : Type*} (s : Finset ι) (p u v : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i*u i*v i)^2 ≤
      (∑ i ∈ s, p i*u i^2) * ∑ i ∈ s, p i*v i^2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s ?_ ?_ ?_
  · exact fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  · exact fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  · intros
    ring

theorem moment_step (x a M p n y : ℝ) (h : x ≤ 3*a*p*y + 3*M*n*y) :
    x ≤ (3*a*p+3*M*n)*y := by linarith

theorem factor_average (a p M : ℝ) (hp : 0 < p) (hm : 0 ≤ M) :
    (3*a*p + 3*M*((6*p-1)/2))/p ≤ 3*a+9*M := by
  rw [div_le_iff₀ hp]
  linarith

theorem links_per_cell :
    (64:ℕ)-15=49 ∧ 64*9=576 ∧ 9*(6+1)=63 ∧ 4*64=256 := by norm_num

theorem projection_floor (h q x : ℝ)
    (hq : 0 ≤ x) (he : x ≤ 576*q) (hb : 1/100000 ≤ h) :
    x/100000000 ≤ h*q := by
  have hq' : 0 ≤ q := by linarith
  linarith [mul_le_mul_of_nonneg_right hb hq']

theorem tree_growth (w t : ℝ) (ht : t ≤ (27/4)*w) :
    t*(1/2) ≤ (1+1/2)^3*w := by linarith

theorem tail_crossover :
    20*(22:ℝ)/100 < 461/100 ∧ 461/100 < 21*(22:ℝ)/100 := by norm_num

theorem geometric_start (D T b : ℝ) (hb : 0 < b) (hr : T*D < b) :
    (D/b)^2*T/(1-T*(D/b)) = D^2*T/(b*(b-T*D)) := by
  have hp : 0 < 1-T*(D/b) := by
    rw [← mul_div_assoc]
    exact sub_pos.mpr ((div_lt_one hb).mpr hr)
  have h := sub_pos.mpr hr
  field_simp

theorem density_split (x y z c : ℝ) (h : x^2 ≤ y*z)
    (hz : 0 ≤ z) (hc : y ≤ c) : x^2 ≤ c*z :=
  le_trans h (mul_le_mul_of_nonneg_right hc hz)

theorem response_budget (q s t : ℝ) (hq : 0 ≤ q)
    (hu : s ≤ t) (h : q*t ≤ 1/4) :
    q*s ≤ 1/4 := le_trans (mul_le_mul_of_nonneg_left hu hq) h

theorem numerical_kp :
    (10:ℝ)*77^4=351530410 ∧
    351530410*8*10^15 < (10:ℝ)^26/4 ∧
    351530410*25*10^206 < (10:ℝ)^230/4 := by norm_num

theorem two_derivatives (d a b M : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : d*(a*b) ≤ M) : d ≤ M/a/b := by
  rw [le_div_iff₀ hb, le_div_iff₀ ha]
  linarith

theorem coincident_derivatives (d M : ℝ)
    (h : d*(1/20)^2 ≤ 2*M) : d ≤ 800*M := by linarith

end UnifiedTheory.Audit.WilsonGaussianContact

