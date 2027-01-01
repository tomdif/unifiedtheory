/-
Quadratic connection and quartic residue of the two shear directions.
The first identity retains the order of products in the oscillator algebra.
-/
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ShearClockAverage

theorem shear_square {R : Type*} [Ring R] (p m P M : R) :
    (p-m+P-M)^2 - (p+m-P-M)^2 =
      2*(p*P+P*p+m*M+M*m)-2*(p*m+m*p+P*M+M*P) := by
  noncomm_ring

theorem cubic_moments {R : Type*} [CommRing R] (w : R)
    (h : 1+w+w^2=0) :
    w^3=1 ∧ 1+w^2+w^4=0 ∧ 1+w^4+w^8=0 := by
  have t : w^3=1 := by
    rw [show w^3=1+(w-1)*(1+w+w^2) by ring,h,mul_zero,add_zero]
  have u : w^4=w := by rw [pow_succ,t,one_mul]
  have v : w^8=w^2 := by rw [show 8=4*2 from rfl,pow_mul,u]
  rw [u,v,show 1+w^2+w=1+w+w^2 by ring,h]
  exact ⟨t,rfl,rfl⟩

theorem quarter_alias {R : Type*} [Ring R] (w : R) (h : w^2 = -1) :
    w^4=1 := by rw [show 4=2*2 from rfl,pow_mul,h,neg_sq,one_pow]

def residue (p m : ℝ) := (p^2+p+m^2+m+2)/4

theorem diagonal (p m : ℝ) :
    ((p+1)*(p+2)+p*(p-1)+(m+1)*(m+2)+m*(m-1))/8 = residue p m := by
  unfold residue
  ring

theorem residue_bounds {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    (p+m)^2/8 + 1/2 ≤ residue p m ∧ residue p m ≤ ((p+m)^2+p+m+2)/4 := by
  unfold residue
  constructor
  · nlinarith [sq_nonneg (p-m)]
  · nlinarith [mul_nonneg hp hm]

theorem radial_channel (n : ℝ) :
    residue n n - n*(n-1)/4 - (n+1)*(n+2)/4 = 0 := by
  unfold residue
  ring

/-- The unsuppressed radial tower has a positive difference form. -/
theorem difference_form (w a b : ℝ) :
    w*a^2 - 2*w*a*b+w*b^2=w*(b-a)^2 := by ring

theorem ensemble_diagonal (a b c p m : ℝ) (h : a+b+c=1) :
    a*residue p m + b*residue p m + c*residue p m = residue p m := by
  rw [←add_mul,←add_mul,h,one_mul]

theorem thermal_mean (r : ℝ) :
    (2*(2*r^2+r)+2*r+2)/4 = r^2+r+1/2 := by ring

end UnifiedTheory.Audit.ShearClockAverage
