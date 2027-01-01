/-
Algebra for WILSON_WEAK_SEAM.md. The graph expansion, spectral and
conditional integral arguments are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonWeakSeam

theorem square_count (v : ℝ) : v*12/4=3*v := by ring

theorem walk_count {k v w : ℝ} (hk : 6 ≤ k) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v*6*w/(2*k) ≤ v*w/2 := by
  have h : 0 < k := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hv hw)]

theorem tree_second (k : ℝ) :
    4*k*5 + 4*k*(4*k-1)/2 = 18*k+8*k^2 := by ring

theorem tree_log_derivative {w z q : ℝ} (h : w = 1+z*w^5)
    (hd : q = z*w^5+5*z*w^4*q) (hm : w < 5/4) (hw : 1 ≤ w) :
    q/w=(w-1)/(5-4*w) := by
  have hw' : w ≠ 0 := by linarith
  have hw'' : 5-4*w ≠ 0 := by linarith
  rw [div_eq_div_iff hw' hw'']
  linarith only [congrArg (fun x => x*w) hd,congrArg (fun x => x*w) h,
    congrArg (fun x => x*q) h]

theorem attachment_derivative (k : ℝ) :
    (k+2)*(18*k+8*k^2)=36*k+34*k^2+8*k^3 := by ring

theorem mark_four (j : ℝ) :
    j*(j+1)^2 - 4*(j-1)*j^2 + 6*(j-2)*(j-1)^2 -
     4*(j-3)*(j-2)^2 + (j-4)*(j-3)^2 = 0 := by ring

theorem dominant_term :
    (4:ℝ)*4*3/4^4=3/16 ∧ (2:ℝ)*4*3/2^4=3/2 := by
  norm_num

theorem cube_cut (l c : ℝ) (hl : 0 < l) :
    (4*l)^3*(3/16)*(c/l)^4/4=3*c^4/l := by
  field_simp
  ring

theorem conditional_angle {X Y b d : ℝ}
    (hX : X ≤ b*d) (hY : Y ≤ b*d) (hX' : -b*d ≤ X) (hY' : -b*d ≤ Y) :
    X*Y ≤ (b*d)^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY'),
    mul_nonneg (sub_nonneg.mpr hX') (sub_nonneg.mpr hY)]

theorem covariance_cap {a b t : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : t^2 ≤ a*b) : 2*t ≤ a+b := by
  nlinarith [sq_nonneg (a-b)]

theorem compression {k r q m a : ℝ}
    (hk : r < k) (h₁ : k*q ≤ r*m+a) (h₂ : q=m) :
    m ≤ a/(k-r) := by
  rw [le_div_iff₀ (sub_pos.mpr hk)]
  subst q
  linarith only [h₁]

theorem conditional_gradient {w D z t v : ℝ}
    (h : w ≤ D+z*t) (ht : t ≤ v*D) (hz : 0 ≤ z) :
    w ≤ (1+z*v)*D := by
  linarith only [h,mul_le_mul_of_nonneg_left ht hz]

theorem projection_cost {w x y m b d : ℝ}
    (hx : x ≤ b) (hy : y ≤ m*d) (hw : w ≤ x+y) :
    w ≤ b+m*d := by linarith

theorem integrand (a b x : ℝ) :
    (a*x^3+b*x)^2=a^2*x^6+2*a*b*x^4+b^2*x^2 := by ring

theorem thermal_tail (a b c l : ℝ) (hl : 0 < l) :
    (a*l^3)^2*(c/l)^7/7+b^2*l*(c/l)^3/3 =
     a^2*c^7/(7*l)+b^2*c^3/(3*l^2) := by
  field_simp

theorem left_budget {theta angle h low : ℝ}
    (h₁ : low ≤ 2*(theta-h-angle)) : angle+h+low/2 ≤ theta := by
  linarith

end UnifiedTheory.Audit.WilsonWeakSeam
