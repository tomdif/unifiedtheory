import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite identities for WILSON_ISOTROPIC_REFERENCE. -/
namespace UnifiedTheory.Audit.WilsonIsotropicReference

theorem isotropic_pole (z : ℝ) (hz : z ≠ 0) (hr : 1-z ≠ 0) :
    ((1-z)^2/(4*z)+z^2/(4*(1-z)))/4 =
    1/(4*(4*z*(1-z))) - 3/16 := by
  field_simp
  ring

theorem plane_pole (z : ℝ) (hz : z ≠ 0) (hr : 1-z ≠ 0) :
    (1/(4*z)+1/(4*(1-z)))/4 = 1/(4*(4*z*(1-z))) := by
  field_simp
  ring

theorem affine_step (a c z : ℝ) :
    1/12 - 3/16 + ((1-z)^2*(a+c*z)+z^2*(a+c*(1-z)))/4 =
    -5/48 + a/4+(-a/8+c/16)*(4*z*(1-z)) := by ring

theorem iterated_a (x : ℝ) :
    -5/48+(-5/36*(1-x))/4 = -5/36*(1-x/4) := by ring

theorem iterated_c (x y : ℝ) :
    -(-5/36*(1-x))/8+(1/54-5/54*x+2/27*y)/16 =
    1/54-5/54*(x/4)+2/27*(y/16) := by ring

theorem iterated_plane (x : ℝ) :
    1/12 + (1-x)/6/2 = (1-x/2)/6 := by ring

theorem first_inverse (s : ℝ) (hs : s ≠ 0) :
    4*s*(1/(4*s)-5/48) = 1-5*s/12 := by
  field_simp
  ring

theorem fixed_inverse (s : ℝ) (hs : s ≠ 0) :
    4*s*(1/(4*s)-5/36+s/54)=(1-s/3)*(1-2*s/9) := by
  field_simp
  ring

theorem partial_fractions (s : ℝ) :
    4*s=36*((1-2*s/9)-(1-s/3)) := by ring

theorem iso_discrepancy (d r : ℝ) (hp : 48/7-4*d ≤ r) (hq : 2*d-48/19 ≤ r) :
    80/133 ≤ r := by linarith

theorem plane_discrepancy (d r : ℝ) (hp : 4*d-3 ≤ r) (hq : 12/7-2*d ≤ r) :
    1/7 ≤ r := by linarith

theorem wrap_term (n l j : ℝ) :
    (n-j*l)^2-(n-(j+1)*l)^2 = 2*l*(n-(j+1/2)*l) := by ring

theorem four_cycle :
    -((-12:ℝ)/7+2*(60/133))=108/133 := by norm_num

theorem six_cycle :
    -((-5576:ℝ)/3311+4*(760/3311)+9/2*(-200/3311))=3436/3311 := by norm_num

theorem rectangle_split : ((3436:ℝ)/3311-108/133)/2=7100/62909 := by norm_num

theorem quarter_flux : (-(1:ℝ))/4+1/2-1/4=0 := by norm_num

theorem rare_comparison (b c : ℝ) (hc : c ≤ b^2/6) :
    -b^2/2+c ≤ -b^2/3 := by linarith

end UnifiedTheory.Audit.WilsonIsotropicReference
