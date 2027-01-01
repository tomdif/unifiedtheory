/-
Selected arithmetic for WILSON_DYADIC_MOMENTUM.md.
Analytic comparison, probability measures, and the physical hypotheses are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonDyadicMomentum

theorem area_loss {x y : ℝ} (hx : 1 < x) (hy : x ≤ y) :
    1-1/x ≤ ((x-1)/(y-1))*y/x ∧ ((x-1)/(y-1))*y/x ≤ 1 := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y-1 := by linarith
  constructor <;> field_simp <;> nlinarith

theorem restore_linear {x y d h : ℝ} (hd : x-1=d*(y-1)) :
    x*h = d*(y*h)+(1-d)*h := by
  linarith only [congrArg (fun a : ℝ => a*h) hd]

theorem marked_increment {a b X Y v : ℝ} (h : a-b ≤ X-Y)
    (hy : X ≤ (1+v)*Y) : a ≤ b+v*Y := by linarith

theorem probability_transport {A B X Y r e : ℝ} 
    (hr : 0 ≤ r) (he : 0 ≤ e) (ha : A ≤ 2*B+e*Y)
    (hb : B ≤ r*Y) (hy : Y ≤ 2*X) :
    A ≤ (4*r+2*e)*X := by
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*r+e by positivity)]

theorem knot_old {T L : ℝ} (h : 0 < T) :
    (L/(2*T))*T - L/2 = 0 ∧ (L/(2*T))*T + L/2 = L := by
  constructor <;> field_simp <;> ring

theorem knot_new {T L : ℝ} (h : 0 < T) :
    (L/(4*T))*(2*T)=L/2 ∧ T+T=2*T := by
  constructor <;> field_simp <;> ring

theorem bad_residue {d a b : ℝ} (h : 8*a ≤ d^2*b) : a ≤ d^2*b/8 := by linarith

theorem loop_closure {j i k d : ℝ} (hj : 0 < j)
    (hd : d/2=(j+1)^2*i+j*(j+1)+j^2*k) :
    ((j+1)/j)*(d-2*i*(j+1))-2*(j+1)-2*k*j = d := by
  field_simp
  linarith only [hd]

theorem loop_length {j i k d : ℝ} (hj : 0 < j) (hi : 0 ≤ i)
    (hd : d/2=(j+1)^2*i+j*(j+1)+j^2*k) :
    2*j^2*(i+k) ≤ d := by
  linarith only [hd, mul_nonneg (show 0 ≤ 2*j+1 by positivity) hi,
     show 0 ≤ j*(j+1) by positivity]

theorem return_shift {j : ℝ} (hj : 0 < j) :
    (j+1)/((j+1)/j)=j := by field_simp

theorem exceptional_budget {j m d : ℝ} (hj : 1 ≤ j) (hm : 0 ≤ m)
    (hd : 100*m*j^2 ≤ d) : 50*m*j*(j+1) ≤ d := by
  linarith only [hd, mul_nonneg (show 0 ≤ m*j by positivity) (show 0 ≤ j-1 by linarith)]

theorem alternating_pair {a b u v : ℝ} (hb : b ≤ 1)
    (hu : 0 ≤ u) (hv : v ≤ u) :
    u*a-v*b ≤ u*|a-b|+(u-v) := by
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (a-b)) hu,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hv)]

theorem doubling_residue (d j : ℤ) :
    d*(2*j+1)=2*d*j+d := by ring

theorem unique_half {p d j k : ℤ} (hp : p=d*(2*j+1)) (hd : d ≠ 0) :
    p ≠ (2*d)*k := by
  intro he
  have h : d*(2*j+1)=d*(2*k) := by rw [← hp, he]; ring
  have h' := mul_left_cancel₀ hd h
  omega

theorem dyadic_series_step {r a b c : ℝ} (h : (1-r)*b=1)
    (g : (1-r)*a=r*b) :
    (c*b+a)-r*((c+1)*b+a) = c := by
  linarith only [g,congrArg (fun z : ℝ => z*c) h]

theorem cube_order {D t A B C e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : 0 ≤ e) (ha : t*D-e ≤ A) (hb : t*A-e ≤ B) (hc : t*B-e ≤ C) :
    t^3*D-3*e ≤ C := by
  linarith only [hc,mul_le_mul_of_nonneg_left hb ht,
    mul_le_mul_of_nonneg_left ha (sq_nonneg t),
    mul_le_mul_of_nonneg_right ht' he,
    mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) he]

theorem return_clock {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    (y*((y-1)/(x-1))^3)*((x-1)/(y-1))^3=y := by
  have hx' : 0 < x-1 := by linarith
  have hy' : 0 < y-1 := by linarith
  field_simp

theorem neutral_share {Z A M R e : ℝ} (he : 0 ≤ e)
    (hZ : Z ≤ 8*A) (hM : M ≤ e*Z) (hR : R ≤ M) :
    R ≤ 8*e*A := by
  linarith only [hR,hM,mul_le_mul_of_nonneg_left hZ he]

theorem thermal_exit {A X R e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/16)
    (h : A=X+R) (hr : R ≤ 8*e*A) (hx : X ≤ 1+e) :
    A-1 ≤ 18*e := by
  have hb : 0 < 1-8*e := by linarith
  apply le_of_mul_le_mul_left _ hb
  linarith only [h, hr, hx, mul_le_mul_of_nonneg_right he' he]

theorem final_cost : (16:ℝ)/30 < 1 ∧ (1:ℝ)/20 < 4/30 := by norm_num

end UnifiedTheory.Audit.WilsonDyadicMomentum

