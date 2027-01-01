/-
Finite and scalar steps in sector comparison and gauge-invariant loop recovery.
Measure constructions, analytic limits and reconstruction hypotheses are external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonQuotientChecks

theorem neutral_cost (C N r : ℝ) (hr : 1/8 ≤ r) (hn : 0 ≤ N) (h : r*N ≤ C) :
    N ≤ 8*C := by nlinarith

theorem cross_identity (h l H L x y a b z u : ℝ) :
    (h*L)*(l*y*b)*(H*x*a*z*u) = (l*H)*(h*y*a*z*u)*(L*x*b) := by ring

theorem cross_bound (p q r x y u v : ℝ)
    (hr : 0 < r) (hp : r/4 ≤ |p|) (hq : |q| ≤ 1)
    (hu : 1/32 ≤ |u|) (hx : |x| ≤ 3*r/2)
    (h : p*y*u=q*x*v) : |y| ≤ 192* |v| := by
  have h' : |p| * |y| * |u|=|q| * |x| * |v| := by
    simpa only [abs_mul] using congrArg (fun t : ℝ => |t|) h
  have L : r/4* |y| * (1/32) ≤ |p| * |y| * |u| :=
    mul_le_mul (mul_le_mul_of_nonneg_right hp (abs_nonneg y)) hu
      (by norm_num) (by positivity)
  have R : |q| * |x| * |v| ≤ 1*(3*r/2)* |v| :=
    mul_le_mul_of_nonneg_right
        (mul_le_mul hq hx (abs_nonneg _) (by norm_num)) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem cross_error (a b x y d : ℝ) (ha : |a-x| ≤ d) (hb : |y-b| ≤ d)
    (h : |x| ≤ 192* |y|) (hn : 0 ≤ b) : a ≤ 192*b+193*d := by
  have h' : |y| ≤ |y-b|+|b| := by
    simpa using abs_add_le (y-b) b
  rw [abs_of_nonneg hn] at h'
  linarith [le_abs_self (a-x),le_abs_self x]

theorem eight_tail {ι : Type*} (J : Finset ι) (v : ι → ℝ) (b d : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : J.card=8)
    (hv : ∀ i ∈ J, v i ≤ 192*b+193*d) :
    (∑ i ∈ J, v i) ≤ 1600*(b+d) := by
  calc
    _ ≤ ∑ _i ∈ J, (192*b+193*d) := sum_le_sum hv
    _ ≤ _ := by rw [sum_const, hc, nsmul_eq_mul]; norm_num; linarith

theorem score_offset {ι : Type*} (J : Finset ι) (p s : ι → ℝ) (m : ℝ)
    (h : ∑ i ∈ J, p i*(s i-m) = 0) (hp : ∀ i ∈ J, 0 ≤ p i) :
    ∑ i ∈ J, p i*(s i-m)^2 ≤ ∑ i ∈ J, p i*(s i)^2 := by
  have k : ∑ i ∈ J, p i*(s i)^2 =
        (∑ i ∈ J, p i*(s i-m)^2) + 2*m*∑ i ∈ J, p i*(s i-m) +
             ∑ i ∈ J, p i*m^2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have b : 0 ≤ ∑ i ∈ J, p i*m^2 :=
    sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
  rw [h] at k
  linarith

theorem tilt_cost (a h m B : ℝ) (ha : a*B=5)
    (hB : 200 ≤ B) (hc : a*(h-m) ≤ 2.8) :
    h ≤ m+0.56*B := by
  have hp : 0 < a := by
    by_contra! h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' (by linarith : 0 ≤ B)]
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem tail_slack (B : ℝ) (hb : 200 ≤ B) :
    60-(3-64/27)*B ≤ -65 := by linarith

theorem iteration_constants :
    8/0.43 < (20:ℝ) ∧ 8300/0.43 < (20000:ℝ) ∧
    (10800000:ℝ)/0.43 < 30000000 ∧ (4:ℝ)*30000000/10^9 = 0.12 ∧
    (0.19:ℝ)<0.8/4 := by norm_num

theorem adjoint_inner (a b v : ℝ) :
    ((a*b+v)^2-(a*b-v)^2)/4=a*b*v := by ring

theorem trace_sign (x y v e : ℝ) (hx : e < |x|)
    (hy : |y-x| ≤ e) (hv : |v-x| ≤ e) : 0 < v*y := by
  obtain ⟨y₁,y₂⟩ := abs_le.mp hy
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  rcases lt_abs.mp hx with h|h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem orientation (a b c : ℝ) (h : c=a*b) :
    ∀ w : ℝ, c*w = a*w*b := by intro w; rw [h]; ring

theorem error_exponents (s : ℝ) (hs : 0 < s) :
    (1/s^64)/(1/s^12)^4=1/s^16 ∧
    (1/s^16)/(1/s^8)=1/s^8 ∧ s^4*(1/s^8)=1/s^4 := by
  constructor
  · field_simp
  constructor <;> field_simp

theorem least_mass (t m w : ℝ) (ht : t ≤ m) (hw : w < t/2) :
    m-2*|w-m| ≤ 0 := by linarith [neg_le_abs (w-m)]

theorem repeat_weight (z m q e : ℝ) (hz : 0 < z) (hu : z ≤ 1/2600)
    (h : 60*z*(m-3*q-2*e) ≤ q) (ht : 0 ≤ m-2*e) :
    56*z*(m-2*e) ≤ q := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+180*z by positivity)
  have k := mul_le_mul_of_nonneg_right hu (mul_nonneg hz.le ht)
  linarith [mul_nonneg hz.le ht]

theorem simulation_cost (u q e z m : ℝ) (hz : z ≤ 1/2600) (he : 0 ≤ e)
    (ht : e ≤ z*m) (hq : 56*z*(m-2*e) ≤ q) (hr : |q-u| ≤ e) :
    52*z*m ≤ u := by
  linarith [le_abs_self (q-u),mul_le_mul_of_nonneg_right hz he]

end UnifiedTheory.Audit.WilsonQuotientChecks
