/-
Finite steps in WILSON_BINARY_CUBE.md. The Wilson integral identities
and analytic operator hypotheses are outside this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonBinaryCube

theorem area_subtraction (a : ℝ) :
    (2*a)^2 - a^2 = 3*a*a := by ring

theorem endpoint_factor (n : ℝ) :
    3*n-n/2=5*(n-n/2) := by ring

theorem two_secants {w a b : ℝ} (h1 : b ≤ 5*a) (h2 : w ≤ 5*b) :
    w ≤ 25*a := by linarith

theorem diagonal_before (r x w : ℝ) :
    2*(x/2)*(r*x-w)=x*(r*x-w) := by ring

theorem diagonal_after {r x w : ℝ} (hr : r ≠ 0) :
    2*(x/2-w/r)*(r*x-w)=(x-w/r)*(r*x-2*w) := by
  field_simp

theorem period_change {r x w : ℝ} (hr : r ≠ 0) :
    (r*x-w)-r*(w/r) = r*x-2*w ∧
    w-r*(w/r)=0 := by
  constructor <;> field_simp <;> ring

theorem reversed_path (n s : ℤ) :
    (2*n-2*(-2*s), n-(-2*s)/2) = (2*n+4*s,n+s) := by
  have h : -2*s/2 = -s := by
    rw [show -2*s= -s*2 by ring]
    exact Int.mul_ediv_cancel (-s) (by decide)
  rw [h]
  ring_nf

theorem path_return {n s m : ℤ} (h : 2*s*m=n) :
    2*n+4*s-2*(m+2)*s=n := by linarith

theorem path_range {n s x : ℝ} (hs : 0 ≤ s) (hn : 4*s ≤ n)
    (hx : n+2*s ≤ x) (hu : x ≤ 2*n+4*s) :
    n/2 ≤ x/2-s ∧ x/2 ≤ 3*n/2 ∧ n/2 ≤ x-s ∧ x-s ≤ 3*n := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem telescope (m : ℕ) (x y : ℕ → ℝ)
    (h : ∀ i, i < m → y i ≤ x (i+1) - x i) :
    ∑ i ∈ Finset.range m, y i ≤ x m - x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem five_costs {e r : ℝ} (he : 0 ≤ e) (hr : r ≤ 3/2) :
    5*(25*e)*r ≤ 200*e := by
  linarith only [mul_le_mul_of_nonneg_left hr he, he]

theorem gram_range {R : ℝ} (hr : 1 ≤ R) :
    4*(R-1) ≤ R^3 := by
  linarith only [mul_nonneg (show 0 ≤ R by linarith) (sq_nonneg (R-2)),
    sq_nonneg (R-1)]

theorem far_coeff {R c : ℝ} (hr : 0 < R) (hl : c ≤ 1/2)
    (he : R^2 = 2+2*c) : 1/7 ≤ 2/R-1 := by
  have h : R ≤ 7/4 := by nlinarith
  field_simp
  linarith

theorem far_cost {c e v g : ℝ} (hg : 0 ≤ g) (hv : 1/7 ≤ v)
    (h : v*(c-e) ≤ g) : c ≤ 7*g+e := by
  rcases le_total c e with h1|h1
  · linarith
  · linarith only [h,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h1)]

theorem subgroup_step {a b : ℝ} (ha : a < 1/2) (hb : b < 1/2) :
    a+b < 1 := by linarith

theorem row_integral {w d : ℝ} (h : w ≤ 9*d) : 8*w ≤ 72*d := by linarith

theorem union_step {p a b q r d E : ℝ} (hd : d ≤ E)
    (ha : a-q ≤ 81*d) (hb : r-b ≤ 81*d)
    (hj : q-r ≤ 200*E) (hp : p ≤ 3*(a-b)) :
    p ≤ 1086*E := by linarith

theorem extension_bound {x t y r : ℝ} (ht : 0 ≤ t)
    (hr : t ≤ r) :
    (x+4*t*y)^2 ≤ 17*(x^2+r*t*y^2) := by
  linarith only [sq_nonneg (4*x-t*y),mul_le_mul_of_nonneg_right
    hr (show 0 ≤ t*y^2 by positivity)]

theorem projection_error {a b : ℝ} (ha : a^2 ≤ 90) (hb : b^2 ≤ 17) :
    (a+b)^2 ≤ 196 := by
  have h : a*b ≤ 40 := by
    have he := mul_le_mul_of_nonneg_right ha (sq_nonneg b)
    nlinarith [show (a*b)^2=a^2*b^2 by ring]
  linarith

theorem projection_jump {a b D : ℝ} (ha : a^2 ≤ D) (hb : b^2 ≤ D) :
    (a+b)^2 ≤ 4*D := by nlinarith [sq_nonneg (a-b)]

theorem consumed_rank {p D w : ℝ} (hp : 0 < p) (hd : 8*D ≤ p)
    (h : p*(1-w) ≤ 4*D) : 1/2 ≤ w := by
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hd,h]

theorem bessel_chunks (m : ℕ) (w : ℕ → ℝ) (K : ℝ)
    (hl : ∀ j ∈ Finset.range m, 1/2 ≤ w j)
    (hu : ∑ j ∈ Finset.range m, w j ≤ K) :
    (m:ℝ) ≤ 2*K := by
  have h := le_trans (Finset.sum_le_sum hl) hu
  simp at h
  linarith

theorem moving_total {p m K x e : ℝ} (hk : 1 ≤ K) (hx : 0 ≤ x) (he : e ≤ x)
    (hp : p ≤ 2*K*(8*(196*x)+1086*e) + 8*(196*x))
    (hm : m ≤ p + 81*e) : m ≤ 8000*K*x := by
  have hK : 0 ≤ K := by linarith
  linarith only [hp,hm,he,hx,mul_le_mul_of_nonneg_right hk hx,
    mul_le_mul_of_nonneg_left he hK]

theorem zero_total {z w K x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x)
    (hk : 1 ≤ K) (hw : w ≤ 8*48*z*x)
    (ht : z ≤ 8000*K*x*z+w+8*48*K) :
    z*(1-8400*K*x) ≤ 8*48*K := by
  linarith only [ht,hw,mul_le_mul_of_nonneg_right hk
    (show 0 ≤ x*z by positivity),show 0 ≤ x*z by positivity]

theorem band_cost {f s e c : ℝ} (h : e ≤ f-s+3*c+3*(4*c)) :
    e ≤ f-s+15*c := by linarith

end UnifiedTheory.Audit.WilsonBinaryCube
