/-
Algebra used in WILSON_MIDPOINT_TRIALS.md and WILSON_LOG_DEPTH.md.
No assumption about a gap in the weak-coupling regime is discharged here.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMidpoint
open scoped RealInnerProductSpace
open Finset

section Residual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mirror_covariance {F G m : E} (hf : ⟪F - m, m⟫ = 0)
    (hg : ⟪m, G - m⟫ = 0) (hind : ⟪F - m, G - m⟫ = 0) :
    ⟪F,G⟫ = ‖m‖ ^ 2 := by
  rw [inner_sub_left] at hf
  rw [inner_sub_right] at hg
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hind
  rw [← real_inner_self_eq_norm_sq]
  linarith

theorem exact_residual {F G A B : E} (ha : ⟪A,G⟫ = 0) (hb : ⟪F,B⟫ = 0)
    (hab : ⟪A,B⟫ = 0) :
    ‖F + G - (A + B)‖ ^ 2 = 4 * ⟪F,G⟫ + ‖(F - A) - (G - B)‖ ^ 2 := by
  rw [show F+G-(A+B) = F-A+(G-B) by abel, norm_add_sq_real, norm_sub_sq_real (F-A) (G-B),
      inner_sub_left, inner_sub_right, inner_sub_right, ha, hb, hab]
  ring

theorem residual_floor {F G A B : E} (ha : ⟪A,G⟫ = 0) (hb : ⟪F,B⟫ = 0)
    (hab : ⟪A,B⟫ = 0) :
    4 * ⟪F,G⟫ ≤ ‖F + G - (A + B)‖ ^ 2 := by
  rw [exact_residual ha hb hab]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem residual_attained (F G m : E) :
    ‖F + G - ((F - m) + (G - m))‖ ^ 2 = 4 * ‖m‖ ^ 2 := by
  rw [show F + G - ((F - m) + (G - m)) = m + m by abel, norm_add_sq_real,
      real_inner_self_eq_norm_sq]
  ring

theorem trial_gain {X Y R : E} (hm : ⟪Y-X,R⟫ = 0) :
    ‖X‖ ^ 2 - (2 * ⟪Y,R⟫ - ‖R‖ ^ 2) = ‖X-R‖ ^ 2 := by
  rw [inner_sub_left] at hm
  rw [norm_sub_sq_real]
  linarith

theorem retained_floor {X R m : E} (hm : ⟪X-m,m⟫ = 0)
    (hr : ⟪R,m⟫ = 0) : ‖m‖ ^ 2 ≤ ‖X-R‖ ^ 2 := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hm
  have h := sq_nonneg ‖X-R-m‖
  rw [norm_sub_sq_real, inner_sub_left, hr] at h
  linarith

omit [InnerProductSpace ℝ E] in
theorem block_to_full (X A B : E) : ‖X - (A+B)‖ ≤ ‖X-A‖ + ‖B‖ := by
  rw [← sub_sub]
  exact norm_sub_le _ _

theorem interaction_identity (Q P : E →ₗ[ℝ] E) {v w : E} (h : P v = P w) :
    Q w = P v + (Q - P) w := by
  rw [h, LinearMap.sub_apply]
  abel

theorem conjugate_block (x y r s : ℝ) :
    (r*x*y + s*y*x) - 2*x*y = (r+s-2)*x*y := by ring

theorem exterior_moment {X R B : E} (h : ⟪R,B⟫ = 0) :
    ⟪X,B⟫ ^ 2 ≤ ‖X-R‖ ^ 2 * ‖B‖ ^ 2 := by
  have ht := real_inner_le_norm (X-R) B
  have hu := real_inner_le_norm (-(X-R)) B
  rw [inner_sub_left, h, sub_zero] at ht
  rw [inner_neg_left, norm_neg, inner_sub_left, h, sub_zero] at hu
  rw [← mul_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]

end Residual

section Scalar

theorem source_cost (V b : ℝ) :
    2 * V * (6*b)^2 + 12 * V * b^2 = 84*b^2*V := by ring

theorem error_cost (t W q : ℝ) :
    3*(2*t)^2*q*W = 12*t^2*q*W := by ring

theorem threshold_weak : ((7:ℝ)/40)^2*4 = 49/400 := by norm_num

theorem threshold_strong : ((1:ℝ)/250)^2*4 = 1/15625 := by norm_num

theorem fisher_variance {m r u : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (hc : m^2*u ≤ (4+3*r)*(1-u)) :
    m^2/(m^2+4+3*r) ≤ 1-u := by
  rw [div_le_iff₀ (by positivity : 0 < m^2+4+3*r)]
  nlinarith

theorem angular_floor {m b : ℝ} (hm : 1 ≤ m^2) (hb : 0 < b) (h : b ≤ 4*m^2) :
    1/137 ≤ m^2/(m^2+4+30*b) := by
  rw [le_div_iff₀ (by positivity : 0 < m^2+4+30*b)]
  linarith

theorem angular_energy {m b : ℝ} (h : m^2 ≤ 1+b) :
    8*(m^2+4+30*b) + 120*b ≤ 40+368*b := by linarith

theorem angular_exponent {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (h : p ≤ b) :
    (40+368*b)/b ≤ 400+40/p := by
  field_simp
  nlinarith

theorem spectral_step (l : ℕ) :
    (l:ℝ)*(l+3)/2 ≤ (l:ℝ)*(l+2) := by
  have : 0 ≤ (l:ℝ) := by positivity
  nlinarith

theorem sign_separation {B W r : ℝ} (hW : 0 ≤ W)
    (h : B ≤ 2*r ∨ W = 0) : B*W ≤ 2*r*W := by
  rcases h with h|h
  · exact mul_le_mul_of_nonneg_right h hW
  · simp [h]

/-- One inhomogeneous geometric recurrence with bounded errors. -/
theorem geometric_error {f : ℕ → ℝ} {r A e : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (he : 0 ≤ e) (hi : A-e ≤ f 0) {n : ℕ}
    (h : ∀ i, i < n → r*f i-e ≤ f (i+1)) :
    A*r^n-2*e ≤ f n := by
  induction n with
  | zero => simp only [pow_zero, mul_one]; linarith
  | succ n ih =>
    have t := ih fun i hi' => h i (by omega)
    have s := h n (by omega)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left t hr, mul_le_mul_of_nonneg_right hs he]

theorem second_difference {c : ℕ → ℝ} {r M e : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ 1/2) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hp : 0 ≤ c 0) (hm : c 0 ≤ 4*M) (hi : 8*r*M-e ≤ c 1) {n : ℕ}
    (h : ∀ i, i < n → -e ≤ c (i+2) - 2*r*c (i+1) + r^2*c i) :
    4*r^(n+1)*M-4*e ≤ c (n+1) := by
  let f (i : ℕ) := c (i+1)-r*c i
  have h0 : 4*r*M-e ≤ f 0 := by
    dsimp [f]
    nlinarith [mul_le_mul_of_nonneg_left hm hr]
  have hstep : ∀ i, i < n → r * f i - e ≤ f (i+1) := by
    intro i hi'
    dsimp [f]
    linarith [h i hi']
  have sf (i : ℕ) (hin : i ≤ n) : 4*r*M*r^i - 2*e ≤ f i :=
    geometric_error hr hs he h0 fun j hj => hstep j (lt_of_lt_of_le hj hin)
  have sc : (0:ℝ)*r^n-2*(2*e) ≤ c n := by
    apply geometric_error hr hs (by positivity) (by linarith)
    intro i hi'
    have t := sf i (le_of_lt hi')
    dsimp [f] at t
    linarith [show 0 ≤ 4*r*M*r^i by positivity]
  have sn := sf n le_rfl
  dsimp [f] at sn
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left sc hr, mul_le_mul_of_nonneg_right hs he]

theorem tail_cut {u M e c : ℝ} (h : 4*u*M-4*e ≤ c) (hc : c ≤ 2*u*M) :
    u*M ≤ 2*e := by linarith

theorem tilted_pair {x y z : ℝ} (hz : 0 ≤ z) :
    2 * x*y*z ≤ (x^2+y^2)*z := by
  nlinarith [mul_nonneg (sq_nonneg (x-y)) hz]

theorem joining_four (a b c d s t u v k : ℝ) :
    (a*s*k)*(b*t*k)*(c*u*k)*(d*v*k) =
      (a*b*u*v*k^2)*(c*d*s*t*k^2) := by ring

theorem product_test {a b s : ℝ} (h : s^2 ≤ a) (g : a^2 ≤ b) (ha : 0 ≤ a) :
    s^4 ≤ b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + s^2 by positivity)]

end Scalar
end UnifiedTheory.Audit.WilsonMidpoint
