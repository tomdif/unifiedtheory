/-
Angular transfer for normalized traces. The applications of Schatten
duality, kernel estimates and Wilson amplification remain analytic.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace UnifiedTheory.Audit.WilsonPurityAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cosine_floor {x y : E} {r C a : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : 0 < r)
    (hcircle : C^2 + a^2 = 1)
    (he : ‖x - r • y‖ ^ 2 ≤ a^2) :
    C ≤ ⟪x, y⟫ := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      hx, hy, mul_one, sq_abs] at he
  by_contra! h
  nlinarith [sq_nonneg (r - C), mul_lt_mul_of_pos_left h hr]

theorem support_identity (x y z : E) (a s C t : ℝ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hc : C^2 + a^2 = 1) (ht : t^2 + s^2 = 1) :
    2*a*s*(⟪z,y⟫ - (C*t + a*s)) =
      a^2*(‖z‖^2-1) +
      2*(s*C-a*t)*(a*(⟪x,z⟫-t) - s*(⟪x,y⟫-C)) -
      ‖(s*C-a*t) • x - (s • y - a • z)‖^2 := by
  simp only [norm_sub_sq_real, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx, hy, real_inner_comm z y]
  linear_combination -s^2*hc - a^2*ht

theorem support_cap {x y z : E} {a s C t : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ ≤ 1)
    (ha : 0 < a) (hs : 0 < s) (hp : 0 ≤ s*C-a*t)
    (hc : C^2 + a^2 = 1) (ht : t^2 + s^2 = 1)
    (hxy : C ≤ ⟪x,y⟫) (hxz : ⟪x,z⟫ ≤ t) :
    ⟪z,y⟫ ≤ C*t + a*s := by
  have h1 : ‖z‖^2 - 1 ≤ 0 := by nlinarith [norm_nonneg z]
  have h2 : a*(⟪x,z⟫-t) - s*(⟪x,y⟫-C) ≤ 0 := by
    exact sub_nonpos.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hxz))
      (mul_nonneg hs.le (sub_nonneg.mpr hxy)))
  apply sub_nonpos.mp
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*a*s by positivity)
  rw [mul_zero]
  rw [support_identity x y z a s C t hx hy hc ht]
  exact sub_nonpos.mpr (le_trans (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hp) h2)) (sq_nonneg _))

def co (p : ℝ) : ℝ := (1-p^2)/(1+p^2)
def si (p : ℝ) : ℝ := 2*p/(1+p^2)

theorem circle (p : ℝ) : (co p)^2 + (si p)^2 = 1 := by
  have h : 0 < 1+p^2 := by positivity
  unfold co si
  field_simp
  ring

def certificate (j m : ℕ) (u v q b : ℝ) : Prop :=
  0 < co v ∧ (j:ℝ)/200 ≤ si v ∧ 0 < si u ∧ 0 < co u ∧
  0 < si u * co v - si v * co u ∧
  q^j ≤ (co u)^m ∧ (co v * co u + si v * si u)^m < b^j

theorem four_clock :
    certificate 1 4 (902623614/10^10) (25000157/10^10) (936899/10^6) (940268/10^6) := by
  norm_num [certificate, co, si]

theorem four_clock_local :
    certificate 1 4 (902616224/10^10) (25000157/10^10) (936900/10^6) (940269/10^6) := by
  norm_num [certificate, co, si]

theorem nine_clock :
    certificate 2 9 (1085227614/10^10) (50001251/10^10) (899425/10^6) (908145/10^6) := by
  norm_num [certificate, co, si]


/-- The final ratio comparison uses the signed numerator and a complementary lower bound. -/
theorem sharp_ratio {N T D R W : ℝ} (hn : 0 ≤ N) (hnt : N ≤ T)
    (hr : 0 ≤ R) (hrd : R ≤ D) (hd : N + D ≤ W)
    (hw : 0 < W) (hp : 0 < T + R) :
    N / W ≤ T / (T + R) := by
  rw [div_le_div_iff₀ hw hp]
  have h : N + R ≤ W := by linarith
  calc
    N * (T + R) ≤ T * (N + R) := by nlinarith [mul_le_mul_of_nonneg_right hnt hr]
    _ ≤ T * W := mul_le_mul_of_nonneg_left h (le_trans hn hnt)

def sharpBudget (p m : ℕ) (s q b : ℝ) : Prop :=
  1/200 < s ∧ s < 1 ∧
  q^p ≤ (1 - s^p)^m ∧
  ((1 - s^p) / (1 - s^p + (s - 1/200)^p))^m < b^p

theorem sharp_four :
    sharpBudget 2 4 (1790658210/10^10) (936899/10^6) (940217/10^6) := by
  norm_num [sharpBudget]

theorem sharp_four_local :
    sharpBudget 2 4 (1790643786/10^10) (936900/10^6) (940218/10^6) := by
  norm_num [sharpBudget]

theorem sharp_nine :
    sharpBudget 4 9 (4631620567/10^10) (899425/10^6) (903395/10^6) := by
  norm_num [sharpBudget]

end UnifiedTheory.Audit.WilsonPurityAngle
