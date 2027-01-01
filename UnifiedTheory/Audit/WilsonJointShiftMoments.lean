/-
  Finite steps for WILSON_JOINT_SHIFT_MOMENTS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonJointShiftMoments
open Real Finset


theorem residual_at_cap {z R A : ℝ} (n : ℕ) (hz : 0 ≤ z) (hR : z ≤ R) :
    z * (z^n-A) ≤ max 0 (R * (R^n-A)) := by
  by_cases h : z^n ≤ A
  · exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr h)).trans
      (le_max_left _ _)
  · apply le_max_of_le_right
    have hn : z^n ≤ R^n := pow_le_pow_left₀ hz hR n
    exact mul_le_mul hR (sub_le_sub_right hn _) (by linarith) (hz.trans hR)

theorem one_eigenvalue {z R A : ℝ} (n : ℕ) (hz : 0 ≤ z) (hR : z ≤ R) :
    z^(n+4) - A*z^4 ≤ z^3 * max 0 (R*(R^n-A)) := by
  have h := mul_le_mul_of_nonneg_left (residual_at_cap (A := A) n hz hR)
    (by positivity : 0 ≤ z^3)
  rw [pow_add]
  convert h using 1
  ring

theorem sum_to_sector {ι : Type*} [Fintype ι] {w e : ι → ℝ} {d r K : ℝ}
    (h : ∀ i, e i ≤ w i * K) (hMass : ∑ i, w i = d*r) :
    ∑ i, e i ≤ d*r*K := by
  rw [← hMass, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i

theorem convex_power_remainder {t p b a : ℝ}
    (ht : 1 ≤ t) (hp : 1 ≤ p) (hpt : p ≤ t)
    (ha : 0 ≤ a) (hb : a ≤ b) :
    0 ≤ t*(t-1)*b - p*(p-1)*a := by
  apply sub_nonneg.mpr
  exact mul_le_mul (mul_le_mul hpt (by linarith) (by linarith) (by linarith))
    hb ha (mul_nonneg (by linarith) (by linarith))

theorem reflection_loss {b t w n : ℝ} (hw : w ≤ n) (hn : 2*n ≤ b^2)
    (ht : -w ≤ t) : -b^2/2 ≤ t := by linarith

theorem perron_scaled {x u m : ℝ} (hu : x ≤ u) (hm : 0 ≤ m) :
    x*m ≤ u*m ∧ x*(1+m)-1 ≤ u*(1+m)-1 := by
  constructor
  · exact mul_le_mul_of_nonneg_right hu hm
  · linarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1+m)]

theorem first_moment_reading {C x v v₀ : ℝ} (h1 : C^2 ≤ 1+x)
    (h2 : x ≤ v) (h3 : 1+v ≤ C * (1+v₀)^2) (hc : 0 < C) :
    v ≤ (1+v₀)^4 - 1 := by
  have he : C ≤ (1+v₀)^2 := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  have h4 := mul_le_mul_of_nonneg_right he (sq_nonneg (1+v₀))
  linarith

theorem signed_interpolation {p p₁ p₂ a d e f : ℝ}
    (h : p ≤ p₁ - p₂) (hl : p₁ ≤ a) (hr : d-p₂ ≤ e)
    (hb : a-d ≤ f) : p ≤ f+e := by linarith

theorem two_clock_bound {U P R B L C E W a : ℝ}
    (ha : 0 ≤ a) (h : U-a*P ≤ R) (hr : R ≤ B)
    (hp : 1+P ≤ C * (1+W+E)) (hl : L = C*(1+W+E)-1) :
    U ≤ B+a*L := by
  have hx : P ≤ L := by linarith
  linarith [mul_le_mul_of_nonneg_left hx ha]

theorem two_signs {x y u v a b H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ H) (hy : y ≤ H)
    (h : u-a*x-b*y ≤ v) : u ≤ v+(a+b)*H := by
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem three_axis_average {b c d e : ℝ} :
    b + c - d - e = b + (1-2/3)*(3*c) + (1-4/3)*(3*d) + (1-6/3)*e := by ring

theorem output_budget :
    (1-(0.04796 : ℝ))^2*(1+0.1033) > 1 ∧
    (1-(0.04792 : ℝ))^2*(1+0.1032) > 1 ∧
    (1-(0.04653 : ℝ))^2*(1+0.1) > 1 := by norm_num

theorem rate_comparisons :
    (0.10904903 : ℝ) ≥ 4*0.02726 ∧ (0.33505968 : ℝ) ≥ 4*0.08376 ∧
    (1.02823005 : ℝ) ≥ 4*0.25705 ∧ (1.66171093 : ℝ) ≥ 4*0.41542 := by norm_num

end UnifiedTheory.Audit.WilsonJointShiftMoments
