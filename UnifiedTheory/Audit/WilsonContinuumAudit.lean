/-
  Finite inequalities for WILSON_CONTINUUM_AUDIT.md.
  Transfer, extraction and reconstruction arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonContinuumAudit
open Real Finset

theorem purity_interval {a s : ℝ} (hs : a^2 ≤ s) (hu : s ≤ a) :
    1-a ≤ 1-s ∧ 1-s ≤ 2*(1-a) ∧ 1-s ≤ (1+a)*(1-a) := by
  constructor
  · linarith
  constructor
  · nlinarith [sq_nonneg (1-a)]
  · linarith

theorem sum_square_upper {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (a : ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∀ i, p i ≤ a)
    (hn : ∑ i, p i = 1) : ∑ i, (p i)^2 ≤ a := by
  calc
    ∑ i, (p i)^2 ≤ ∑ i, a * p i := by
      apply Finset.sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h i) (hp i)
    _ = a := by rw [← mul_sum, hn, mul_one]

theorem odds_upper {p d z : ℝ} (hp : 0 ≤ p) (hd : p ≤ d)
    (h : d ≤ 1/2) (hz : z*(1-p) = p) : z ≤ 2*d := by
  apply le_of_mul_le_mul_right _ (show 0 < 1-p by linarith)
  rw [hz]
  nlinarith

theorem thermal_defect {U d : ℝ} (hU : 0 ≤ U)
    (hd : d ≤ 2 * (U/(1+U))) : d ≤ 2*U := by
  have h : U / (1+U) ≤ U := by
    rw [div_le_iff₀ (by linarith : 0 < 1+U)]
    nlinarith [sq_nonneg U]
  linarith

theorem split_columns {x Y a p C : ℝ}
    (hc : C = x+Y) (h : x*a ≤ p*Y)
    (ha : a+p = 1) : x ≤ p*C := by
  rw [hc]
  nlinarith [congrArg (fun t : ℝ => t*x) ha]

theorem projection_error {p C e A B x : ℝ}
    (h0 : x ≤ C) (hp : 0 ≤ p)
    (h1 : -(2*e) ≤ A-B) (h2 : A-B ≤ 2*e)
    (h3 : A = (1-p)*x) (hx : 0 ≤ x) :
    |x-B| ≤ p*C + 2*e := by
  rw [abs_le]
  constructor <;> nlinarith

theorem late_column_sqrt {x y d t : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x+y = d)
    (hx : x = 2*t) :
    (a^t * b^(y+t))^2 ≤ b^d * (a^d+b^d) := by
  subst x
  subst d
  have h1 : a^(2*t)*b^y ≤ a^(2*t+y)+b^(2*t+y) := by
    rcases le_total a b with hle|hle
    · have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hle (2*t))
          (show 0 ≤ b^y by positivity)
      rw [← pow_add] at hp
      exact hp.trans (le_add_of_nonneg_left (by positivity))
    · have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hle y)
          (show 0 ≤ a^(2*t) by positivity)
      rw [← pow_add] at hp
      exact hp.trans (le_add_of_nonneg_right (by positivity))
  have he : (a^t * b^(y+t))^2 = b^(2*t+y)*(a^(2*t)*b^y) := by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem center_cluster {a x y R J Q : ℝ} (hJ : |x-y| ≤ J)
    (hR : |y-a| ≤ R) (hQ : J+R ≤ Q) : |x-a| ≤ Q := by
  exact (abs_sub_le x y a).trans ((add_le_add hJ hR).trans hQ)

theorem phase_variance {c a v t : ℝ} (h : v ≤ c)
    (h1 : c-a ≤ t) (h2 : a ≤ v) : 0 ≤ v-a ∧ v-a ≤ t := by
  constructor <;> linarith

theorem power_obstruction {m p a b c : ℝ}
    (hp : 0 < p) (hm : m ≤ a)
    (hb : 0 ≤ b) (hc : c ≤ b * exp (-p*a)) :
    c ≤ b * exp (-p*m) := by
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ hb
  rw [Real.exp_le_exp]
  nlinarith

end UnifiedTheory.Audit.WilsonContinuumAudit
