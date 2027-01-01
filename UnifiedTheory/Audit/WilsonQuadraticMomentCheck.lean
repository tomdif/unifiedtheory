import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite arithmetic for the local three-probability criterion, repeated rows
and short-time spectral tests. The Wilson estimate, field limits and spectral
and complex-analytic steps are not proved by this file.
-/

namespace UnifiedTheory.Audit.WilsonQuadraticMomentCheck

theorem private_event (p₀ p₁ p₂ c₀ c₁ c₂ m q : ℝ)
    (ha : 4*p₀=1+2*m+c₀) (hb : 4*p₁=1+2*m+c₁)
    (hc : 4*p₂=1+2*m+c₂) :
    4*((1+q)*p₁-p₂-q*p₀)=(1+q)*c₁-c₂-q*c₀ := by
  have h := congrArg (fun r : ℝ => q * r) ha
  have k := congrArg (fun r : ℝ => q * r) hb
  dsimp at h k
  linarith

theorem private_error (x y s e : ℝ)
    (hx : x ≤ 4*e*s^2) (hy : y ≤ 4*e*s^2) :
    x+y ≤ 8*e*s^2 := by linarith

theorem spectral_multiplier (x q : ℝ) :
    q - (1+q)*x + x^2 = (1-x)*(q-x) := by ring

theorem spectral_forbidden (x q : ℝ) (hl : q < x) (hr : x < 1) :
    q - (1+q)*x + x^2 < 0 := by
  rw [spectral_multiplier]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hl)

theorem spectral_allowed (x q : ℝ) (hl : x ≤ q) (hr : x ≤ 1) :
    0 ≤ q - (1+q)*x + x^2 := by
  rw [spectral_multiplier]
  exact mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)

theorem scaled_diagonal (b x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : b^2*(1+x+y+z)=1) : b^2*x ≤ 1 := by
  linarith [sq_nonneg b, mul_nonneg (sq_nonneg b) hy, mul_nonneg (sq_nonneg b) hz]

theorem off_diagonal (x y z : ℝ) (hx : x ≤ 1) (hy : y ≤ 1)
    (hp : 0 ≤ y) (h : z^2 ≤ x*y) : z^2 ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_right hx hp]

theorem row_cost (x y z q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hx : x ≤ 1) (hy : -1 ≤ y) (hz : z ≤ 1) :
    q*x - (1+q)*y + z ≤ 4 := by
  linarith [mul_le_mul_of_nonneg_left hx hq, mul_le_mul_of_nonneg_left hy hq]

theorem diagonal_count (m : ℕ) : m*(m-1)+m=m*m := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    ring

theorem diagonal_loss (m x y B e : ℝ) (hm : 1 ≤ m)
    (h : (m-1)*x + y ≥ -m*e) (hy : y ≤ B) :
    -m*e-B ≤ (m-1)*x ∧ 0 ≤ m-1 := by constructor <;> linarith

theorem negative_direction (h d K r v a : ℝ)
    (hd : 0 ≤ d) (h₁ : h*r ≤ K)
    (h₂ : -h*d*r ≤ v) (h₃ : v ≤ -a) : a ≤ d*K := by
  linarith [mul_le_mul_of_nonneg_left h₁ hd]

theorem discarded_rows (d h k l : ℝ) (hh : 0 ≤ h) (h₁ : k ≤ d*h)
    (h₂ : l ≤ 16*(2*k*h-k^2)) : l ≤ 32*d*h^2 := by
  linarith [sq_nonneg k, mul_le_mul_of_nonneg_right h₁ hh]

theorem fourth_trace {ι : Type} [Fintype ι] (x : ι → ℝ) (d : ℝ)
    (h : ∀ i, x i ^ 2 ≤ d^2) (hs : ∑ i, x i ^ 2 ≤ 16) :
    ∑ i, x i ^ 4 ≤ 16*d^2 := by
  calc
    _ ≤ ∑ i, x i ^ 2 * d^2 := by
      apply Finset.sum_le_sum
      intro i _
      linarith [mul_le_mul_of_nonneg_left (h i) (sq_nonneg (x i))]
    _ ≤ 16*d^2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg d)

theorem trace_error {ι : Type} [Fintype ι] (x e : ι → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (h : ∀ i, e i ≤ u) (hs : ∑ i, x i ^ 2 ≤ 16) :
    ∑ i, x i ^ 2 * e i ≤ 16*u := by
  calc
    _ ≤ ∑ i, x i ^ 2 * u := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg (x i))
    _ ≤ 16*u := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs hu

theorem shifted_recurrence (s x u v : ℝ) :
    2*(2*s*x-1)*u-v = (4*s*x-2)*u-v := by ring

theorem allowed_interval (s x : ℝ) (hl : 0 ≤ s*x) (hr : s*x ≤ 1) :
    -1 ≤ 2*s*x-1 ∧ 2*s*x-1 ≤ 1 := by constructor <;> linarith

theorem half_shift_slow (x : ℝ) :
    (1-x^2)*((1:ℝ)/2-x^2)*(x-1/2)^2 =
    ((1:ℝ)/2-(1+1/2)*x^2+x^4)*(x-1/2)^2 := by ring

theorem slow_residue (e : ℝ) (he : 0 < e) :
    e*(1-((9:ℝ)/10)^2)*(1/2-(9/10)^2)*(9/10-1/2)^2 < 0 := by
  linarith

theorem scalar_misses (e : ℝ) (he : e ≤ (1:ℝ)/2) :
    0 < (1-e)*(1-(1/2)^2)*(1/2-(1/2)^2) +
       e*(1-(9/10)^2)*(1/2-(9/10)^2) := by linarith

theorem energy_saving (a d c g : ℝ)
    (h : c^2 ≤ 16*(a-d*g)) : d*g ≤ a-c^2/16 := by
  linarith

end UnifiedTheory.Audit.WilsonQuadraticMomentCheck
