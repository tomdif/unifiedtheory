/-
  Finite calculations for WILSON_DYNAMICS_MASK.md and WILSON_DYNAMICS_SPECTRUM.md.
  The estimates on the conditional resampling spectra are separate hypotheses.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonDynamics

/-- The cost identity applies componentwise to the quaternion links. -/
theorem staple_square (x y h : ℝ) :
    3 * (x-h)^2/2 + 3*(y-h)^2/4 - (x-y)^2/2 =
      (2*(x-h) + (y-h))^2/4 := by ring

theorem separable_part {b s r t d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (id : 3*s + 3*r/2 - t = d) :
    Real.exp (-3*b*s) * Real.exp (-(3/2)*b*r) ≤ Real.exp (-b*t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg hb (show 0 ≤ 3*s + 3*r/2 - t by linarith)]

theorem mean_cost (a b : ℝ) :
    (3*a+b)^2/2 ≤ 6*a^2 + 2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

/-- Intermediate predictions can be used before the final record is sampled. -/
theorem intermediate_loss {initial middle final : ℝ}
    (hp : 0 < initial) (hf : 0 < final) (h : final ≤ middle) :
    (initial-middle)/initial ≤ Real.log initial - Real.log final := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < final/initial by positivity)
  rw [Real.log_div hf.ne' hp.ne'] at h₁
  have h₂ : (initial-middle)/initial ≤ 1-final/initial := by
    rw [sub_div, div_self hp.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_right h hp.le) _
  linarith

theorem sum_losses (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i ≤ n, 0 < x i) (hy : ∀ i < n, x (i+1) ≤ y i) :
    ∑ i ∈ Finset.range n, (x i-y i)/x i ≤ Real.log (x 0) - Real.log (x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih (fun i hi => hx i (Nat.le_succ_of_le hi))
      (fun i hi => hy i (Nat.lt_succ_of_lt hi))
    have h' := intermediate_loss (hx n (Nat.le_succ _))
      (hx (n+1) le_rfl) (hy n (Nat.lt_succ_self _))
    linarith

/-- Finite vector version of the polynomial moment comparison. -/
theorem prediction_polynomial {ι : Type*} (s : Finset ι)
    (w g : ι → ℝ) (f : ℕ → ι → ℝ) (c : ℕ → ℝ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hn : ∑ j ∈ Finset.range (k+1), c j = 1)
    (hm : ∀ j ∈ Finset.range (k+1),
      ∑ i ∈ s, w i * g i * f j i = ∑ i ∈ s, w i * (g i)^2) :
    ∑ i ∈ s, w i * (g i)^2 ≤
      ∑ i ∈ s, w i * (∑ j ∈ Finset.range (k+1), c j * f j i)^2 := by
  let a (i : ι) := ∑ j ∈ Finset.range (k+1), c j * f j i
  have h : ∑ i ∈ s, w i * g i * a i = ∑ i ∈ s, w i * (g i)^2 := by
    calc
      _ = ∑ j ∈ Finset.range (k+1), c j * (∑ i ∈ s, w i * g i * f j i) := by
        simp only [a, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ j ∈ Finset.range (k+1), c j * (∑ i ∈ s, w i * (g i)^2) := by
        exact Finset.sum_congr rfl fun j hj => by rw [hm j hj]
      _ = _ := by rw [← Finset.sum_mul, hn, one_mul]
  have h₂ : ∑ i ∈ s, (2 * (w i * g i * a i) - w i * (g i)^2) ≤
               ∑ i ∈ s, w i * (a i)^2 := by
    refine Finset.sum_le_sum ?_
    intro i hi
    linarith [mul_nonneg (hw i hi) (sq_nonneg (a i - g i))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h] at h₂
  change _ ≤ ∑ i ∈ s, w i * (a i)^2
  linarith

theorem triple_entropy (h a c m y l u amb : ℝ)
    (hd : amb = -2*h + c - y + 2*l + m - u) :
    2*h-a-m = 2*l-y-amb-u-(a-c) := by linarith

theorem triple_bound {i y l d j r : ℝ}
    (hi : i = 2*l-y-d-j-r) (hd : 0 ≤ d) (hj : 0 ≤ j) (hr : 0 ≤ r) :
    i ≤ 2*l-y := by linarith

theorem spectral_split {slow fast bound r : ℝ} (hr : 0 ≤ r)
    (hb : slow + fast ≤ bound) (hs : 0 ≤ slow) :
    slow + r*fast ≤ slow + r*bound := by
  exact add_le_add_right (mul_le_mul_of_nonneg_left (show fast ≤ bound by linarith) hr) _

theorem critical_constant :
    6144 * (0.0000217 : ℝ) <
      0.14315 - 0.14315^2/2 + 0.14315^3/3 - 0.14315^4/4 := by norm_num

end UnifiedTheory.Audit.WilsonDynamics
