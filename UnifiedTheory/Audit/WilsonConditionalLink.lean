/-
Scalar estimates for the Wilson conditional link calculation.
Gaussian capacity localization and the two entropy inequalities are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Audit.WilsonConditionalLink
open Real

/-- The outer shells cost at most half of the very tail. -/
theorem absorb_tail {C A F G : ℝ}
    (h : G ≤ C * (A + F - G) + G / 2) :
    A + F ≤ (1 + 2 * C) * (A + F - G) := by
  linarith

/-- Retain a decaying memory of the shells inside the cutoff. -/
theorem shell_contraction {C A B F G : ℝ} (hc : 0 ≤ C)
    (hg : G ≤ C * (A + F - G) + G / 2)
    (hb : B ≤ 3 / 4 * A + 3 / 4 * (F - G)) :
    B + G ≤ (1 - 1 / (4 * (1 + 2 * C))) * (A + F) := by
  have hp : 0 < 1 + 2 * C := by linarith
  have ht := absorb_tail hg
  have h : 1 / (4 * (1 + 2 * C)) * (A + F) ≤ (A + F - G) / 4 := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + 2 * C))).2
    linarith
  rw [sub_mul, one_mul]
  linarith

theorem factor_bounds {C : ℝ} (hc : 0 ≤ C) :
    1 - 1 / (4 * (1 + 2 * C)) ∈ Set.Ico (0 : ℝ) 1 := by
  have hp : 0 < 4 * (1 + 2 * C) := by linarith
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  · exact sub_lt_self _ (one_div_pos.mpr hp)

/-- F and A are sampled at the ends of whole blocks. -/
theorem shell_iteration (F A : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) (n : ℕ)
    (hg : ∀ j < n, F (j + 1) ≤ C * (A j + F j - F (j + 1)) + F (j + 1) / 2)
    (hb : ∀ j < n, A (j + 1) ≤ 3 / 4 * A j + 3 / 4 * (F j - F (j + 1))) :
    A n + F n ≤ (1 - 1 / (4 * (1 + 2 * C))) ^ n * (A 0 + F 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have h := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj))
      (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    refine (shell_contraction hc (hg n hn) (hb n hn)).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h (factor_bounds hc).1

/-- A supported unit variation and a unit test current are dual. -/
theorem dual_pair {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {c : ℝ} (hw : ∑ i ∈ s, (w i) ^ 2 = c)
    (hp : ∑ i ∈ s, w i * v i = c) :
    ∑ i ∈ s, (v i - w i) ^ 2 = (∑ i ∈ s, (v i) ^ 2) - c := by
  simp_rw [show ∀ i, (v i - w i) ^ 2 = (v i) ^ 2 - 2 * (w i * v i) + (w i) ^ 2
    from fun i => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hw]
  ring

/-- Compare the upper and lower conditional entropies with the same additive constant. -/
theorem entropy_sandwich {D h k shift c t u : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t)
    (hd : D ≤ h - k)
    (hh : h ≤ shift - 3 / 2 * log c + u)
    (hk : shift - 3 / 2 * log (c + t) - u ≤ k) :
    D ≤ 3 / 2 * t + 2 * u := by
  have hp : 0 < c := by linarith
  have hpt : 0 < c + t := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hpt hp)
  rw [log_div hpt.ne' hp.ne'] at hl
  have hb : (c + t) / c ≤ t + 1 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  linarith

theorem sum_information {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {t u : ℝ} (h : ∀ i ∈ s, d i ≤ 3 / 2 * t + 2 * u) :
    ∑ i ∈ s, d i ≤ (s.card : ℝ) * (3 / 2 * t + 2 * u) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

/-- Each monomial in the imaginary quaternion triple product has three different
    colors.  Average the four conjugations on just the varying arguments. -/
theorem cubic_average (a b c x y z : ℝ) :
    ((a+x)*(b+y)*(c+z) + (a+x)*(b-y)*(c-z) +
     (a-x)*(b+y)*(c-z) + (a-x)*(b-y)*(c+z)) / 4 - a*b*c = x*y*z := by
  ring

theorem cubic_sum {ι : Type*} (s : Finset ι) (w a b c x y z : ι → ℝ) :
    (∑ i ∈ s, w i * (((a i+x i)*(b i+y i)*(c i+z i) +
        (a i+x i)*(b i-y i)*(c i-z i) +
        (a i-x i)*(b i+y i)*(c i-z i) +
        (a i-x i)*(b i-y i)*(c i+z i)) / 4 - a i*b i*c i)) =
      ∑ i ∈ s, w i * (x i*y i*z i) := by
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (w i * ·) (cubic_average (a i) (b i) (c i) (x i) (y i) (z i))

/-- The common term in two unnormalized laws survives division. Only the
    errors in the normalizations multiply that common term. -/
theorem normalized_subtraction {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (p q u : ℝ) :
    (u+p)/r - (u+q)/s = p/r - q/s + u*((1-r)/r - (1-s)/s) := by
  field_simp
  ring

theorem color_error {δ d : ℝ} (hd : d ^ 2 ≤ δ) :
    (δ + d ^ 2) ^ 2 ≤ 4 * δ ^ 2 := by
  have h := sq_nonneg d
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 3 * δ + d ^ 2 by linarith)]

end UnifiedTheory.Audit.WilsonConditionalLink
