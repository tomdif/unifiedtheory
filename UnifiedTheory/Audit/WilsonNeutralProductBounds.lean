/-
  Prefix products compared by powers on finite lists, and the paired estimate.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonNeutralProductBounds
open Finset
open scoped RealInnerProductSpace


theorem weighted_prefix (w f : ℕ → ℝ)
    (hw : Antitone w) (hf : ∀ m, 0 ≤ ∑ i ∈ range m, f i) (n : ℕ) :
    w n * (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, w i * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ w n * (∑ i ∈ range (n+1), f i) :=
        mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hf (n+1))
      _ ≤ _ := by
        rw [sum_range_succ, sum_range_succ, mul_add]
        exact add_le_add ih le_rfl

theorem supporting_line (x y : ℝ) :
    Real.exp x * (y-x) ≤ Real.exp y - Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x + (y-x) = y by ring] at h
  linarith

theorem compare_exponentials (a b : ℕ → ℝ) (ha : Antitone a)
    (h : ∀ m, (∑ i ∈ range m, a i) ≤ ∑ i ∈ range m, b i) (n : ℕ) :
    (∑ i ∈ range n, Real.exp (a i)) ≤ ∑ i ∈ range n, Real.exp (b i) := by
  have hw : Antitone (fun i => Real.exp (a i)) :=
    fun _ _ hle => Real.exp_le_exp.mpr (ha hle)
  have hf : ∀ m, 0 ≤ ∑ i ∈ range m, (b i - a i) :=
    fun m => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h m)
  have he := weighted_prefix _ _ hw hf n
  have hpos := (mul_nonneg (Real.exp_pos (a n)).le (hf n)).trans he
  have hsum : 0 ≤ ∑ i ∈ range n, (Real.exp (b i) - Real.exp (a i)) :=
    hpos.trans (sum_le_sum (fun i _ => supporting_line _ _))
  rw [sum_sub_distrib] at hsum
  exact sub_nonneg.mp hsum

theorem compare_powers (a b : ℕ → ℝ) (ha : Antitone a)
    (hpa : ∀ i, 0 < a i) (hpb : ∀ i, 0 < b i)
    (h : ∀ m, (∏ i ∈ range m, a i) ≤ ∏ i ∈ range m, b i)
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (∑ i ∈ range n, a i ^ q) ≤ ∑ i ∈ range n, b i ^ q := by
  have hlog : Antitone (fun i => Real.log (a i)*q) :=
    fun i j hij => mul_le_mul_of_nonneg_right
      (Real.log_le_log (hpa j) (ha hij)) hq
  have hpre : ∀ m, (∑ i ∈ range m, Real.log (a i)*q) ≤
                   ∑ i ∈ range m, Real.log (b i)*q := by
    intro m
    have hi := Real.log_le_log (prod_pos (fun i _ => hpa i)) (h m)
    rw [Real.log_prod (fun i _ => (hpa i).ne'),
        Real.log_prod (fun i _ => (hpb i).ne')] at hi
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hi hq
  have hc := compare_exponentials _ _ hlog hpre n
  simpa only [Real.rpow_def_of_pos (hpa _), Real.rpow_def_of_pos (hpb _)] using hc

theorem paired_cubic (x y z : ℝ) (hs : x+y=1)
    (hz : z ≤ 3*x*y) : x^3+y^3+z ≤ 1 := by
  have h : x^3+y^3+3*x*y = 1 := by
    calc
      _ = (x+y)^3 + 3*x*y*(1-(x+y)) := by ring
      _ = 1 := by rw [hs]; ring
  linarith

theorem pair_cap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) :
    x*y ≤ 1/4 := by
  nlinarith [sq_nonneg (x-y), mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+(x+y))]

theorem ground_from_shift (s w n e o : ℝ)
    (h : w+e-o=1+s) (hs : s ≤ n) (he : 0 ≤ e) : w ≤ 1+n+o := by
  linarith

end UnifiedTheory.Audit.WilsonNeutralProductBounds
