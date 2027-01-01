import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar steps in WILSON_ADJACENT_READINGS. -/
open Finset
namespace UnifiedTheory.Audit.WilsonAdjacentReadings

theorem conditional_product {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f p : ι → ℝ) (g q : κ → ℝ) :
    (∑ i ∈ I, p i * f i) * (∑ j ∈ J, q j * g j) =
      ∑ i ∈ I, ∑ j ∈ J, p i * q j * f i * g j := by
  rw [sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  ring

theorem adjacent_square (a b c d C : ℝ) (ha : a-b ≤ C) (hd : d-c ≤ C) :
    a-b-c+d ≤ 2*C := by linarith

theorem adjacent_norm (a c : ℝ) (hc : 0 ≤ c) (h : a^2 ≤ c^2) :
    a ≤ c := by nlinarith

theorem tail_step (e t u : ℝ) (ht : t ≤ 2*u) (hu : 2*u ≤ e) :
    e+t ≤ 2*e := by linarith

theorem tail_sum (e : ℕ → ℝ) (hr : ∀ i, 2*e (i+1) ≤ e i)
    (i k : ℕ) : (∑ j ∈ range k, e (i+j)) + 2*e (i+k) ≤ 2*e i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ]
    linarith [hr (i+k)]

theorem average_error {ι : Type*} (I : Finset ι) (w err : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (b : ℝ) (he : ∀ i ∈ I, err i ≤ b) :
    ∑ i ∈ I, w i * err i ≤ b := by
  calc
    _ ≤ ∑ i ∈ I, w i * b :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
    _ = _ := by rw [← sum_mul, hs, one_mul]

theorem two_label_fraction (n : ℝ) :
    n^2-n*(n-1) = n := by ring

theorem four_label_fraction (n : ℝ) (hn : 1 ≤ n) :
    n^4-n*(n-1)*(n-2)*(n-3) ≤ 6*n^3 := by
  nlinarith [mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr hn)]

theorem cauchy_pair (a b c d limit ε : ℝ) (ha : a-limit ≤ ε) (hb : b-limit ≤ ε)
    (hc : limit-c ≤ ε) (hd : limit-d ≤ ε) :
    a+b-c-d ≤ 4*ε := by linarith

theorem approximate_once (d x y ε : ℝ) (h : d ≤ x+y) (hx : x ≤ ε/2) (hy : y ≤ ε/2) :
    d ≤ ε := by linarith

end UnifiedTheory.Audit.WilsonAdjacentReadings
