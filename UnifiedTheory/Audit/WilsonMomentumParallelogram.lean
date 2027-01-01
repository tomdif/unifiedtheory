import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite reductions in WILSON_MOMENTUM_PARALLELOGRAM. -/
open Finset
namespace UnifiedTheory.Audit.WilsonMomentumParallelogram

theorem retained_diagonal {ι : Type*} (s : Finset ι) (f : ι → ι → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i j) :
    ∑ i ∈ s, f i i ≤ ∑ i ∈ s, ∑ j ∈ s, f i j :=
  sum_le_sum (fun i hi => single_le_sum (hf i hi) hi)

theorem isolation (x y a b : ℝ) :
    max (min (min x y) a) (min (min x y) b) =
    min x (min y (max a b)) := by
  rw [← min_max_distrib_left, min_assoc]

theorem two_pair_cases (x y a b m : ℝ) (hx : m < x)
    (h : min x (min y (max a b)) ≤ m) :
    y ≤ m ∨ (a ≤ m ∧ b ≤ m) := by
  rcases min_le_iff.mp h with h1 | h1
  · exact False.elim (hx.not_ge h1)
  rcases min_le_iff.mp h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (max_le_iff.mp h2)

theorem circle_cover (p r : ℝ) (hp : 2 ≤ p) (hr : 0 ≤ r) (hl : 2*r ≤ p) :
    2*p*(2*r+1)+2*(2*r+1)^2 ≤ 12*p*(r+1) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) hr, mul_nonneg (sub_nonneg.mpr hp) hr]

theorem grid_bound (w m p r : ℝ)
    (hm : 0 ≤ m) (hr : 256*w ≤ r) (hc : r*m ≤ 4*p) :
    4*m*2*w ≤ p/8 := by
  nlinarith [mul_le_mul_of_nonneg_right hr hm]

theorem cauchy_margin (r : ℝ) (h : 256 ≤ r) :
    r/3+7+1 ≤ r/2 := by linarith

theorem shell_ratio : (2:ℝ)^3 / 2^7 = 1/16 := by norm_num

theorem gap_squares {ι : Type*} (s : Finset ι) (p a b : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i*a i*b i)^2 ≤
       (∑ i ∈ s, p i*(a i)^2) * ∑ i ∈ s, p i*(b i)^2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s ?_ ?_ ?_
  · exact fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  · exact fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  · intros
    ring

theorem convex_endpoint (a b x t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : x ≤ t*a+(1-t)*b) : x ≤ max a b := by
  rcases le_total a b with hab | hab
  · exact le_trans (by nlinarith : x ≤ b) (le_max_right _ _)
  · exact le_trans (by nlinarith : x ≤ a) (le_max_left _ _)

theorem reflected_pair (x p q c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ c)
    (hq' : q ≤ c) (h : x^2 ≤ p*q) : x ≤ c := by
  have h' := mul_le_mul hp' hq' hq (hp.trans hp')
  nlinarith

theorem common_invariance (dist norm inner : ℝ)
    (h : dist^2 = 2*norm-2*inner) (he : norm=inner) : dist=0 := by
  nlinarith [sq_nonneg dist]

theorem conditional_square {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i ≤ 1) :
    ∑ i ∈ s, p i*(a i)^2 ≤ ∑ i ∈ s, p i*a i := by
  refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi))
  nlinarith [ha i hi, hb i hi]

theorem split_tail (large small bound eps : ℝ) (hl : large ≤ eps/2)
    (hs : bound*small ≤ eps/2) : large + bound*small ≤ eps := by linarith

end UnifiedTheory.Audit.WilsonMomentumParallelogram
