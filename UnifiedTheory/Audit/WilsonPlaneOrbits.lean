/-
Finite inequalities used in WILSON_PLANE_ORBITS.md.
The spectral estimates, gluing and limiting arguments are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonPlaneOrbits

theorem toeplitz_sum (d : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hdiag : ∀ i j, i ≤ j → K i j = d (j-i)) (hs : ∀ i j, K i j = K j i)
    (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, K i j) =
    2*(∑ k ∈ range n, ((n:ℝ)-k)*d k) - n*d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : ∑ i ∈ range (n+1), K i n = ∑ i ∈ range (n+1), d i := by
      rw [← sum_range_reflect d (n+1)]
      exact sum_congr rfl fun i hi => hdiag i n (by simpa using mem_range.mp hi)
    have he := hdiag n n le_rfl
    rw [Nat.sub_self] at he
    rw [sum_range_succ, he] at hx
    have hm : ∑ i ∈ range (n+1), K n i = ∑ i ∈ range (n+1), d i := by
      refine Eq.trans (sum_congr rfl (fun i _ => hs n i)) ?_
      rw [sum_range_succ, he, hx]
    have ha : (∑ k ∈ range (n+1), (((n+1:ℕ):ℝ)-k)*d k) =
        (∑ k ∈ range n, ((n:ℝ)-k)*d k) + ∑ k ∈ range (n+1), d k := by
      rw [sum_range_succ, sum_range_succ d, ← add_assoc, ← sum_add_distrib]
      push_cast
      congr 1
      · exact sum_congr rfl (fun k _ => by ring)
      · ring
    rw [sum_range_succ, hm, ha]
    simp_rw [sum_range_succ (fun j => K _ j) n]
    rw [sum_add_distrib, ih]
    push_cast
    linarith

theorem fejer_positive (d x y : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → x i * x j + y i * y j = d (j-i)) (n : ℕ) :
    0 ≤ 2*(∑ k ∈ range n, ((n:ℝ)-k)*d k) - n*d 0 := by
  rw [← toeplitz_sum d (fun i j => x i*x j + y i*y j) h (fun i j => by ring)]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  nlinarith [sq_nonneg (∑ i ∈ range n, x i), sq_nonneg (∑ i ∈ range n, y i)]

theorem diagonal_floor {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ)
    (h : ∀ i j, 0 ≤ K i j) :
    (∑ i ∈ s, K i i) ≤ ∑ i ∈ s, ∑ j ∈ s, K i j := by
  exact sum_le_sum fun i hi => single_le_sum (f := K i) (fun j _ => h i j) hi

theorem radial_bound (a b h t u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 1 ≤ h) (hu : u ≤ h^2*t) :
    (a-b)^2 + a*b*u ≤ h^2*((a-b)^2 + a*b*t) := by
  have ht := mul_le_mul_of_nonneg_left hu (mul_nonneg ha hb)
  have hd := mul_nonneg (show 0 ≤ h^2-1 by nlinarith) (sq_nonneg (a-b))
  nlinarith

theorem second_sum (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ)^2) = n*((n:ℝ)-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem third_sum (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ)^3) = ((n:ℝ)*(n-1)/2)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem loss :
    (∑ k ∈ range 24, 8*(1-(k:ℝ)/24)*k^2) = 9200 := by
  calc
    _ = ∑ k ∈ range 24, (8*(k:ℝ)^2 - (1/3:ℝ)*k^3) :=
        sum_congr rfl (fun k _ => by ring)
    _ = 9200 := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, second_sum, third_sum]; norm_num

theorem fejer_cost (a : ℕ → ℝ) (E gap normSq : ℝ) (hg : 0 ≤ gap)
    (h : ∀ k ∈ range 24, 0 < k → gap * a k ≤ 4*(k:ℝ)^2*E)
    (ha : a 0 ≤ normSq)
    (hf : (24/16:ℝ)*normSq ≤ a 0 + ∑ k ∈ range 24, 2*(1-(k:ℝ)/24)*
      (if k = 0 then 0 else a k)) :
    gap * normSq ≤ 18400*E := by
  have hs : gap * (∑ k ∈ range 24, 2*(1-(k:ℝ)/24)*(if k = 0 then 0 else a k)) ≤
      (∑ k ∈ range 24, 8*(1-(k:ℝ)/24)*k^2) * E := by
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro k hk
    by_cases hz : k = 0
    · simp [hz]
    rw [if_neg hz]
    have ht : (k:ℝ) < 24 := by exact_mod_cast mem_range.mp hk
    have hh := mul_le_mul_of_nonneg_left (h k hk (Nat.pos_of_ne_zero hz))
      (show 0 ≤ 2*(1-(k:ℝ)/24) by linarith)
    linarith
  rw [loss] at hs
  linarith [mul_le_mul_of_nonneg_left hf hg, mul_le_mul_of_nonneg_left ha hg]

theorem truncate_pair (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min (x+y) z ≤ min x z + min y z := by
  rcases le_total x z with h|h
  · rw [min_eq_left h]
    rcases le_total y z with h'|h'
    · rw [min_eq_left h']; exact min_le_left _ _
    · rw [min_eq_right h']; linarith [min_le_right (x+y) z]
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hy hz))

theorem truncate_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (z : ℝ) (hz : 0 ≤ z) :
    min (∑ i ∈ s, x i) z ≤ ∑ i ∈ s, min (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [min_eq_left hz]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (truncate_pair _ _ _ (hx i) (sum_nonneg fun j _ => hx j) hz).trans
      (add_le_add le_rfl ih)

theorem overlap {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    min (∑ i ∈ s, x i) (∑ i ∈ s, y i) ≤ ∑ i ∈ s, ∑ j ∈ s, min (x i) (y j) := by
  refine (truncate_sum s x hx _ (sum_nonneg fun j _ => hy j)).trans ?_
  apply sum_le_sum
  intro i _
  simpa only [min_comm _ (x i)] using truncate_sum s y hy (x i) (hx i)

theorem min_square (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(min x y)^2 = x^2 + y^2 - |x^2-y^2| := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (by nlinarith : x^2 - y^2 ≤ 0)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by nlinarith : 0 ≤ x^2 - y^2)]
    ring

theorem product_loss {x y a : ℝ} (ha : |a| ≤ x+y) :
    a^2 ≤ 2*(x^2+y^2) := by
  have h := mul_self_le_mul_self (abs_nonneg _) ha
  rw [← sq, sq_abs] at h
  nlinarith [sq_nonneg (x-y)]

theorem no_alias (a b : ℤ) (hab : a ≠ b) (han : a ≠ -b)
    (s : ℤ) (hs : s = 1 ∨ s = -1) : a - s*b ≠ 0 := by
  rcases hs with rfl|rfl
  · simpa [sub_eq_zero] using hab
  · omega

theorem diagonal (a b s : ℤ) (hs : s = 1 ∨ s = -1) :
    b-s*a = a-s*b ∨ b-s*a = -(a-s*b) := by
  rcases hs with rfl|rfl
  · right; ring
  · left; ring

theorem zero_longitudinal (c s : ℤ) (hs : s = 1 ∨ s = -1) :
    c - s * (s*c) = 0 := by
  rcases hs with rfl|rfl <;> ring

theorem margin (t h : ℝ) (ht : 0 ≤ t) (hρ : t^2 ≤ 1/600000) (hh : h ≤ 8) :
    4*18400*h*t^2 < 1-2*t := by
  have hb : t ≤ 1/750 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg t)
  nlinarith

end UnifiedTheory.Audit.WilsonPlaneOrbits

