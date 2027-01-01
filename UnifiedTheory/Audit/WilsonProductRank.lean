import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite estimates in WILSON_PRODUCT_RANK and WILSON_POLYNOMIAL_INVARIANT_TEST.
These use an abstract list of retained eigenvalues with one entry for each
column and positive eigenvalue. They do not prove analytic continuation,
the transfer representation, counting on the torus or Wilson upper bounds.
-/
namespace UnifiedTheory.Audit.WilsonProductRank

theorem diagonal_terms {I : Type} [Fintype I] (a : I → I → ℝ)
    (h : ∀ i j, 0 ≤ a i j) : ∑ i, a i i ≤ ∑ i, ∑ j, a i j := by
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := a i) (fun j _ => h i j) (Finset.mem_univ i)

theorem split_weight (x a : ℝ) (b u v : ℕ) :
    x^(2*b+u+v) * a^2 = x^(2*b) * ((x^u*a)*(x^v*a)) := by
  rw [pow_add, pow_add]
  ring

theorem positive_remainder (a b c : ℝ) (h : 0 ≤ b) (k : 0 ≤ c) :
    a ≤ a+2*b+c := by linarith

theorem retained_trace (a b lo hi fast : ℝ)
    (ha : b ≤ a) (hl : lo ≤ b/4) (hh : hi ≤ b/4) (hf : fast ≤ b/4) :
    b/4 ≤ a-lo-hi-fast := by linarith

theorem weighted_rank {I : Type} [Fintype I] (p x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * x i)^2 ≤ (∑ i, p i) * (∑ i, p i * x i^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => hp i
  · exact fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  · intro i _
    ring

theorem rank_lower (mass rank second lower upper : ℝ)
    (hc : mass^2 ≤ rank*second) (hr : 0 ≤ rank)
    (hl : 0 ≤ lower) (hm : lower ≤ mass) (hs : second ≤ upper) :
    lower^2 ≤ rank*upper := by
  have a := mul_self_le_mul_self hl hm
  rw [← sq, ← sq] at a
  exact a.trans (hc.trans (mul_le_mul_of_nonneg_left hs hr))

theorem one_window {I : Type} [Fintype I] (p r : I → ℝ) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (h : a < ∑ i, p i * r i) :
    ∃ i, a < r i := by
  by_contra h'
  have hr : ∀ i, r i ≤ a := fun i => le_of_not_gt (fun hi => h' ⟨i,hi⟩)
  have k : ∑ i, p i*r i ≤ ∑ i, p i*a :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hp i)
  rw [← Finset.sum_mul, hn, one_mul] at k
  exact not_lt_of_ge k h

theorem momentum_average {I : Type} [Fintype I] (x : I → ℝ) (a : ℝ)
    (h : ∀ i, x i ≤ a) : ∑ i, x i ≤ (Fintype.card I : ℝ)*a := by
  calc
    _ ≤ ∑ _i : I, a := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem total_axis_loss (n : ℕ) : 2 * (3*n) + 3*n = 9*n := by ring

theorem dyadic_gain (n : ℕ) :
    (2:ℝ)^(3*n+1) = 2*(2:ℝ)^(3*n) := by rw [pow_succ, mul_comm]

theorem heat_projection {A H : Type} [Fintype A] [Fintype H]
    (h : H) (w : H → A → ℝ) (c : A → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hc : ∀ v, c v ≤ 1) :
    ∑ v, c v * w h v ≤ ∑ u, ∑ v, w u v := by
  have h₁ : ∑ v, c v * w h v ≤ ∑ v, w h v :=
    Finset.sum_le_sum fun v _ => mul_le_of_le_one_left (hw h v) (hc v)
  exact h₁.trans (Finset.single_le_sum (f := fun u => ∑ v, w u v)
    (fun u _ => Finset.sum_nonneg fun v _ => hw u v) (Finset.mem_univ h))

theorem clock_ratio (x y : ℝ) (hy : 1 ≤ y) (hx : y ≤ x) :
    x ≤ x^2/y ∧ x^2/y ≤ x^2 := by
  have hp : 0 < y := by linarith
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left hx (hp.le.trans hx)
  · apply (div_le_iff₀ hp).mpr
    exact le_mul_of_one_le_right (sq_nonneg _) hy

theorem projection_threshold (N c a g : ℝ) (hg : 0 < g)
    (h : (g-2*a)*c ≤ g*384*N) : (1-2*a/g)*c ≤ 384*N := by
  apply le_of_mul_le_mul_left _ hg
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hg.ne']
  linarith

theorem strict_band (n m v g G : ℝ) (hn : 0 < n)
    (hm : m < G/(2*n)) (hv : n*m < v) (h : 2*v < g) :
    2*n*m < G ∧ n*m < g/2 := by
  have e := (lt_div_iff₀ (show 0 < 2*n by linarith)).mp hm
  constructor <;> linarith

theorem product_exponent (n a m : ℝ) :
    3*n - 3 - a*(n*m) = n*(3-a*m) - 3 := by ring

theorem log_clock_threshold (a m : ℝ) (ha : 0 < a)
    (h : m < 3/a) : 0 < 3-a*m := by
  have k := (lt_div_iff₀ ha).mp h
  linarith

end UnifiedTheory.Audit.WilsonProductRank

