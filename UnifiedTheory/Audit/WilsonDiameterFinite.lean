/-
  The finite estimates for a moving diameter, sign rounding and heat propagation.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonDiameterFinite
open Finset
open scoped RealInnerProductSpace


theorem ring_remainder (a b k h : ℕ) (ha : a = h / (2*k)) (hk : 0 < k)
    (hb : b = h - 2*k*a) :
    b < 2*k := by
  rw [hb, ha, ← Nat.mod_eq_sub_mul_div]
  exact Nat.mod_lt h (by positivity)

theorem vacuum_split (p e : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (hv : p*(1-p) ≤ e) :
    p ≤ 2*e ∨ 1-p ≤ 2*e := by
  by_cases h : p ≤ 1/2
  · left
    nlinarith
  · right
    nlinarith

theorem term_at_middle {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    ∑ i, w i*(g i)^2 ≤ ∑ i, w i*g i := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  nlinarith [(hg i).1,(hg i).2]

theorem path_shift {E : Type*} [NormedAddCommGroup E]
    (p : ℕ → E) (n : ℕ) (a : ℝ) (h : ∀ i < n, ‖p (i+1)-p i‖ ≤ a) :
    ‖p n-p 0‖ ≤ n*a := by
  calc
    ‖p n-p 0‖ = ‖∑ i ∈ range n, (p (i+1)-p i)‖ := by rw [sum_range_sub]
    _ ≤ ∑ i ∈ range n, ‖p (i+1)-p i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range n, a := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = n*a := by simp

theorem path_squared {E : Type*} [NormedAddCommGroup E] (p : ℕ → E) (n : ℕ) :
    ‖p n-p 0‖^2 ≤ n * ∑ i ∈ range n, ‖p (i+1)-p i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (s:=range n) (f:=fun _ => (1 : ℝ))
      (g:=fun i => ‖p (i+1)-p i‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  have he : ‖p n-p 0‖ ≤ ∑ i ∈ range n, ‖p (i+1)-p i‖ := by
    simpa only [sum_range_sub] using
      norm_sum_le (range n) (fun i => p (i+1)-p i)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans h

theorem choose_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    (loss : ι → ℝ) (T B : ℝ) (hT : T ≤ 3*Fintype.card ι)
    (hl : ∀ i, 0 ≤ loss i) (hb : ∑ i, loss i ≤ B) :
    ∃ i, T * loss i ≤ 3*B := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
    (fun i _ => h i)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  nlinarith [mul_le_mul_of_nonneg_right hT (sum_nonneg (s:=univ) fun i _ => hl i),
    mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ Fintype.card ι from Nat.cast_nonneg _)]

theorem entropy_substep (a b c d : ℝ) (hc : c ≤ a-b) (hd : d ≤ b) :
    c+d ≤ a := by linarith

theorem rotate_cov (u v w b q : ℝ) (h : 2*v ≤ b)
    (hw : w ≤ q) (hu : u = 1-2*v-w) :
    1-q-b ≤ u := by linarith

theorem loss_of_sign (x : ℝ) (h : |x| ≤ 1) :
    |(if 0 ≤ x then 1 else -1)-x| ≤ 1-x^2 := by
  rw [abs_le] at h
  split
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-x)]
    nlinarith
  · rw [abs_of_nonpos (by linarith : -1-x ≤ 0)]
    nlinarith

theorem sign_balance (d b : ℝ) (h : 3/4 < d) (hv : d ≤ 1-b^2) :
    |b| < 1/2 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (b-1/2),sq_nonneg (b+1/2)]

theorem product_error (a b c d x y : ℝ)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hx : |a-c| ≤ x) (hy : |b-d| ≤ y) :
    |a*b-c*d| ≤ x+y := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans hx)
    ((mul_le_of_le_one_left (abs_nonneg _) hc).trans hy)

theorem radial_time_cost (k R : ℝ) (hk : 0 < k) (hr : 0 < R) :
    4*R*(1024/k)^2*(k^2/(2^15*R))/2=64 := by
  field_simp
  ring

theorem clock_margin (r : ℝ) (hr : 0 ≤ r) :
    -(1024*r)/5+64*r ≤ -140*r := by linarith

theorem slowly_evolving (a b c d : ℝ)
    (hp : a-b ≤ c) (hs : d ≤ a) : d ≤ b+c := by linarith

theorem root_tv_allowance (x a b e : ℝ)
    (ha : |a-b| ≤ 2*x) (hr : x^2 ≤ e) :
    (a-b)^2 ≤ 4*e := by
  nlinarith [sq_abs (a-b),pow_le_pow_left₀ (abs_nonneg _) ha 2]

theorem log_bound_product (x b M : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hu : b ≤ 4*M/3) (ht : x ≤ 16*M) : |x-b| ≤ 16*M := by
  rw [abs_le]
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonDiameterFinite
