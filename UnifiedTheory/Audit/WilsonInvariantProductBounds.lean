/-
  Finite inequalities for translated products, powers of the resolvent
  and information in a field of independent binary observations.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonInvariantProductBounds
open Finset

theorem independent_product {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i*g i)^2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i*f j)*(g i*g j) := by
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem square_count {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i-a j)^2 :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, ← sum_mul] at h
  linarith

theorem even_average (x : ℝ) (n : ℕ) : 0 ≤ x^(2*n) := by
  rw [mul_comm, pow_mul]
  exact sq_nonneg _

theorem unit_translation (p r n : ℝ) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hn : 0 ≤ n) : n ≤ (p*r)*n := by
  have h : 1 ≤ p*r := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h hn

theorem bad_translation_exponent (k : ℝ) (hk : 4 ≤ k) :
    k/2+1 ≤ k-1 := by linarith

theorem four_axis_loss (k : ℝ) (hk : 4 ≤ k) :
    3*k+(1+k/2) ≤ 4*k-1 := by linarith

theorem good_tail (k q : ℝ) (hq : 8*k < q) : 4*k-q/2 < 0 := by linarith

theorem fourth_tail (q : ℝ) (hq : 16 < q) : 16-q/2 < 8 := by linarith

theorem translation_cost (v : ℝ) (hv : 0 < v) (k : ℕ) :
    v^(k+1)/v = v^k := by rw [pow_succ, mul_div_cancel_right₀ _ hv.ne']

theorem tail_square (x b : ℝ) (h : b ≤ x^2) : b*x^2 ≤ x^4 := by
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem two_residuals (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  linarith [sq_nonneg (x-y)]

theorem rank_normalization (v c r : ℝ) (hv : 0 < v) (k : ℕ) :
    c*v*r/v^(k+1) = c*(r/v^k) := by
  rw [pow_succ]
  field_simp

theorem resolvent_floor (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) :
    s < 1/(1+x) ↔ x < 1/s-1 := by
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 1+x), lt_sub_iff_add_lt,
    lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem strict_band (s l x : ℝ) (hs : 0 < s) (h : x < 1/s-1)
    (hl : l ≤ x) : s*(1+l) < 1 := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hs] at h
  linarith [mul_le_mul_of_nonneg_left hl hs.le]

theorem rank_deficit (x a b d : ℝ) (h : x ≤ a+b) (h' : d ≤ x)
    (hb : b ≤ d/2) : d/2 ≤ a := by linarith

theorem power_balance (a g q : ℝ) (hg : 4*a < g)
    (hq : g-4*a ≤ 2*a*q) : 0 < g-4*a ∧ g-4*a ≤ 2*a*q := by
  exact ⟨by linarith, hq⟩

theorem bit_prediction (x h i m : ℝ) (hm : 0 < m) (hp : m*x ≤ 2*(h+i)) :
    x ≤ 2*(h/m+i/m) := by
  field_simp
  linarith

theorem single_cut_mass (x t : ℝ) :
    x*(2*t) = (4*t*x)/2 := by ring

theorem rate_comparison (b c x : ℝ) (hc : 0 < c)
    (hx : x < b/(2*c)) : 2*x*c < b := by
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2*c)] at hx
  linarith

end UnifiedTheory.Audit.WilsonInvariantProductBounds
