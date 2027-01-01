/-
  Restarted source counts and odd-sector energy comparison.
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
namespace UnifiedTheory.Audit.WilsonReturningSourceBounds
open Finset
open scoped RealInnerProductSpace


theorem derivative_ratio (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (m+n)/(3+m+n) = 1/4*(4*m/(3+m+n)+4*n/(3+m+n)) := by
  have hp : 0 < 3+m+n := by linarith
  field_simp

theorem odd_sources (d k n : ℕ) (h : d=2*k+1) (hn : 2*n ≤ d) :
    1 ≤ d-2*n ∧ n+1 ≤ k+1 := by omega

theorem restart_resources (used left arrive future passive : ℕ)
    (h1 : used+left=passive) (h2 : future ≤ used+arrive) :
    future ≤ passive+arrive := by omega

theorem retain_power (n d p a : ℕ) (hp : n-d ≤ p+a) :
    3+2*(n-d) ≤ 3+p+(n-d)+a := by omega

theorem contraction_power (d : ℕ) (h : 1 ≤ d) :
    3 ≤ 3+d-1 := by omega

theorem extra_visits (n k j : ℕ) (h : j < k) : n+2+j ≤ n+k+1 := by omega

theorem connector_product (n k : ℕ) :
    (∏ j ∈ range k, (n+2+j)) ≤ (n+k+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ]
    apply Nat.mul_le_mul
    · exact le_trans ih (Nat.pow_le_pow_left (by omega) _)
    · omega

theorem insertion_loss (n c k x d y : ℝ) (hc : 0 < c)
    (hy : 0 < y) (hk : 0 < k)
    (hn : 0 ≤ n) (hd : n ≤ x) (hx : 0 ≤ d)
    (hb : k ≤ y*c) : n*d/y ≤ x*d*c/k := by
  rw [div_le_div_iff₀ hy hk]
  calc
    _ ≤ n*d*(y*c) := mul_le_mul_of_nonneg_left hb (mul_nonneg hn hx)
    _ ≤ x*d*(y*c) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hx) (mul_pos hy hc).le
    _ = _ := by ring

theorem reversed_weight (a b w r : ℝ)
    (ha : w ≤ a) (hb : w ≤ b) (hr : a+b ≤ 2*r) : w ≤ r := by
  linarith

theorem shorten_tail (m k : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r^(m+k) ≤ r^m := by
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hr m) (pow_le_one₀ hr hr1)

theorem odd_detector (a s : ℝ) (ha : a ≠ 0)
    (h : a = -s*a) : s = -1 := by
  have hz : (s+1)*a = 0 := by linarith
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_right ha)

theorem mixed_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (i : ι) (hi : i ∈ s) (h : ∀ j ∈ s, 0 ≤ f j) :
    f i ≤ ∑ j ∈ s, f j := by
  exact single_le_sum h hi

theorem fixed_overlap (r c w : ℝ) (N : ℕ) (hw : 0 < w)
    (h : ∀ n : ℕ, N ≤ n → r^n*w ≤ c) : r ≤ 1 := by
  by_contra! hr
  obtain ⟨k,hk⟩ := exists_nat_gt ((c/w-1)/(r-1))
  have hp : 0 < r-1 := sub_pos.mpr hr
  have hk' : c/w-1 < (↑(k+N) : ℝ)*(r-1) := by
    rw [div_lt_iff₀ hp] at hk
    have hs : (k:ℝ) ≤ ↑(k+N) := by exact_mod_cast Nat.le_add_right k N
    exact hk.trans_le (mul_le_mul_of_nonneg_right hs hp.le)
  have hb := one_add_mul_sub_le_pow (show -1 ≤ r by linarith) (k+N)
  have he := (le_div_iff₀ hw).mpr (h (k+N) (by omega))
  linarith

theorem remove_prefactor (r q c w : ℝ) (N : ℕ)
    (hw : 0 < w) (hq : 0 < q)
    (h : ∀ n : ℕ, N ≤ n → r^n*w ≤ c*q^n) : r ≤ q := by
  have hh : r/q ≤ 1 := by
    apply fixed_overlap (r/q) c w N hw
    intro n hn
    rw [div_pow, div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos hq n)).mpr (h n hn)
  simpa using (div_le_iff₀ hq).mp hh

theorem arc_scale (k t e : ℝ) :
    (2*k)*(e/2)*t = e*t*k := by ring

theorem low_sector (l g s : ℝ) (hl : l < g) (hs : s ≤ l)
    (h : g ≤ s) : False := by linarith

theorem six_cube : (6:ℝ)*(12/100)/2 = 36/100 := by norm_num

end UnifiedTheory.Audit.WilsonReturningSourceBounds
