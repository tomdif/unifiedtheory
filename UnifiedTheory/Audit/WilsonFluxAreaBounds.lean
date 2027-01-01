/-
  Elementary inequalities for Wilson flux propagation.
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
namespace UnifiedTheory.Audit.WilsonFluxAreaBounds
open Finset
open scoped RealInnerProductSpace


theorem unit_bound (u : ℝ) (hu : 0 ≤ u) : 1 ≤ 1 + u := by linarith

theorem top_from_second_moment (p e r a s : ℝ) (hr : 0 ≤ r)
    (hs : s ≤ 1 + e) (ha : 1 - 2 * p ≤ a) (hb : a ≤ r * s) :
    1 - 2 * p ≤ r * (1 + e) := by
  exact le_trans (le_trans ha hb) (mul_le_mul_of_nonneg_left hs hr)

theorem remainder_mass (p e r s : ℝ) (he : 0 ≤ e) (hp : 0 ≤ p)
    (h : 1 - 2 * p ≤ r * (1 + e)) (hs : s ≤ 1 + e) :
    s - r ≤ 2 * (p + e) := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 1 + e by linarith)
  have h1 := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ 1 + e by linarith)
  nlinarith [mul_nonneg he hp, sq_nonneg e]

theorem mass_squared (I : Finset ℕ) (r : ℕ → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) :
    (∑ i ∈ I, (r i)^2) ≤ (∑ i ∈ I, r i)^2 := by
  calc
    _ ≤ ∑ i ∈ I, r i * (∑ j ∈ I, r j) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hr hi) (hr i hi)
    _ = _ := by rw [← Finset.sum_mul, pow_two]

theorem leading_square (p e r q t : ℝ) (ht : 0 ≤ t)
    (hs : t ≤ 2 * (p+e)) (hq : q ≤ t^2)
    (h : 1 - 2 * p ≤ r^2 + q) :
    1 - 2 * p - 4 * (p+e)^2 ≤ r^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 2 * (p+e) + t by linarith)]

theorem probability_after_growth (p e v q w z : ℝ)
    (h : 1 - v * (2 * p + 4 * (p + e)^2) ≤ w)
    (hw : w = (1 - 2 * q) * z) (hz : z ≤ 1 + e)
    (hz1 : 1 ≤ z) (hq : 0 ≤ q) :
    q ≤ v * p + 2 * v * (p+e)^2 + e/2 := by
  have hv := mul_nonneg hq (sub_nonneg.mpr hz1)
  linarith

theorem spectator_price (p e v q : ℝ)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hv : v ≤ 8) (hs : p+e ≤ 1/128)
    (h : q ≤ v * p + 2 * v * (p+e)^2 + e/2) :
    q ≤ (v + 1/8) * p + e := by
  have h1 := mul_le_mul_of_nonneg_right hv (sq_nonneg (p+e))
  have h2 := mul_le_mul_of_nonneg_right hs (add_nonneg hp he)
  linarith

theorem spectator_pair (q a b c v : ℝ) (hv : 0 ≤ v)
    (ha : a ≤ q) (hb : b ≤ (v + 1/8)*a + q)
    (hc : c ≤ (v + 1/8)*b + q) :
    c ≤ ((v + 1/8) * (v + 1/8 + 1) + 1) * q := by
  have h0 : 0 ≤ v + 1/8 := by linarith
  have hi := mul_le_mul_of_nonneg_left ha h0
  have h1 : b ≤ (v + 1/8 + 1)*q := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem spectator_quad (q c : ℝ) (hq : 0 ≤ q)
    (h : c ≤ ((4 + 1/8) * (4 + 1/8 + 1) + 1) * q) : c ≤ 23*q := by
  linarith

theorem spectator_oct (q c : ℝ) (hq : 0 ≤ q)
    (h : c ≤ ((8 + 1/8) * (8 + 1/8 + 1) + 1) * q) : c ≤ 76*q := by
  linarith

theorem spectator_threshold (q p e : ℝ) (hq : q ≤ 1/10000)
    (hp : p ≤ (8+1/8+1)*q) (he : e ≤ q) : p + e ≤ 1/128 := by
  linarith

theorem doubling_exponent (p q r x : ℝ)
    (hp : p ≤ -x - 5 + 16/5)
    (hq : q ≤ 2 * (p + 3/50)) (hr : r ≤ 2 * (q + 3/50)) :
    r ≤ -4*x - 5 := by
  linarith

theorem last_expansions (p q r x u v : ℝ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hp : p ≤ -x - 5 + 22/5)
    (hq : q ≤ u * (p + 3/50)) (hr : r ≤ v * (q + 3/50)) :
    r ≤ -x * u * v := by
  have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ u by linarith)
  have h2 : q + 3/50 ≤ -x*u := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ v by linarith)
  linarith

theorem power_loss (A m : ℝ) (hm : 1 ≤ m) :
    (- (A-4) * m) * (2*m) ≤ -(2*A-13)*m^2 - 5 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m + 1 by linarith)]

theorem seed_recurrence (m x y : ℝ)
    (hx : x ≤ -2*m - 10) (hy : y ≤ 10 + 2*x) :
    y ≤ -2*(2*m) - 10 := by linarith

theorem physical_conversion (A m h u v : ℝ) (hh : h ≠ 0) :
    (2*A-13)/(4*h^2) * (2*h*m*u) * (2*h*m*v) =
      (2*A-13)*m^2*u*v := by
  field_simp
  ring

theorem projected_energy (E t s w : ℝ) (ht : 0 < t)
    (h : -E*t ≤ -s*w*t + 3/50) : s*w - (3/50)/t ≤ E := by
  rw [sub_le_comm, le_div_iff₀ ht]
  linarith

theorem static_sector_from_flux (E r s M L g : ℝ)
    (hM : 0 < M) (hL : M ≤ L) (hr : 0 ≤ r)
    (hg : s * L - (3/50)/M ≤ g) (hE : g * (r/L) ≤ E) :
    (s - (3/50)/M^2)*r ≤ E := by
  have hl : 0 < L := lt_of_lt_of_le hM hL
  have h1 : (s - (3/50)/M^2)*L ≤ g := by
    apply le_trans _ hg
    field_simp
    linarith
  apply le_trans _ hE
  rw [← mul_div_assoc, le_div_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right h1 hr]

theorem complementary_lengths (s L r : ℝ) (hs : 0 ≤ s) (hl : s ≤ L)
    (h : r = min s (L - s)) :
    0 ≤ r ∧ 2 * r ≤ L := by
  subst r
  exact ⟨le_min hs (sub_nonneg.mpr hl), by
    linarith [min_le_left s (L-s), min_le_right s (L-s)]⟩

end UnifiedTheory.Audit.WilsonFluxAreaBounds

