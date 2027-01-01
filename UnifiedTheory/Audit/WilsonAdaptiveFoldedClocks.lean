/-
  Scalar implications for the reflected trace, row truncation and clock recursion.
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
namespace UnifiedTheory.Audit.WilsonAdaptiveFoldedClocks
open Finset
open scoped RealInnerProductSpace


theorem reflected_lower (K even odd vac err next : ℝ)
    (hk : K = even + odd) (hpar : odd ≤ even) (he : even = vac + err)
    (ht : 6 * err ≤ K) (hn : vac ≤ next) : K ≤ 3 * next := by
  linarith

theorem relative_log_loss (a d L : ℝ) (ha : 1024 * L ≤ a)
    (hd : 32 * d ≤ a) (hl : 1 ≤ L) :
    -a/4 + d + 2*L ≤ -2 := by
  linarith

theorem step_cost (L u v h k w : ℝ)
    (hl : 1 ≤ L) (hu : u - L ≤ h) (hv : k ≤ v + L)
    (hh : h ≤ k + w) (hw : w ≤ 2) :
    u - v ≤ 4 * L := by
  linarith

theorem clock_drop (d d' L a t : ℝ) (ht : 0 < t) (hl : 0 ≤ L)
    (hc : 1024*L ≤ a) (hs : t*d' ≤ 4*L) (hn : a < 64*t*d) :
    d' ≤ d/2 := by
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem clock_cap (d d' L t : ℝ) (ht : 0 < t) (hd : 0 ≤ d)
    (hs : t*d' ≤ 4*L) : d' ≤ d/2 + 4*L/t := by
  have h : d' ≤ 4*L/t := (le_div_iff₀ ht).2 (by linarith)
  linarith

theorem geometric_recursion (d : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (n : ℕ) (hs : ∀ i < n, d (i+1) ≤ d i / 2 + c) :
    d n ≤ d 0 / 2^n + 2*c := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have hh := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have h := hs n (Nat.lt_succ_self n)
    have heq : d 0 / (2:ℝ)^(n+1) = (d 0 / 2^n) / 2 := by
      rw [pow_succ]
      ring
    rw [heq]
    linarith

theorem last_drop (u a hprev h : ℝ)
    (ha : 0 < a) (hdrop : (2*u)*h ≤ (2*u-a)*hprev)
    (hmon : h ≤ hprev) :
    h ≤ (2*u/a)*(hprev-h) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hmon)]

theorem bad_row (a b m : ℝ) (hm : m ≤ b) (hb : 0 ≤ b)
    (ha : 2*b ≤ a) : a^2 ≤ 4*(a-m)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ a - 2*m by linarith)
    (show 0 ≤ 3*a - 2*m by linarith)]

theorem min_product (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : a ≤ 4*z) (hub : b ≤ 4*z) :
    a*b ≤ 4*z * min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, mul_comm a b]
    exact mul_le_mul_of_nonneg_right hub ha
  · rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right hua hb

theorem overlap_floor (J z O V Vmax : ℝ) (hz : 0 < z)
    (hv : V ≤ Vmax) (hj : J ≤ 8*z*V + 4*z*O) :
    J/(4*z) - 2*Vmax ≤ O := by
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 4*z)]
  nlinarith [mul_le_mul_of_nonneg_left hv hz.le]

theorem phase_exclusion (O a t E : ℝ)
    (ht : 0 < t) (ho : a ≤ 1 - O) (he : 1-a ≤ t*E) :
    O/t ≤ E := by
  rw [div_le_iff₀ ht]
  linarith

theorem index_sixteen (n : ℕ) (hn : (n:ℝ)*38 ≤ 16*40) :
    n ≤ 16 := by
  by_contra hk
  have hl : (17:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 17 ≤ n by omega)
  linarith

end UnifiedTheory.Audit.WilsonAdaptiveFoldedClocks
