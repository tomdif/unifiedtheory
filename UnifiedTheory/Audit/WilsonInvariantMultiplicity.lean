import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite scalar parts of WILSON_INVARIANT_MULTIPLICITY and WILSON_INVARIANT_CUBE_TEST.
The spectral resolutions, group and Markov actions, polar decomposition,
limiting measures and analytic estimates are mathematical inputs.
-/
namespace UnifiedTheory.Audit.WilsonInvariantMultiplicity

theorem abs_difference_square (x y : ℝ) :
    (|x| - |y|)^2 ≤ (x-y)^2 := by
  have h := abs_abs_sub_abs_le_abs_sub x y
  have u := mul_self_le_mul_self (abs_nonneg _) h
  rw [← sq, ← sq, sq_abs, sq_abs] at u
  exact u

theorem weighted_dilation {ι : Type} [Fintype ι] (x y c : ι → ℝ)
    (h : ∀ i, 0 ≤ c i) :
    ∑ i, c i * (|x i| - |y i|)^2 ≤ ∑ i, c i * (x i - y i)^2 :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (abs_difference_square (x i) (y i)) (h i)

theorem discard_second_block (a b c : ℝ) (hb : 0 ≤ b)
    (h : a+b ≤ c+c) : a ≤ 2*c := by linarith

theorem bessel_columns {I J : Type} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (b : J → ℝ) (s : ℝ)
    (h : ∀ j, ∑ i, p i j ≤ b j) (k : ∑ j, b j ≤ s) :
    ∑ i, ∑ j, p i j ≤ s := by
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j _ => h j)).trans k

theorem lifted_bessel {I J : Type} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : ℝ)
    (h : ∀ j, ∑ i, c i j ≤ s) :
    ∑ i, ∑ j, c i j ≤ (Fintype.card J : ℝ)*s := by
  have hh : ∑ j : J, s ≤ (Fintype.card J : ℝ)*s := by simp
  exact bessel_columns c (fun _ => s) _ h hh

theorem energy_from_high_rows {I : Type} [Fintype I]
    (w : I → ℝ) (e : I → ℝ) (g : ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, g ≤ e i) :
    g * (∑ i, w i) ≤ ∑ i, e i * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (hw i)

theorem multiplicity_bound (m g low s R a energy : ℝ)
    (hg : 0 ≤ g) (hl : low ≤ s*R) (h : g*(m-low) ≤ energy)
    (ha : energy ≤ 2*m*a) : (g-2*a)*m ≤ g*s*R := by
  have hs := mul_le_mul_of_nonneg_left hl hg
  linarith

theorem quarter_threshold (m g s R : ℝ) (hg : 0 < g)
    (h : (g-2*(g/4))*m ≤ g*s*R) : m ≤ 2*s*R := by
  apply le_of_mul_le_mul_left _ hg
  linarith

theorem group_index : (2:ℕ)^3 * (2^3 * 6) = 384 := by decide

theorem clock_ratio_lower (b v u m : ℝ) (hu : 0 < u)
    (h : u*b ≤ m*v) : b ≤ m*v/u := (le_div_iff₀ hu).mpr (by rw [mul_comm b u]; exact h)

theorem clock_ratio_upper (x y w e : ℝ) (hy : 0 < y) (hw : 0 < w)
    (h : x ≤ e*y) : x/(y*w) ≤ e/w := by
  apply (div_le_div_iff₀ (mul_pos hy hw) hw).mpr
  have k := mul_le_mul_of_nonneg_right h hw.le
  linarith

theorem inner_band (d u v e : ℝ)
    (h : d < v) (k : u ≤ e) : d+u < v+e := add_lt_add_of_lt_of_le h k

theorem strict_margin (a b : ℝ) (h : 4*a < b) :
    2*a < (2*a+b/2)/2 ∧ 2*((2*a+b/2)/2) < b := by
  constructor <;> linarith

theorem long_clock_cost (p : ℝ) (hp : 0 < p) : p^3 / p^5 = 1 / p^2 := by
  apply (div_eq_div_iff (pow_ne_zero 5 hp.ne') (pow_ne_zero 2 hp.ne')).mpr
  ring

end UnifiedTheory.Audit.WilsonInvariantMultiplicity
