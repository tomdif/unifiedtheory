import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite inequalities used for spectral occupation in WILSON_OCCUPIED_MOMENTA. -/
open Finset
namespace UnifiedTheory.Audit.WilsonOccupiedMomenta

theorem multiplier_bound {ι : Type*} (I : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * |(a i)^2-(b i)^2|)^2 ≤
       (∑ i ∈ I, w i * (a i-b i)^2) * ∑ i ∈ I, w i * (a i+b i)^2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul I ?_ ?_ ?_
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    rw [mul_pow, sq_abs]
    ring

theorem holes {ι : Type*} (I : Finset ι) (w a b : ι → ℝ) (η : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∀ i ∈ I, η ≤ a i) (hb : ∀ i ∈ I, b i = 0) :
    η * (∑ i ∈ I, w i) ≤ ∑ i ∈ I, w i * |a i-b i| := by
  rw [mul_sum]
  refine sum_le_sum (fun i hi => ?_)
  rw [hb i hi,sub_zero,mul_comm η]
  exact mul_le_mul_of_nonneg_left ((ha i hi).trans (le_abs_self _)) (hw i hi)

theorem thermal_variance {ι : Type*} (I : Finset ι) (p a : ι → ℝ) (m : ℝ)
    (hs : ∑ i ∈ I, p i = 1) :
    ∑ i ∈ I, p i * (a i-m)^2 =
    (∑ i ∈ I, p i * (a i)^2) - 2*m*(∑ i ∈ I, p i*a i) + m^2 := by
  calc
    _ = ∑ i ∈ I, (p i*(a i)^2 - 2*m*(p i*a i) + m^2*p i) := by
      refine sum_congr rfl (fun i _ => ?_)
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hs,mul_one]

theorem fejer_transfer (ε t e e' d : ℝ) (h : t ≤ ε)
    (h1 : e ≤ t + d + e') (h2 : e' ≤ t) : e ≤ 2*ε+d := by linarith

theorem negative_energy_tail (z C : ℝ) (a b : ℕ)
    (hz : 2 ≤ z) (hc : 0 ≤ C) :
    (2:ℝ)^a*(C*z^b) ≤ C*z^(a+b) := by
  have hz' : 0 ≤ z := by linarith
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hz a)
    (mul_nonneg hc (pow_nonneg hz' b))
  rw [pow_add]
  exact h.trans_eq (by ring)

theorem boost_margin (m e r β v : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (he : m ≤ e) (hk : r ≤ β) (h : e^2 < v^2-β^2) :
    m^2+r^2 < v^2 := by
  nlinarith

theorem two_mass_margin (m e r β v : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (he : m ≤ e) (hk : r ≤ β) (h : 4*e^2 < v^2-β^2) :
    (2*m)^2+r^2 < v^2 := by nlinarith

theorem pair_momenta (m e : ℝ) (hm : 0 ≤ m) (he : 2*m < e) :
    0 < (e/2)^2-m^2 := by nlinarith

theorem rest_addition (m k e : ℝ) (h : k^2 = (e/2)^2-m^2) :
    4*(m^2+k^2)=e^2 := by linarith

theorem occurrence_count {ι : Type*} (I : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hI : I.card = M+1) (h : ∑ i ∈ I, f i ≤ M) :
    ∃ i ∈ I, f i = 0 := by
  by_contra hn
  have hc : ∑ _i ∈ I, (1:ℕ) ≤ ∑ i ∈ I, f i := by
    refine sum_le_sum (fun i hi => Nat.one_le_iff_ne_zero.mpr (fun hz => hn ⟨i,hi,hz⟩))
  simp [hI] at hc
  exact (Nat.not_succ_le_self M) (hc.trans h)

theorem numeric_gap : (2:ℝ)^2 - (3/2)^2 = 7/4 ∧
    ((2:ℝ)^2 - (3/2)^2)/4 = 7/16 := by norm_num

end UnifiedTheory.Audit.WilsonOccupiedMomenta
