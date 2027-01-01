/-
  Deductions for WILSON_TYPICAL_ORBIT.md. Local conditional estimates,
  independent clocks, asymptotic bounds and the lattice law remain inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonTypicalOrbit
open Finset Real

theorem nested_variance {ι : Type*} (s : Finset ι) (p f g : ι → ℝ)
    (ho : ∑ i ∈ s, p i*(f i-g i)*g i = 0) :
    ∑ i ∈ s, p i*(f i-g i)^2 =
    ∑ i ∈ s, p i*f i^2 - ∑ i ∈ s, p i*g i^2 := by
  have he : ∑ i ∈ s, p i*(f i-g i)^2 =
      ∑ i ∈ s, (p i*f i^2 - p i*g i^2 - 2*(p i*(f i-g i)*g i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ho]
  ring

theorem binomial_smoothing (n : ℕ) (a w : ℕ → ℝ) (B u : ℝ)
    (hu : 0 ≤ u) (h0 : 0 ≤ a 0) (hn : a n ≤ B)
    (hw : ∀ i < n, w i ≤ u) (ha : ∀ i < n, a i ≤ a (i+1)) :
    ∑ i ∈ range n, w i*(a (i+1)-a i) ≤ u*B := by
  calc
    _ ≤ ∑ i ∈ range n, u*(a (i+1)-a i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hw i (mem_range.mp hi))
          (sub_nonneg.mpr (ha i (mem_range.mp hi)))
    _ = u*(a n-a 0) := by rw [← Finset.mul_sum,Finset.sum_range_sub]
    _ ≤ u*B := mul_le_mul_of_nonneg_left (by linarith) hu

theorem fourier_square {x y : ℝ} (h : x^2+y^2 = 1) (p : ℝ) :
    (1-p+p*x)^2+(p*y)^2 = 1-2*p*(1-p)*(1-x) := by
  linear_combination p^2*h

theorem ratio_error {a b c d ν K : ℝ} (hn : 0 < ν) (hb : ν ≤ b)
    (hd : ν ≤ d) (hc : |c| ≤ K*d) :
    |a/b-c/d| ≤ (|a-c|+K*|b-d|)/ν := by
  have hb' : 0 < b := lt_of_lt_of_le hn hb
  have hd' : 0 < d := lt_of_lt_of_le hn hd
  have he : a/b-c/d = ((a-c)-(c/d)*(b-d))/b := by field_simp; ring
  have hk : |c/d| ≤ K := by
    rw [abs_div,abs_of_pos hd',div_le_iff₀ hd']
    exact hc
  rw [he,abs_div,abs_of_pos hb']
  calc
    _ ≤ |(a-c)-(c/d)*(b-d)|/ν :=
      div_le_div_of_nonneg_left (abs_nonneg _) hn hb
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (abs_nonneg _))

theorem score_floor {x y z C : ℝ} (h : 1-C ≤ x-y^2-z)
    (h1 : x-y^2-z ≤ x-y^2) : 1-C ≤ x-y^2 := h.trans h1

theorem good_denominator {ι : Type*} (s : Finset ι) (a u : ι → ℝ)
    {i : ι} {ν : ℝ} (hi : i ∈ s) (hp : ν ≤ a i) (he : u i = 1)
    (hw : ∀ j ∈ s, 0 ≤ a j*u j) :
    ν ≤ ∑ j ∈ s, a j*u j := by
  have h := Finset.single_le_sum hw hi
  rw [he,mul_one] at h
  exact hp.trans h

theorem normalize {ι : Type*} (s : Finset ι) (a u : ι → ℝ) (ν : ℝ)
    (hn : 0 < ν) (hs : ν ≤ ∑ i ∈ s, a i*u i) :
    ∑ i ∈ s, a i*(u i/max ν (∑ j ∈ s, a j*u j)) = 1 := by
  simp_rw [max_eq_right hs,← mul_div_assoc]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le hn hs))]

theorem diagonal {ν x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/ν) :
    x^2 ≤ x/ν := by
  rw [sq,show x/ν = x*(1/ν) by ring]
  exact mul_le_mul_of_nonneg_left hu hx

theorem omit_one {x y z ν : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/ν) :
    x*z ≤ y*z + |x-y|/ν := by
  have h := mul_le_mul (le_abs_self (x-y)) hu hz (abs_nonneg _)
  rw [← mul_div_assoc,mul_one] at h
  linarith

theorem pair_average {ι : Type*} (s : Finset ι) (p x y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, y i ≤ 1) (hm : ∑ i ∈ s, p i*x i ≤ 1) :
    ∑ i ∈ s, p i*x i*y i ≤ 1 := by
  apply le_trans _ hm
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_of_le_one_right (mul_nonneg (hp i hi) (hx i hi)) (hy i hi)

theorem count_threshold {Z M p ν k : ℝ} (hm : 0 < M) (hp : 0 < p)
    (hn : 0 < ν) (hz : 1/2 ≤ Z) (h : Z ≤ k/ν/(M*p)) :
    M*p*ν/2 ≤ k := by
  have e := (le_div_iff₀ (mul_pos hm hp)).mp (hz.trans h)
  have f := (le_div_iff₀ hn).mp e
  linarith

theorem concentration {ι : Type*} (s : Finset ι) (p z : ι → ℝ)
    (h : ∑ i ∈ s, p i = 1) {δ ε : ℝ}
    (h1 : 1-δ ≤ ∑ i ∈ s, p i*z i) (h2 : ∑ i ∈ s, p i*(z i)^2 ≤ 1+ε) :
    ∑ i ∈ s, p i*(z i-1)^2 ≤ ε+2*δ := by
  have he : ∑ i ∈ s, p i*(z i-1)^2 =
      ∑ i ∈ s, (p i*(z i)^2-2*(p i*z i)+p i) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h]
  linarith

theorem two_counts {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1-y/(x+y) = x/(x+y) := by field_simp; ring

theorem good_fraction {N T E c : ℝ} (hc : 0 < c) (hN : c ≤ N)
    (hT : 0 ≤ T) (h : T ≤ E) : T/N ≤ E/c :=
  (div_le_div_of_nonneg_right h (hc.le.trans hN)).trans
     (div_le_div_of_nonneg_left (hT.trans h) hc hN)

theorem clock_error {ι : Type*} (s : Finset ι) (a : ι → ℝ) {D : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ i ∈ s, a i ≤ D) :
    ∑ i ∈ s, (a i)^2 ≤ s.card*D^2 := by
  calc
    _ ≤ ∑ _i ∈ s, D^2 := Finset.sum_le_sum fun i hi =>
        pow_le_pow_left₀ (ha i hi) (hd i hi) 2
    _ = _ := by simp

theorem log_lower {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    x/(1+x) ≤ Real.log (1+y) := by
  have hp : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h1 := Real.log_le_log hp (by linarith : 1+x ≤ 1+y)
  rw [show x/(1+x) = 1-(1+x)⁻¹ by field_simp; ring]
  linarith

theorem coefficient : (4:ℝ)/3 > 0 ∧ (1-(1:ℝ)/4)*(2/3)*5 > 2 := by norm_num

end UnifiedTheory.Audit.WilsonTypicalOrbit
