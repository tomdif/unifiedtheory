/-
  Likelihood ratios, information loss and weak variance in the four-cut argument.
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
namespace UnifiedTheory.Audit.WilsonSingleFieldFinite
open Finset
open scoped RealInnerProductSpace


theorem cross_ratio (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) :
    (a*c*b/d) / ((a*e/d)*(f*b/d)) = c*d/(e*f) := by
  field_simp

theorem paired_difference (u v w y : ℝ) :
    (u+v-y)-(w+w-y)=u+v-2*w := by ring

theorem one_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : ι → ℝ) (k : ι → κ → ℝ) (hk : ∀ i j, 0 ≤ k i j)
    (hm : ∀ i, ∑ j, k i j=1) :
    ∑ i, ∑ j, |p i*k i j - q i*k i j| = ∑ i, |p i-q i| := by
  apply sum_congr rfl
  intro i _
  simp_rw [← sub_mul, abs_mul, abs_of_nonneg (hk i _)]
  rw [← mul_sum, hm, mul_one]

theorem stationary_swap (x y z : ℝ) (hx : |x| ≤ z) (hy : |y| ≤ z) :
    |x-y| ≤ 2*z := (abs_sub _ _).trans (by linarith)

theorem log_tail_budget (x b p : ℝ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : b ≤ 1032*p) (hl : 0 ≤ x) (hu : x ≤ 2048*p) :
    |x-b| ≤ 2048*p := by
  rw [abs_le]
  constructor <;> linarith

theorem density_root_loss (x y : ℝ) :
    (x-y)^2=x^2+y^2-2*x*y := by ring

theorem vector_phase_lower (p x y : ℝ)
    (hp : 0 ≤ p) (hxy : 0 ≤ x*y) :
    p*(x-y)^2 ≤ p*(x^2+y^2) := by
  apply mul_le_mul_of_nonneg_left _ hp
  nlinarith

theorem integration_scalar (p q v s t C e : ℝ)
    (h : v/2 ≤ p+q) (hp : p ≤ C*s+e) (hq : q ≤ C*t+e) :
    v ≤ 2*C*(s+t)+4*e := by linarith

theorem affinity_from_means {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 ≤ a i)
    (hu : ∀ i, a i ≤ 1) :
    (∑ i, w i*(a i)^2) ≤ ∑ i, w i*a i := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  nlinarith [hl i,hu i]

theorem average_drop {ι : Type*} [Fintype ι] (v : ι → ℝ) (b : ℝ)
    (h : ∑ i, v i ≤ b) (hn : 0 < Fintype.card ι) :
    ∃ i, (Fintype.card ι : ℝ) * v i ≤ b := by
  by_contra! h'
  have hne : (univ : Finset ι).Nonempty := univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp hn)
  have hlt := sum_lt_sum_of_nonempty hne (fun i _ => h' i)
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hlt
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) hlt

theorem telescope_drop (I : ℕ → ℝ) (T : ℕ) (h : 0 ≤ I T) :
    (∑ i ∈ range T, (I i-I (i+1))) ≤ I 0 := by
  have ht := sum_range_sub I T
  rw [sum_sub_distrib] at ht ⊢
  linarith

theorem weak_information (d C b T e v h r : ℝ)
    (hc : 0 ≤ C) (ht : 0 < T)
    (hw : T*h ≤ d*b) (hv : v ≤ 2*C*h+4*e) (hr : r ≤ 2*v) :
    r ≤ 4*C*d*b/T + 8*e := by
  have hh := mul_le_mul_of_nonneg_left hw hc
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  have h1 : r-8*e ≤ 4*C*h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 ht.le]

theorem tv_coupling (x y z a t : ℝ)
    (hx : x ≤ y+a) (hy : y ≤ z+a) (hz : z ≤ t) :
    x ≤ t+2*a := by linarith

theorem variance_integral (v w e t a : ℝ)
    (hv : v=w+2*t) (ht : t ≤ e/2+a) (hw : w ≤ a) :
    v ≤ e+3*a := by linarith

theorem information_chain (T : ℕ) (d C e v : ℝ) (I H : ℕ → ℝ)
    (ht : 0 < (T:ℝ)) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hI : 0 ≤ I T)
    (hH : ∀ i ∈ range T, H i ≤ d*(I i-I (i+1)))
    (hv : ∀ i ∈ range T, v ≤ 4*C*H i + 8*e) :
    v ≤ 4*C*d*I 0/(T:ℝ)+8*e := by
  have hsum : ∑ i ∈ range T, H i ≤ d*I 0 := by
    refine le_trans (sum_le_sum hH) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (telescope_drop I T hI) hd
  have hl : (T:ℝ)*(v-8*e) ≤ 4*C*(∑ i ∈ range T, H i) := by
    have he : ∑ i ∈ range T, (v-8*e) ≤ ∑ i ∈ range T, 4*C*H i :=
      sum_le_sum (fun i hi => by linarith [hv i hi])
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at he
    exact he
  rw [← sub_le_iff_le_add, le_div_iff₀ ht, mul_comm]
  exact hl.trans (by
    have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4*C by positivity)
    linarith)

theorem squared_root_to_tv {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∑ i, (a i)^2=1) (hb : ∑ i, (b i)^2=1) :
    (∑ i, |(a i)^2-(b i)^2|)^2 ≤ 4*∑ i, (a i-b i)^2 := by
  have hp : ∑ i, (a i+b i)^2 ≤ 4 := by
    have h : ∑ i, (a i+b i)^2 ≤ ∑ i, (2*(a i)^2+2*(b i)^2) :=
      sum_le_sum (fun i _ => by nlinarith [sq_nonneg (a i-b i)])
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha, hb] at h
    linarith
  have h := sum_mul_sq_le_sq_mul_sq (s:=univ) (f:=fun i => |a i+b i|)
    (g:=fun i => |a i-b i|)
  simp_rw [← abs_mul, show ∀ i, (a i+b i)*(a i-b i)=(a i)^2-(b i)^2 from
    fun i => by ring, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right hp (sum_nonneg fun i _ => sq_nonneg _))

end UnifiedTheory.Audit.WilsonSingleFieldFinite
