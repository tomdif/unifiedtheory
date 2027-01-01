/-
  Finite comparison steps for WILSON_LATE_RECORD_BOUND.md.
  Kernel identities and the physical implications are outside this audit.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLateRecordBound
open Real Finset

theorem good_bad_square (x y a b : ℝ) :
    (x^2+y^2)*(a^2+b^2) - (x*a+y*b)^2 = (x*b-y*a)^2 := by ring

theorem erased_affinity {x y a b A : ℝ} (h : a^2+b^2 = 1)
    (hA : 0 ≤ A) (hu : A ≤ x*a+y*b) :
    A^2 ≤ x^2+y^2 := by
  have hr := good_bad_square x y a b
  rw [h,mul_one] at hr
  exact (pow_le_pow_left₀ hA hu 2).trans (by linarith only [hr,sq_nonneg (x*b-y*a)])

theorem trace_affinity_cost {p z e : ℝ} (h : p^2 ≤ 1 + 2*z*e) :
    p-1 ≤ z*e := by
  linarith only [h, sq_nonneg (p-1)]

theorem log_square_control {x : ℝ} (hx : 0 < x) :
    (x-1)^2 ≤ x^2 - 1 - 2*Real.log x := by
  linarith only [Real.log_le_sub_one_of_pos hx]

theorem integrated_control {ι : Type*} (s : Finset ι) (r x : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hx : ∀ i ∈ s, 0 < x i)
    (h1 : ∑ i ∈ s, r i = 1)
    {a b : ℝ} (ha : ∑ i ∈ s, r i*(x i)^2 ≤ 1+a)
    (hb : ∑ i ∈ s, r i*Real.log (x i) ≥ -b/4) :
    ∑ i ∈ s, r i*(x i-1)^2 ≤ a+b/2 := by
  have h : ∑ i ∈ s, r i*(x i-1)^2 ≤
      ∑ i ∈ s, (r i*(x i)^2 - r i - r i*Real.log (x i)*2) := by
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (log_square_control (hx i hi)) (hr i hi)]
  rw [sum_sub_distrib, sum_sub_distrib, ←sum_mul, h1] at h
  linarith only [ha,hb,h]

theorem next_step {p q v w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (h1 : p+q = 1) (h2 : v+w = 1) :
    √(p*v)+√(q*w) ≤ 1 := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq]
  linarith only [h1, h2, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hv,
    Real.sq_sqrt hw, sq_nonneg (√p-√v), sq_nonneg (√q-√w)]

theorem crossing_probability {ι : Type*} (s B : Finset ι) (r x : ι → ℝ)
    (hs : B ⊆ s) (hr : ∀ i ∈ s, 0 ≤ r i)
    {d K : ℝ} (hd : 0 < d)
    (hb : ∀ i ∈ B, d ≤ |x i - 1|)
    (hk : ∑ i ∈ s, r i*(x i-1)^2 ≤ K) :
    ∑ i ∈ B, r i ≤ K/d^2 := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ i ∈ B, r i*(x i-1)^2 := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i (hs hi))
      simpa only [sq_abs] using pow_le_pow_left₀ hd.le (hb i hi) 2
    _ ≤ ∑ i ∈ s, r i*(x i-1)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => mul_nonneg (hr i hi) (sq_nonneg _))
    _ ≤ K := hk

theorem rare_event_implication {x u z h d : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hz : z = x^4*u) (hh : u ≤ h) (hd : 0 ≤ d)
    (ht : h*(1+d)^4 < z) : d ≤ |x-1| := by
  have ha : 1+d < x := by
    by_contra! he
    have hpow := pow_le_pow_left₀ hx he 4
    have hm := mul_le_mul hpow hh hu (by positivity)
    linarith only [hm,hz,ht]
  exact (show d ≤ x-1 by linarith).trans (le_abs_self _)

theorem score_threshold :
    (1.09738 : ℝ)*(1+4/10000000)^4 < 1.097382 := by norm_num

theorem split_score_threshold :
    (1.09738 : ℝ)*(1+1/1000000)*(1+1/10000000)^4 < 1.097382 := by norm_num

theorem strict_threshold :
    (1.09719 : ℝ)*(1+1/1000000)*(1+1/1000000)^4 < 1.09720 := by norm_num

theorem prefix_product {r p v P R V : ℝ} (hp : p ≠ 0) (hv : v ≠ 0)
    (hP : P ≠ 0) (hV : V ≠ 0) :
    ((r*R)^2/((p*P)*(v*V))) = (r^2/(p*v))*(R^2/(P*V)) := by
  field_simp

theorem stopped_deficit {ι : Type*} (s : Finset ι) (r x : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) {d : ℝ} (hd : 0 ≤ d)
    (hb : ∑ i ∈ s, r i*x i ≤ (∑ i ∈ s, r i)*(1-d)) :
    (∑ i ∈ s, r i)*d^2 ≤ ∑ i ∈ s, r i*(x i-1)^2 := by
  have h : ∑ i ∈ s, ((r i*d^2 + r i*(x i-1)^2) -
      (r i*(2*d) - r i*x i*(2*d))) ≥ 0 := by
    exact sum_nonneg fun i hi => by
      linarith only [mul_nonneg (hr i hi) (sq_nonneg (x i-1+d))]
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←sum_mul,
     ←sum_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hb hd]

end UnifiedTheory.Audit.WilsonLateRecordBound
