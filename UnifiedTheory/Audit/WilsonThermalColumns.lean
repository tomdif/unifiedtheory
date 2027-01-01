/-
Finite comparisons for WILSON_THERMAL_COLUMNS.md.
Weights are squared magnitudes in the spectral formulas. The operator
identifications and the passage to Schwinger functions are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset
noncomputable section
namespace UnifiedTheory.Audit.WilsonThermalColumns

theorem diagonal {ι : Type*} (t : Finset ι) (B : ι → ι → ℝ)
    (h : ∀ i ∈ t, ∀ j ∈ t, 0 ≤ B i j) :
    ∑ i ∈ t, B i i ≤ ∑ i ∈ t, ∑ j ∈ t, B i j := by
  refine sum_le_sum (fun i hi => ?_)
  exact single_le_sum (h i hi) hi

/-- Pair the (i,j) and (j,i) terms before moving apart the copies. -/
theorem midpoint {ι : Type*} (t : Finset ι) (x y : ι → ℝ)
    (B : ι → ι → ℝ) (hb : ∀ i ∈ t, ∀ j ∈ t, 0 ≤ B i j)
    (hs : ∀ i j, B i j = B j i) :
    ∑ i ∈ t, ∑ j ∈ t, B i j * (x i*y i) * (x j*y j) ≤
      ∑ i ∈ t, ∑ j ∈ t, B i j * x i^2 * y j^2 := by
  have h : 2 * (∑ i ∈ t, ∑ j ∈ t, B i j * (x i*y i) * (x j*y j)) ≤
      ∑ i ∈ t, ∑ j ∈ t, (B i j*x i^2*y j^2+B j i*x j^2*y i^2) := by
    rw [mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun j hj => ?_)
    rw [hs j i]
    linarith [mul_nonneg (hb i hi j hj) (sq_nonneg (x i*y j-x j*y i))]
  have e : (∑ i ∈ t, ∑ j ∈ t, B j i*x j^2*y i^2) =
      ∑ i ∈ t, ∑ j ∈ t, B i j*x i^2*y j^2 := by rw [sum_comm]
  simp only [sum_add_distrib] at h
  rw [e] at h
  linarith

theorem weighted_cs {ι : Type*} (t : Finset ι) (p r : ι → ℝ)
    (hp : ∀ i ∈ t, 0 ≤ p i) :
    (∑ i ∈ t, p i*r i)^2 ≤ (∑ i ∈ t, p i) * ∑ i ∈ t, p i*r i^2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul t hp ?_ ?_
  · exact fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  · intros
    ring

theorem column_bound {ι : Type*} (t s : Finset ι) (p r : ι → ℝ) (Q : ℝ)
    (hp : ∀ i ∈ t, 0 ≤ p i) (hs : s ⊆ t)
    (hq : ∑ i ∈ t, p i*r i^2 ≤ Q) :
    (∑ i ∈ s, p i*r i)^2 ≤ (∑ i ∈ s, p i) * Q := by
  have hps : ∀ i ∈ s, 0 ≤ p i := fun i hi => hp i (hs hi)
  refine (weighted_cs s p r hps).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg hps))
  exact le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i hi _ =>
    mul_nonneg (hp i hi) (sq_nonneg _))) hq

theorem variance {ι : Type*} (t : Finset ι) (p r : ι → ℝ) (C Q : ℝ)
    (hp : ∑ i ∈ t, p i = 1) (hc : ∑ i ∈ t, p i*r i = C)
    (hq : ∑ i ∈ t, p i*r i^2 ≤ Q) :
    ∑ i ∈ t, p i*(r i-C)^2 ≤ Q-C^2 := by
  calc
    _ = ∑ i ∈ t, (p i*r i^2 - p i*r i*(2*C) + p i*C^2) := by
      refine sum_congr rfl (fun i _ => ?_)
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hp, hc]
      linarith

theorem selected_mean (p v r C : ℝ) (hp : 0 < p)
    (h : (p*r-p*C)^2 ≤ p*v) :
    p*(r-C)^2 ≤ v := by
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem diagonal_center (a b x y : ℝ) (h : a^2*x ≤ b*y) :
    a*(a*x+y) ≤ (a+b)*y := by linarith

theorem low_band (a b x y z Q : ℝ) (ha : 0 < a) (hs : a+b=1)
    (hc : a*x ≤ b*y) (hl : 0 ≤ z) (hu : z ≤ x+y)
    (hn : y^2 ≤ b*Q) :
    (a*z)^2 ≤ b*Q := by
  have hb : a*z ≤ y := by
    have ht := mul_le_mul_of_nonneg_left hu ha.le
    nlinarith [congrArg (fun u => u*y) hs]
  have hp : 0 ≤ a*z := mul_nonneg ha.le hl
  nlinarith

theorem odds (a b U : ℝ) (ha : a*(1+U)=1) (hb : a+b=1) :
    b = a^2*U*(1+U) := by
  have h : a*U=b := by linarith
  calc
    _ = (a*U)*(a*(1+U)) := by rw [ha, h, mul_one]
    _ = _ := by ring

/-- Split a shifted pairing into columns before comparing the good part. -/
theorem shifted (R R0 X Y a b Q : ℝ) (h : R ≤ R0+X+Y)
    (hs : a+b=1) (hx : a*X ≤ b*Y)
    (ha : 0 < a) (hc : Y^2 ≤ b*Q) (hl : 0 ≤ R-R0) :
    (a*(R-R0))^2 ≤ b*Q :=
  low_band a b X Y (R-R0) Q ha hs hx hl (by linarith) hc

theorem lost_mass (p q c u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1)
    (hu : p*u^2 + q*v^2 ≤ c)
    (h : p*u+q*v=0) :
    (p*u)^2 ≤ p*q*c := by
  have e : (p*u)^2 = p*q*(p*u^2+q*v^2) := by
    calc
      _ = (p*u)^2 * (p+q) := by rw [hs, mul_one]
      _ = q*(p*u)^2 + p*(q*v)^2 := by rw [show q*v = -(p*u) by linarith]; ring
      _ = _ := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg hp hq)

theorem later_error (e a b c : ℝ)
    (ha : 0 ≤ a) (hb : b^2 ≤ e)
    (hc : c^2 ≤ e) :
    (a*b+c)^2 ≤ (a+1)^2*e := by
  have h : 2*b*c ≤ 2*e := by nlinarith [sq_nonneg (b-c)]
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg a),
    mul_le_mul_of_nonneg_left h ha]

theorem fixed_seed (a b : ℝ) (ha : a = 99/100) (hb : a+b=1) :
    b/a^2 < 103/10000 := by
  have he : b = 1/100 := by linarith
  rw [ha, he]
  norm_num

end UnifiedTheory.Audit.WilsonThermalColumns

