/-
  Finite projection row estimates and the skew approximation bound.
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
namespace UnifiedTheory.Audit.WilsonSkewRank
open Finset
open scoped RealInnerProductSpace


theorem row_average {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (D : ι → ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ s, D i j ≤ r) :
    ∑ i ∈ s, ∑ j ∈ s, (p i)^2 * D i j ≤ (∑ i ∈ s, (p i)^2) * r := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)

theorem weighted_symmetric {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (D : ι → ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ s, D i j ≤ r)
    (hd : ∀ i j, D i j = D j i) :
    ∑ i ∈ s, ∑ j ∈ s, ((p i)^2+(p j)^2)*D i j ≤
      2*(∑ i ∈ s, (p i)^2)*r := by
  have h1 := row_average s p D r h
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (p j)^2 * D i j =
      ∑ i ∈ s, ∑ j ∈ s, (p i)^2 * D i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hd j i]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

theorem diagonal_cost (x e : ℝ)
    (h : 1/2 ≤ 2*e+2*x) (hs : x^2 = e) :
    1/24 < e := by
  by_contra! hle
  have h1 : (5:ℝ)/24 ≤ x := by linarith
  nlinarith

theorem rank_inequality (e k : ℝ)
    (h : 1/2 ≤ 2*k*e+2*Real.sqrt (k*e))
    (he : 0 ≤ e) (hk : 0 < k) :
    1/(24*k) ≤ e := by
  have h1 := diagonal_cost (Real.sqrt (k*e)) (k*e)
    (by linarith) (Real.sq_sqrt (by positivity))
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem singular_remainder (r x y z : ℝ) (hx : x ≤ 1)
    (h : z ≤ x-y+r^2*y) :
    (1-r^2)*(1-x+y) ≤ 1-z := by
  nlinarith only [h, mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hx)]

theorem channel_defect (ρ k s L x : ℝ) (hk : 0<k)
    (hr : ρ^2 ≤ 1) (hs : 1/(24*k) ≤ s)
    (hl : (1-ρ^2)*s ≤ 1-L^2) (hx : x ≤ L) :
    (1-ρ^2)/(48*k) ≤ 1-x := by
  have h1 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr)
  have h2 : (1-ρ^2)*(1/(24*k)) ≤ 2*(1-x) := by
    nlinarith [sq_nonneg (1-L)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h2
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem threshold_count (J d s : ℝ) (hs : 0 < s)
    (h : d*s^2 ≤ J) : d ≤ J/s^2 := by
  rwa [le_div_iff₀ (by positivity)]

theorem charge_fraction (a b m M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (h : m ≤ M) :
    a*b/(1+M^2) ≤ a*b/(1+m^2) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

theorem marginals_sum (N d r : ℝ)
    (h : r ≤ 1/(1+d^2)) (hd : 0 ≤ d) (hN : d ≤ N) (hr : 0 ≤ r) :
    r*(1+d^2) ≤ 1 ∧ r*(1+d^2) ≤ r*(1+N^2) := by
  rw [le_div_iff₀ (by positivity)] at h
  exact ⟨h, mul_le_mul_of_nonneg_left (by nlinarith) hr⟩

theorem kernel_residual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (hu : ‖u‖ ≤ 1) :
    |1-‖u-v‖^2| ≤ 1-‖u‖^2+‖v‖^2+2*‖v‖ := by
  have h1 := real_inner_le_norm u v
  have h2 := real_inner_le_norm (-u) v
  rw [norm_neg, inner_neg_left] at h2
  rw [abs_le, norm_sub_sq_real]
  constructor <;> nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg ‖v‖]

theorem probability_budget (δ c V r p : ℝ) (h : 0 < c)
    (h1 : c*r ≤ δ*V) (h2 : p ≤ r) : p ≤ δ*V/c := by
  rw [le_div_iff₀ h]
  nlinarith

end UnifiedTheory.Audit.WilsonSkewRank

