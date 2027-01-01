/-
  Finite sums for affinity, paired assignments, second moments and overlaps.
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
namespace UnifiedTheory.Audit.WilsonKleinAffinity
open Finset
open scoped RealInnerProductSpace

theorem product_sqrt (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a*b*(c*d)) = Real.sqrt a * Real.sqrt b *
                   Real.sqrt c * Real.sqrt d := by
  rw [Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul ha, Real.sqrt_mul hc]
  ring

theorem square_assignment {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (H : ι → κ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ d ∈ t, H a c*H b d*H a d*H b c)
    = ∑ a ∈ s, ∑ b ∈ s, (∑ c ∈ t, H a c*H b c)^2 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem forget {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i ∈ s, Real.sqrt (p i)*Real.sqrt (q i))^2 ≤
                   (∑ i ∈ s, p i)*(∑ i ∈ s, q i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
                                                (fun i => Real.sqrt (q i))
  simp_rw [Real.sq_sqrt (hp _), Real.sq_sqrt (hq _)] at h
  exact h

theorem pair_order (x y : ℝ) : x*y = min x y * max x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

theorem overlap {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h1 : ∑ i ∈ s, p i = 1) (h2 : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, Real.sqrt (p i*q i))^2 ≤
       (∑ i ∈ s, min (p i) (q i))*(2-∑ i ∈ s, min (p i) (q i)) := by
  have h := forget s (fun i => min (p i) (q i)) (fun i => max (p i) (q i))
      (fun i => le_min (hp i) (hq i)) (fun i => (hp i).trans (le_max_left _ _))
  have hz : (∑ i ∈ s, max (p i) (q i)) = 2-∑ i ∈ s, min (p i) (q i) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← Finset.sum_add_distrib]
    simp_rw [max_add_min, Finset.sum_add_distrib, h1, h2]
    norm_num
  rw [hz] at h
  have hpq (i : ι) : Real.sqrt (p i*q i) =
      Real.sqrt (min (p i) (q i)) * Real.sqrt (max (p i) (q i)) := by
    rw [pair_order, Real.sqrt_mul (le_min (hp i) (hq i))]
  simp_rw [hpq]
  exact h

theorem overlap_floor (f z : ℝ) (h : f^2 ≤ z*(2-z)) : f^2/2 ≤ z := by
  nlinarith [sq_nonneg z]

theorem s_mass {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i^2)^2 ≤ (s.card:ℝ)*∑ i ∈ s, x i^4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
                                                (fun i => x i ^ 2)
  simpa [← pow_mul] using h

theorem retained (F L T : ℝ) (hl : 0 ≤ L) (ha : L ≤ F) (ht : F^2 ≤ T) :
    L^2 ≤ T := (pow_le_pow_left₀ hl ha 2).trans ht

end UnifiedTheory.Audit.WilsonKleinAffinity
