/-
  Algebra of compact pair interpolation and retained events.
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
namespace UnifiedTheory.Audit.WilsonRawBridgeChecks
open Finset
open scoped RealInnerProductSpace

section Pair
variable {G : Type*} [Group G]

def move (u : G → G) (x : G × G) : G × G :=
   (x.1 * u (x.1⁻¹ * x.2), x.2 * u (x.1⁻¹ * x.2))

theorem relative_fixed (u : G → G) (hu : ∀ r, r * u r = u r * r)
    (x : G × G) : (move u x).1⁻¹ * (move u x).2 = x.1⁻¹ * x.2 := by
  let r := x.1⁻¹ * x.2
  change (x.1 * u r)⁻¹ * (x.2 * u r) = r
  rw [mul_inv_rev, mul_assoc, ← mul_assoc x.1⁻¹ x.2]
  change (u r)⁻¹ * (r * u r) = r
  rw [hu r,inv_mul_cancel_left]

theorem commute_reciprocal (u : G → G) (hu : ∀ r, r * u r = u r * r)
    (r : G) : r * (u r)⁻¹ = (u r)⁻¹ * r := by
  apply mul_left_cancel (a := u r)
  rw [mul_inv_cancel_left, ← mul_assoc, ← hu r, mul_assoc, mul_inv_cancel, mul_one]

theorem move_inverse (u : G → G) (hu : ∀ r, r * u r = u r * r)
    (x : G × G) : move (fun r => (u r)⁻¹) (move u x) = x := by
  have h := relative_fixed u hu x
  change ((move u x).1 * (u ((move u x).1⁻¹ * (move u x).2))⁻¹,
          (move u x).2 * (u ((move u x).1⁻¹ * (move u x).2))⁻¹) = x
  rw [h]
  simp [move]

def pairEquiv (u : G → G) (hu : ∀ r, r * u r = u r * r) :
    G × G ≃ G × G where
  toFun := move u
  invFun := move (fun r => (u r)⁻¹)
  left_inv := move_inverse u hu
  right_inv := by
    intro x
    simpa using move_inverse (fun r => (u r)⁻¹) (commute_reciprocal u hu) x

theorem finite_reindex [Fintype G] (u : G → G) (hu : ∀ r, r * u r = u r * r)
    (a : G × G → ℝ) :
    ∑ x : G × G, a (move u x) = ∑ x : G × G, a x := by
  exact Equiv.sum_comp (pairEquiv u hu) a

end Pair

theorem positive_split (g₁ g₂ k : ℝ) (h : k ≤ g₁*g₂) :
    0 ≤ g₁*g₂-k ∧ k+(g₁*g₂-k) = g₁*g₂ := by
  exact ⟨by linarith,by ring⟩

theorem weighted_swap (a b c d : ℝ) (h : a*b = c*d) (w : ℝ) :
    (a*b-w) = (c*d-w) := by rw [h]

theorem exchange_product (a b c d p q : ℝ) :
    (a*b)*(c*d)*(p*q) = (c*b)*(a*d)*(q*p) := by ring

theorem ratio_cost (p q z : ℝ) (hq : 0 < q) :
    q*(z*p/q)^2 = z^2*p*(p/q) := by field_simp

theorem auxiliary_redraw (f g w p : ℝ) (hp : 0 ≤ p) :
    p*(f-g)^2 ≤ 2*p*((f-w)^2+(g-w)^2) := by
  have h : (f-g)^2 ≤ 2*((f-w)^2+(g-w)^2) := by
    nlinarith [sq_nonneg (f+g-2*w)]
  linarith [mul_le_mul_of_nonneg_left h hp]

theorem projection_variance {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    (∑ i, p i*f i)^2 ≤ ∑ i, p i*f i^2 := by
  let a := ∑ i, p i*f i
  have hx : 0 ≤ ∑ i, p i*(f i-a)^2 := by
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have id : (∑ i, p i * (f i-a)^2) =
      (∑ i, p i*f i^2) - 2*a*(∑ i, p i*f i) + a^2*(∑ i, p i) := by
    calc
      _ = ∑ i, (p i*f i^2 - 2*a*(p i*f i) + a^2*p i) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [id,h] at hx
  unfold a at hx
  linarith

theorem clock_difference (d : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    x*d 0 = x*d n+∑ i ∈ range n, x*(d i-d (i+1)) := by
  rw [← mul_sum, sum_range_sub' d]
  ring

theorem gain_exponent (p : ℝ) (hp : 1 < p) :
    2*p/(p+1) = 1+(p-1)/(p+1) := by
  have h : 0 < p+1 := by linarith
  field_simp
  ring

end UnifiedTheory.Audit.WilsonRawBridgeChecks
