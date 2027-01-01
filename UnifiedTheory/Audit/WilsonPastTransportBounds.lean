/-
  Parity, two-time derivatives and cancellation for transported forms.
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
namespace UnifiedTheory.Audit.WilsonPastTransportBounds
open Finset
open scoped RealInnerProductSpace

def eps (p : Bool) : ℝ := if p then -1 else 1

theorem covariance_past (s v : ℝ) :
    -(1-v)*s - s*v = -s := by ring

theorem moving_derivative (p h : Bool) :
    eps (p && xor h p) = eps (p && (!h)) := by
  cases p <;> cases h <;> rfl

theorem drift_hessian_swap (j k : Bool) :
    eps j * eps (j && k) = eps (j && (!k)) := by
  cases j <;> cases k <;> norm_num [eps]

theorem earlier_reordering (j k l : Bool) :
    eps (xor j k && l) * eps (xor j k && xor j l) * eps (j && (!k)) = 1 := by
  cases j <;> cases k <;> cases l <;> norm_num [eps]

theorem two_tangent_exchange (i k j l : Bool) :
    eps (j && xor i l) * eps (l && xor k j) *
    eps (xor k j && xor i l) * eps (j && l) = eps (i && k) := by
  cases i <;> cases k <;> cases j <;> cases l <;> norm_num [eps]

theorem eps_square (b : Bool) : eps b * eps b = 1 := by
  cases b <;> norm_num [eps]

theorem skew_pair_kills (p : Bool) (b c x y : ℝ)
    (h : c = -eps p * b) (k : y = eps p * x) :
    b * x + c * y = 0 := by
  rw [h,k]
  cases p <;> simp [eps]

theorem paired_indices {ι : Type*} (s : Finset ι) (v : ι → ι → ℝ)
    (h : ∀ i ∈ s, ∀ k ∈ s, v i k + v k i = 0) :
    ∑ i ∈ s, ∑ k ∈ s, v i k = 0 := by
  have hz : (∑ i ∈ s, ∑ k ∈ s, (v i k + v k i)) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    exact sum_eq_zero fun k hk => h i hi k hk
  simp_rw [sum_add_distrib] at hz
  have he : (∑ i ∈ s, ∑ k ∈ s, v k i) = ∑ k ∈ s, ∑ i ∈ s, v k i :=
    Finset.sum_comm
  rw [he] at hz
  linarith

theorem graded_skew_contraction {ι : Type*} (s : Finset ι)
    (p : ι → Bool) (b f : ι → ι → ℝ)
    (hb : ∀ i k, b k i = -eps (p i && p k) * b i k)
    (hf : ∀ i k, f k i = eps (p i && p k) * f i k) :
    ∑ i ∈ s, ∑ k ∈ s, b i k * f i k = 0 := by
  exact paired_indices s (fun i k => b i k * f i k)
    fun i _ k _ => skew_pair_kills _ _ _ _ _ (hb i k) (hf i k)

theorem split_derivative (b x y : ℝ) :
    b*x + (-b)*y = b/2*(x-y) + (-b)/2*(y-x) := by ring

theorem exterior_derivative (du dv duv dvu : ℝ)
    (h : du = -dv) (k : duv = dvu) :
    (du + duv) - (dv + dvu) = 2 * du := by linarith

end UnifiedTheory.Audit.WilsonPastTransportBounds

