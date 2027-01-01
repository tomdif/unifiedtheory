/-
Some structural identities in WILSON_SLICE_CURVATURE, WILSON_BOUNDARY_WARD,
WILSON_SECOND_WARD and WILSON_WEAK_PURITY. Integrals, domain conditions,
kernel estimates, norm bounds on the Wilson field and limits are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonBoundaryWard

section Skew

variable {V : Type*}

/-- The sign argument on any common invariant domain of words. -/
theorem skew_power (pair : V → V → ℝ) (L : V → V)
    (hs : ∀ x y, pair x (L y) = -pair (L x) y)
    (n : ℕ) (x y : V) :
    pair x (L^[n] y) = (-1 : ℝ)^n * pair (L^[n] x) y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hs, ih]
    ring

theorem skew_sign (pair : V → V → ℝ) (L : V → V)
    (hs : ∀ x y, pair x (L y) = -pair (L x) y)
    (hp : ∀ x, 0 ≤ pair x x)
    (m : ℕ) (x : V) :
    pair x (L^[(2*m+1)+(2*m+1)] x) ≤ 0 := by
  rw [Function.iterate_add_apply, skew_power pair L hs,
      pow_add, pow_mul]
  norm_num
  exact hp _

/-- For the derivative graphs, let r be removed arrows, f be frame
pairs, u be uncovered sinks. The remaining power is r + 2*f - u. -/
theorem spare (r f u j k : ℕ) (hk : u ≤ k) (hj : j ≤ k+f)
    (h : u ≤ r+2*f) :
    u ≤ r+2*f ∧ 2*j+u ≤ 3*k+(r+2*f) := by
  exact ⟨h, by omega⟩

theorem moment_root (x r c : ℝ) (m : ℕ)
    (hx : 0 < x) (h : x^(m+2) ≤ c*r^2*x^m) :
    x^2 ≤ c*r^2 := by
  apply le_of_mul_le_mul_right _ (pow_pos hx m)
  rw [mul_comm (x^2), ← pow_add]
  exact h

end Skew

section Projection

variable {V : Type*} [AddCommGroup V]
  (pair : V → V → ℝ) (P : V → V)
  (hl : ∀ x y z, pair (x+y) z = pair x z + pair y z)
  (hr : ∀ x y z, pair x (y+z) = pair x y + pair x z)
  (hs : ∀ x y, pair x (P y) = pair (P x) y)

/- v and w here are the two exact (curl) pieces of the
Hodge decompositions of differences of consecutive test forms. -/
include hl hr hs in
theorem projected_step {p q p' q' v w : V}
    (ha : P p = P p'+v) (hb : P q = P q'+w) :
    pair p (P q) = pair v q + pair p' w + pair p' (P q') := by
  rw [hs p q, ha, hl, ← hs p' q, hb, hr]
  ring

theorem two_differences (a b u v : ℝ) :
    a*b-u*v = (a-u)*b + u*(b-v) := by ring

/-- There is no contribution from the common root color in a
contraction against an antisymmetric tensor. -/
theorem skew_contraction {ι : Type*} [Fintype ι] (a h : ι → ι → ℝ)
    (ha : ∀ i j, a i j = -a j i) (hh : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j, a i j*h i j = 0 := by
  have e : (∑ i, ∑ j, a i j*h i j) = -(∑ i, ∑ j, a i j*h i j) := by
    trans (∑ i, ∑ j, a j i*h j i)
    · exact sum_comm
    simp only [← sum_neg_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [ha j i, hh j i, neg_mul]
  linarith

end Projection

section Products

variable {ι : Type*} [Fintype ι]

/-- Weighted incidence estimate for a family of tree paths. -/
theorem average_paths {κ : Type*} [Fintype κ] (f : ι → ℝ) (a : κ → ℝ)
    (N : ι → κ → ℝ) (k n : ℝ) (ha : ∀ j, 0 ≤ a j)
    (hk : 0 ≤ k) (h : ∀ j, ∑ i, f i * N i j ≤ k) (hs : ∑ j, a j ≤ n) :
    (∑ i, f i * ∑ j, a j * N i j) ≤ k*n := by
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hk)
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  simp only [mul_left_comm (f _) (a j), ← mul_sum]
  rw [mul_comm k]
  exact mul_le_mul_of_nonneg_left (h j) (ha j)

omit [Fintype ι] in
/-- The second integration by parts retains a mixed force. -/
theorem two_ward (pair : (ι → ℝ) → (ι → ℝ) → ℝ)
    (hl : ∀ x y z, pair (x+y) z = pair x z + pair y z)
    (hr : ∀ x y z, pair x (y+z) = pair x y + pair x z)
    (p q u v f g : ι → ℝ) (M : ℝ)
    (hp : p = u+f) (hq : q = v+g)
    (ha : pair u q = 0) (hb : pair f v = M) :
    pair p q = pair f g + M := by
  rw [hp, hl, ha, zero_add, hq, hr, hb, add_comm]

theorem mixed_force (s r m e : ℝ) (ha : -r ≤ s) (hb : s ≤ r)
    (hc : -e ≤ m) (hd : m ≤ e) :
    -(r+e) ≤ s-m ∧ s-m ≤ r+e := by constructor <;> linarith

omit [Fintype ι] in
theorem swap_single (A B : ι → ℝ) (F : ι → ι → ℝ) (x y u v : ι) :
    ((F x y + A x + B y)+(F u v + A u + B v)) -
       ((F x v + A x + B v)+(F u y + A u + B y)) =
    F x y + F u v - F x v - F u y := by ring

theorem swap_covariance (w x y : ι → ℝ) (h : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i*w j*(x i-x j)*(y i-y j)) =
      2*((∑ i, w i*(x i*y i)) - (∑ i, w i*x i)*(∑ j, w j*y j)) := by
  have e (i j : ι) :
      w i*w j*(x i-x j)*(y i-y j) =
      w i*(x i*y i)*w j+w i*(w j*(x j*y j))-
      w i*x i*(w j*y j)-w i*y i*(w j*x j) := by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, h]
  ring

/-- Relation between weak-step purity and the best rank-one direction. -/
theorem fourth_top (x : ι → ℝ) (a : ℝ)
    (hn : ∑ i, (x i)^2 = 1) (ha : ∀ i, (x i)^2 ≤ a^2) :
    (∑ i, (x i)^4) ≤ a^2 := by
  calc
    _ ≤ ∑ i, a^2*(x i)^2 := by
      refine sum_le_sum (fun i _ => ?_)
      rw [show (x i)^4 = (x i)^2*(x i)^2 by ring]
      exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, hn, mul_one]

end Products

end UnifiedTheory.Audit.WilsonBoundaryWard
