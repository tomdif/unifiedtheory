/-
Finite parts of WILSON_SHARED_SITES.md and WILSON_SHARED_TRANSFER.md.
The Wilson integral, analytic inequalities, numerical certificates and
propagation in volume are separate arguments.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSharedTransfer

section Sites

variable {ι : Type*} [Fintype ι]

/-- Each translated incidence between a pair of sites occurs exactly once. -/
theorem total_contacts (s t : Finset ι) (shift : ι → ι → ι) [DecidableEq ι]
    (hv : ∀ i j, ∃ k, ∀ v, shift v i = j ↔ v = k) :
    (∑ v, ∑ i ∈ s, ∑ j ∈ t, if shift v i = j then (1 : ℝ) else 0) =
      (s.card : ℝ) * t.card := by
  have step (i j : ι) :
      (∑ v, if shift v i = j then (1 : ℝ) else 0) = 1 := by
    obtain ⟨k,h⟩ := hv i j
    simp [h]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, ∑ v, if shift v i = j then (1 : ℝ) else 0 := by
      exact sum_congr rfl (fun i _ => sum_comm)
    _ = _ := by simp [step]

/-- A linear upper bound is enough for one insertion, independent of shape. -/
theorem chord_sum (h f : ι → ℝ) {β T d v : ℝ}
    (ht : ∑ i, h i = d*v) (hf : ∀ i, f i ≤ T*(1-β*h i)) :
    (∑ i, f i) ≤ T*((Fintype.card ι : ℝ) - β*d*v) := by
  calc
    _ ≤ ∑ i, T*(1-β*h i) := sum_le_sum (fun i _ => hf i)
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, ht]
      simp [mul_assoc]

theorem insert_bound {x z upper : ℝ} {v d u : ℕ} {g : ℕ → ℝ}
    (hx : 0 ≤ x) (hz : z ≤ g u) (h₁ : d ≤ u) (h₂ : v ≤ u)
    (hn : Antitone g) (hp : 0 ≤ g (max v d)) (h : x ≤ upper) :
    x*z ≤ upper * g (max v d) := by
  exact (mul_le_mul_of_nonneg_left (hz.trans (hn (max_le h₂ h₁))) hx).trans
    (mul_le_mul_of_nonneg_right h hp)

theorem lost_edges {n m d q k : ℕ}
    (hv : n = m+d) (h : n ≤ k+2*m+q) :
    d ≤ k+m+q := by omega

theorem disjoint_bound {collision total v d : ℝ}
    (hc : collision ≤ v*d) (ha : 0 ≤ total-collision) :
    max 0 (total-v*d) ≤ total-collision := by
  exact max_le ha (by linarith)

end Sites

section Tails

theorem telescope (a v : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), (a i-a (i+1))*v i =
      a 0*v 0 + (∑ i ∈ range n, a (i+1)*(v (i+1)-v i)) - a (n+1)*v n := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      ring

/-- Move mass toward larger repeat counts using upper tails, including
    when the total mass is only bounded above. -/
theorem tail_domination (a b v : ℕ → ℝ) (n : ℕ)
    (ha : a (n+1) = 0) (hb : b (n+1) = 0)
    (hab : ∀ i, i ≤ n → a i ≤ b i)
    (hv : 0 ≤ v 0) (ht : ∀ i, i < n → v i ≤ v (i+1)) :
    ∑ i ∈ range (n+1), (a i-a (i+1))*v i ≤
      ∑ i ∈ range (n+1), (b i-b (i+1))*v i := by
  rw [telescope, telescope, ha, hb, zero_mul, sub_zero, sub_zero]
  refine add_le_add (mul_le_mul_of_nonneg_right (hab 0 (Nat.zero_le _)) hv) ?_
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  exact mul_le_mul_of_nonneg_right (hab _ h) (sub_nonneg.mpr (ht i h))

theorem raw_and_paid {x y a b raw paid : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ a*y+b*raw) (hp : y ≤ paid) (hr : raw ≤ 1) :
    x ≤ a*paid+b := by
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hr hb]

theorem residual_split {w t x y : ℝ} (hw : 0 ≤ w) (h : t ≤ x+y) :
    w*t ≤ w*x + w*max 0 y := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (by gcongr; exact le_max_right 0 y)) hw

theorem angular_excess {a b c d m n e z : ℝ} (hn : 0 < n)
    (h : n*z ≤ n*a+b*c+d*e) :
    z ≤ m+max 0 (a-m)+(b*c+d*e)/n := by
  have p : z ≤ a+(b*c+d*e)/n := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hn]
    linarith
  linarith [le_max_right (0:ℝ) (a-m)]

end Tails

section Cuts

variable {ι : Type*} [Fintype ι]

/-- Congruence by the positive certificate vector reduces the signed
    off-diagonal test to a symmetric sum of squares. -/
theorem cut_form (d : ι → ℝ) (m : ι → ι → ℝ) (x : ι → ℝ)
    (hm : ∀ i j, m i j = m j i) (hp : ∀ i j, 0 ≤ m i j)
    (hd : ∀ i, (∑ j, m i j) ≤ d i) :
    (∑ i, ∑ j, m i j*x i*x j) ≤ ∑ i, d i*(x i)^2 := by
  have hs : (∑ i, ∑ j, m i j * (x j)^2) = (∑ i, ∑ j, m i j * (x i)^2) := by
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [hm j i]
  have h : (∑ i, ∑ j, m i j*(x i)^2) ≤ ∑ i, d i*(x i)^2 := by
    refine sum_le_sum (fun i _ => ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  have aux : (∑ i, ∑ j, m i j*x i*x j) ≤
      ∑ i, ∑ j, (m i j*(x i)^2 + m i j*(x j)^2)/2 := by
    refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    linarith [mul_nonneg (hp i j) (sq_nonneg (x i - x j))]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib] at aux
  simp only [← sum_mul] at hs h
  rw [hs] at aux
  linarith

theorem cut_ratio {a d y w : ℝ} (h : a*y ≤ w*d) (hw : 0 < w) :
    a*y/w ≤ d := by
  exact (div_le_iff₀ hw).mpr (by linarith)

theorem pair_segment {c d p a u v : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hc : 0 ≤ c) (ha : a ≤ d) :
    (p*u+(1-p)*v)*a-c*|p*u+(1-p)*v| *(d-a) ≥
      p*(u*a-c*|u| *(d-a))+(1-p)*(v*a-c*|v| *(d-a)) := by
  have h : |p*u+(1-p)*v| ≤ p*|u|+(1-p)*|v| := by
    have t := abs_add_le (p*u) ((1-p)*v)
    rwa [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hq)] at t
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hc (sub_nonneg.mpr ha))]

theorem endpoint_slack {δ c d s s₀ δ₀ : ℝ} (hs : s₀ ≤ s) (hδ : δ₀ ≤ δ)
    (h : 2*(1-δ) ≤ 2*(1-s)+4*(1-c)+4*(1-d)) :
    max δ₀ (2*(c+d)+s₀-4) ≤ δ := by
  exact max_le hδ (by linarith)

theorem cut_shift (μ s h k t δ : ℝ) :
    s-δ+2*((1-μ)*(h-s)+(1-μ)*(k-s)+t) =
    2*((1-μ)*(h+k)+t)-δ-(3-4*μ)*s := by ring

theorem blunt_gap {c a b : ℝ} (hc : c ≤ 204344/10^6) (ha : 0 ≤ a)
    (h : (1-3*c)*a ≤ 4*(a-b)) : (9/100)*a ≤ a-b := by
  linarith [mul_le_mul_of_nonneg_right hc ha]

theorem dual_slack {a b t : ℝ} (ht : 0 ≤ t) (h : (9/100)*a ≤ a-b) :
    0 ≤ t*(91/100*a-b) := mul_nonneg ht (by linarith)

theorem heat_credit :
    (647/1000:ℝ) < 4*(736/1000)-3+7035636697/10^10 := by norm_num

theorem fourth_moment :
    ((86685120*15063373^3+3*26103324*9954790^3+3*16990864*7748694^3+
      14081303*6357541^3 : ℝ) / 110597907^4) ≤ 267929/10^8 := by norm_num

theorem final_rate :
    (15522095/10^8:ℝ) ≤ (28240238059/10^8)/1800 - (3003/1000)/1799 ∧
      (15:ℝ) < 1800*(15522095/10^8) := by norm_num

end Cuts
end UnifiedTheory.Audit.WilsonSharedTransfer

