/-
Parts of WILSON_SPREAD_RECTANGLES.md. Included are Gram and transfer
identities, the constants for a finite pulse, and spectral and entropy
deductions. The analytic constructions are external.
-/
import UnifiedTheory.Audit.WilsonCenterSlow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonSpreadRectangles

open scoped RealInnerProductSpace

section Kernels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normal-ordering residual as a Gram matrix. -/
theorem residual_gram (x y X Y : H) (a b r : ℝ)
    (h₁ : ⟪x,Y⟫ = a*⟪x,y⟫) (h₂ : ⟪X,y⟫ = b*⟪x,y⟫)
    (h₃ : ⟪X,Y⟫ = a*b*⟪x,y⟫+r) :
    ⟪a • x - X, b • y - Y⟫ = r - (a-b)^2*⟪x,y⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, h₁, h₂, h₃]
  ring

theorem gaussian_compare {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → H)
    (p q : ι → ι → ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, ⟪z i,z j⟫ = q i j - p i j) :
    ∑ i ∈ s, ∑ j ∈ s, w i*w j*p i j ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*q i j := by
  have k := real_inner_self_nonneg (x := ∑ i ∈ s, w i • z i)
  rw [sum_inner] at k
  apply sub_nonneg.mp
  refine le_trans k (le_of_eq ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [real_inner_smul_left, real_inner_smul_right, h i hi j hj]
  ring

/-- Convex comparison for a subinterval of even length in an arbitrary period. -/
theorem short_strip {k l : ℕ} (h : Even k) (hk : 1 ≤ k) (hl : k ≤ l)
    (s t : ℝ) (ht : 0 ≤ t) :
    t^l - s^k*t^(l-k) ≤ (k:ℝ)*(t^l-s*t^(l-1)) := by
  have a := UnifiedTheory.Audit.WilsonCenterSlow.even_tangent h s t
  have e : t^l = t^k * t^(l-k) := by rw [← pow_add, Nat.add_sub_of_le hl]
  have f : t^(l-1) = t^(k-1) * t^(l-k) := by rw [← pow_add, show k-1+(l-k)=l-1 by omega]
  have g : t^k = t^(k-1)*t := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [g] at a
  rw [e,f,g]
  linarith [mul_le_mul_of_nonneg_right a (pow_nonneg ht (l-k))]

end Kernels

theorem load_numerator (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), ((i:ℝ)+2)*(i+1) = (n+1:ℝ)*(n+2)*(n+3)/3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem load_budget (R : ℝ) (hr : 1 ≤ R) :
    (6*R+1)*(6*R+2)*(6*R+3)/3 ≤ 168*R^3 := by
  have k : 0 ≤ R := by linarith
  have h := mul_le_mul (show 6*R+1 ≤ 7*R by linarith)
    (show 6*R+2 ≤ 8*R by linarith) (by linarith) (by linarith)
  linarith [mul_le_mul h (show 6*R+3 ≤ 9*R by linarith) (by linarith)
    (show 0 ≤ 7*R*(8*R) by positivity)]

theorem load_square {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ℝ)
    (h : 0 ≤ u) (h₁ : ∀ i ∈ s, 0 ≤ p i) (h₂ : ∀ i ∈ s, p i ≤ u)
    (h₃ : ∑ i ∈ s, p i ≤ 1) :
    ∑ i ∈ s, p i ^ 2 ≤ u := by
  calc
    _ ≤ ∑ i ∈ s, u*p i := Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h₂ i hi) (h₁ i hi)
    _ ≤ u := by rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left h₃ h

theorem phase_derivative (x y : ℝ) : 4*(x+2*y)^2 ≤ 8*(x^2+4*y^2) := by
  linarith [sq_nonneg (x-2*y)]

theorem phase_cost (ε : ℝ) (he : ε ≤ 1/10^10) :
    8*(48+4*180*168*ε)+400000*ε ≤ 400 := by linarith

theorem pulse_entropy (ε : ℝ) (he : ε ≤ 1/10^10) :
    2*216/4*(1/2+50*ε) ≤ 55 := by linarith

theorem pulse_tv (d : ℝ) (hd : 0 ≤ d) (h : 2*d^2 ≤ 55/160^2) :
    d ≤ 1/24 := by nlinarith

theorem pulse_error (ε : ℝ) (he : ε ≤ 1/10^5) :
    (2*32+14+1)*ε ≤ 1/1000 := by linarith

theorem good_rotation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (h : s.card = 6)
    (k : (1:ℝ)/2 ≤ ∑ i ∈ s, p i) : ∃ i ∈ s, 1/12 ≤ p i := by
  by_contra! a
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have b := Finset.sum_lt_sum_of_nonempty ne a
  norm_num [h] at b
  linarith

theorem phase_variance (p q v : ℝ) (h : 1/12 ≤ p+q) (k : q-p ≤ 1/24)
    (l : p/64 ≤ v) : 1/3072 ≤ v := by linarith

theorem frequency_budget :
    4 * (400/2 * (160:ℝ)^2) ≤ 63000000000 * (1/3072) := by norm_num

theorem spectral_tail (a r d t x c : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hd : d ≤ t) (ht : 0 ≤ t)
    (h₁ : 4*c ≤ a*d) (h₂ : a/r*x ≤ c/r) :
    t*x ≤ t^2/4 := by
  have k : a*x ≤ c := by
    rw [div_mul_eq_mul_div] at h₂
    exact (div_le_div_iff_of_pos_right hr).mp h₂
  have y : x ≤ t/4 := by
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left hd ha.le]
  linarith [mul_le_mul_of_nonneg_left y ht]

theorem spectral_residual (d t u v : ℝ) (hd : 0 < d) (ht : d ≤ t)
    (h : t ≤ u+v) (k : v^2 ≤ t^2/4) : d/2 ≤ u := by
  have a : v ≤ t/2 := by nlinarith
  linarith

theorem retained_mass (d u a : ℝ) (hd : 0 ≤ d) (k : d/2 ≤ u)
    (h : u^2 ≤ a) : d^2/4 ≤ a := by nlinarith

theorem entropy_price (d q p i : ℝ) (hq : 0 ≤ q)
    (h : d^2/4*q ≤ p) (k : p^2 ≤ 32*i) :
    d^4*q^2/512 ≤ i := by
  have a := sq_le_sq' (show -(p) ≤ d^2/4*q by
    linarith [mul_nonneg (show 0 ≤ d^2/4 by positivity) hq]) h
  linarith

theorem trace_lower {ι : Type*} (s : Finset ι) (p i : ι → ℝ) (z d q : ℝ)
    (hq : 0 ≤ q) (h : ∀ j ∈ s, d^2/4*q ≤ p j)
    (k : ∀ j ∈ s, (p j)^2 ≤ 32*i j) (hz : ∑ j ∈ s, i j ≤ z) :
    (s.card:ℝ) * (d^4*q^2/512) ≤ z := by
  refine le_trans ?_ hz
  simpa using Finset.sum_le_sum (s := s) (fun j hj => entropy_price d q (p j) (i j)
    hq (h j hj) (k j hj))

end UnifiedTheory.Audit.WilsonSpreadRectangles
