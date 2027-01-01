/-
Finite estimates for WILSON_LONG_STRIPS.md.
The Wilson trace, normal ordering, norm calculus and operator
integrals are justified in the separate analytic argument.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonLongStrips

theorem angle_chart (w c : ℝ) (hc : 0 ≤ c) (hunit : c^2+w^2=1) :
    (1-c)^2+w^2 ≤ 2*w^2 := by
  have h : c ≤ 1 := by nlinarith
  nlinarith

/-- One common contraction, with the two external multi-indices grouped. -/
theorem contraction {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (u : ι → κ → ℝ) (v : ι → μ → ℝ) :
    (∑ i, ∑ j, (∑ k, u k i * v k j)^2) ≤
     (∑ i, ∑ k, (u k i)^2) * (∑ j, ∑ k, (v k j)^2) := by
  rw [sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  exact sum_mul_sq_le_sq_mul_sq univ (fun k => u k i) (fun k => v k j)

theorem gauge_slots (p s l c : ℝ) (hp : 0 < p) (hu : c ≤ p)
    (hl : 0 ≤ l) :
    c*(s+2*l)/p ≤ c*s/p+2*l := by
  rw [div_le_iff₀ hp]
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith

/-- Cost of merging the positive and negative parts of a signed test. -/
theorem signed_integral (a b M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ M) (hv : b ≤ M) : -M ≤ a-b ∧ a-b ≤ M := by
  constructor <;> linarith

theorem absorption (A B c : ℝ)
    (ha : 0 ≤ A) (hc : c ≤ 1/2) (h : A ≤ B+c*A) :
    A ≤ 2*B := by nlinarith

/-- Quadratic contributions of the half-sum and half-difference. -/
theorem halves (u v : ℝ) :
    ((u+v)/2)^2 + ((u-v)/2)^2=(u^2+v^2)/2 := by ring

theorem bessel {ι : Type*} [Fintype ι] (u v : ι → ℝ) (c : ℝ)
    (hu : ∑ i, (u i)^2 ≤ c) (hv : ∑ i, (v i)^2 ≤ c) :
    ∑ i, ((u i+v i)/2)^2 ≤ c := by
  have h : (∑ i, ((u i+v i)/2)^2) ≤ ∑ i, ((u i)^2+(v i)^2)*(1/2) :=
    sum_le_sum (fun i _ => by linarith [sq_nonneg ((u i-v i)/2), halves (u i) (v i)])
  rw [← sum_mul, sum_add_distrib] at h
  linarith

theorem singular_pair (a T₁ T₂ cross gd : ℝ)
    (h : a=T₁-T₂+2*cross) (h₂ : 0 ≤ T₂) (hk : cross ≤ gd) :
    a ≤ T₁+2*gd := by linarith

theorem mixed_term {ι : Type*} [Fintype ι] (x y : ι → ℝ) (w D : ℝ)
    (hx : ∑ i, (x i)^2 ≤ w^2) (hy : ∑ i, (y i)^2 ≤ D^2)
    (hw : 0 ≤ w) (hd : 0 ≤ D) :
    (∑ i, x i*y i) ≤ w*D := by
  have h := sum_mul_sq_le_sq_mul_sq univ x y
  have k := mul_le_mul hx hy (sum_nonneg (fun i _ => sq_nonneg (y i))) (sq_nonneg w)
  have hm : 0 ≤ w*D := mul_nonneg hw hd
  have hn : (∑ i, x i*y i)^2 ≤ (w*D)^2 := by rw [mul_pow]; exact h.trans k
  nlinarith

theorem half_loss (s w : ℝ) (hw : w^2 ≤ 1)
    (h : s^2 ≤ 1-w^2) : s ≤ 1-w^2/2 := by
  have k : 0 ≤ 1-w^2/2 := by linarith
  have h1 : s^2 ≤ (1-w^2/2)^2 := by nlinarith [sq_nonneg (w^2)]
  nlinarith

theorem skew_cost (A W D w : ℝ) (hw : 0 < W)
    (ha : A ≤ (1-w^2/2)*W+2*w*D) :
    A ≤ W+2*D^2/W := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hw]
  linarith [mul_le_mul_of_nonneg_right ha hw.le, sq_nonneg (w*W-2*D)]

theorem skew_with_remainder (A W D w e z c : ℝ)
    (hw : 0 < W) (ha : A ≤ (1-w^2/2)*W+2*w*D+e)
    (he : e ≤ c*z^2*W) (hd : D^2 ≤ (c*z*W)^2) :
    A ≤ (1+(2*c^2+c)*z^2)*W := by
  have h := mul_le_mul_of_nonneg_right
      (skew_cost (A-e) W D w hw (by linarith)) hw.le
  rw [add_mul, div_mul_cancel₀ _ hw.ne'] at h
  apply le_of_mul_le_mul_right _ hw
  linarith [mul_le_mul_of_nonneg_right he hw.le]

theorem conjugation_error (x y C : ℝ) (hc : 0 ≤ C) :
    (y^2/2+x*y)*C ≤ (x^2+y^2)*C := by
  apply mul_le_mul_of_nonneg_right _ hc
  nlinarith [sq_nonneg (x-y)]

theorem path_load {ι : Type*} [Fintype ι] (p : ι → ℝ) (a r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a) (hr : ∑ i, p i ≤ r)
    (ha : 0 ≤ a) : (∑ i, p i^2) ≤ a*r := by
  have h : (∑ i, p i^2) ≤ ∑ i, a*p i :=
    sum_le_sum (fun i _ => by simpa [sq] using mul_le_mul_of_nonneg_right (hu i) (hp i))
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr ha)

theorem overlap (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

theorem aspect (a l r k w M : ℝ)
    (h : a*l=r*k) (hr : 0 ≤ r) (hw : 0 < w) (hk : k ≤ 2*M*w) :
    a*(l/w) ≤ 2*M*r := by
  rw [← mul_div_assoc,h,div_le_iff₀ hw]
  linarith [mul_le_mul_of_nonneg_left hk hr]

theorem induction_step (D A C main recu : ℝ)
    (h : D ≤ main+recu) (hm : main ≤ C/2)
    (hr : recu ≤ A) (ha : A ≤ C/2) : D ≤ C := by linarith

end UnifiedTheory.Audit.WilsonLongStrips
