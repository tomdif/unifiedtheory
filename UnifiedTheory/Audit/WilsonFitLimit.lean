/-
Algebra for the fixed-volume Schwinger-Dyson test.
Analytic limits, rational normal equations, lattice incidence and Haar
volume estimates are separate inputs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFitLimit

theorem adj_su (x : ℝ) : 1 - (4*x^2-1)/3 =
    8/3*(1-x)-4/3*(1-x)^2 := by ring

theorem adj_circle (x : ℝ) : 1 - (2*x^2-1) =
    4*(1-x)-2*(1-x)^2 := by ring

theorem shifted (x y a : ℝ) :
    -(x-a)*(y-a) = -(1-x)*(1-y)+(1-a)*((1-x)+(1-y))-(1-a)^2 := by ring

theorem offset (x y a b : ℝ) :
    (x-b)*(y-b) - (x-a)*(y-a) = (a-b)*(x+y)+(b^2-a^2) := by ring

theorem hom_moments :
    (1:ℝ)/12 + 1/4 + 2/3 = 1 ∧
    (1:ℝ)/12 + (2/3)*(1/2)^2 = 1/4 ∧
    (1:ℝ)/12 + (2/3)*(1/2)^4 = 1/8 ∧
    (2:ℝ)/3*(1/2)^4 = 1/24 := by norm_num

theorem wick (a b c d : ℝ) (D : ℕ) :
    2*a*(b^2+((D:ℝ)-1)*b^2)+4*c*d*b = 2*(D:ℝ)*a*b^2+4*b*c*d := by ring

theorem cubic_constant (x k : ℝ) (D : ℕ) :
    (2*(x+k)*((x+k)^2+((D:ℝ)-1)*(x+k)^2)+4*(x+k)*(x+k)*(x+k))
      - (2*(D:ℝ)+4)*k^3 =
    (2*(D:ℝ)+4)*(x^3+3*x^2*k+3*x*k^2) := by ring

theorem margin (a d : ℝ) (ha : a ≤ 5052/10^9) (hd : d ≤ -125024/10^9) :
    a+2*d ≤ -244/10^6 := by linarith

theorem pair (p q : ℝ) : p*q = (p^2+q^2-(p-q)^2)/2 := by ring

theorem edge_sum {I E : Type*} (s : Finset I) (t : Finset E) (y : I → ℝ)
    (a b : E → I) (d : ℝ)
    (regular : ∑ e ∈ t, (y (a e)^2 + y (b e)^2) = 4*∑ i ∈ s, (y i)^2) :
    d * (∑ e ∈ t, y (a e)*y (b e)) =
      2*d*(∑ i ∈ s, y i ^ 2) - d/2*(∑ e ∈ t, (y (a e)-y (b e))^2) := by
  have h : 2*(∑ e ∈ t, y (a e)*y (b e)) =
      (∑ e ∈ t, (y (a e)^2 + y (b e)^2)) - ∑ e ∈ t, (y (a e)-y (b e))^2 := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [regular] at h
  linarith only [congrArg (fun x : ℝ => d*x) h]

theorem face_gap (y c m : ℝ) (h0 : 0 ≤ y) (h2 : y ≤ 2)
    (hm : 0 ≤ m) (hc : c ≤ -m) :
    2*m*(2-y) ≤ c*(y^2-4) := by
  have h : 0 ≤ 4-y^2 := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ -m-c by linarith) h,
    mul_nonneg hm (mul_nonneg h0 (sub_nonneg.mpr h2))]

theorem total_gap {I : Type*} (s : Finset I) (y c : I → ℝ) (m d e : ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 2) (hm : 0 ≤ m)
    (hc : ∀ i ∈ s, c i ≤ -m) (hd : d ≤ 0) (he : 0 ≤ e) :
    2*m*(∑ i ∈ s, (2-y i)) ≤ (∑ i ∈ s, c i*(y i^2-4)) - d/2*e := by
  rw [mul_sum]
  have h := sum_le_sum (s := s) (fun i hi => face_gap (y i) (c i) m
      (hy i hi).1 (hy i hi).2 hm (hc i hi))
  linarith [mul_nonpos_of_nonpos_of_nonneg hd he]

theorem coarse_rate (m delta loss : ℝ) (hm : 0 < m) (hd : 0 < delta)
    (hl : loss ≤ m*delta/2) : 2*m*delta-2*loss ≥ m*delta ∧ 0 < m*delta := by
  exact ⟨by linarith, mul_pos hm hd⟩

theorem overlap (x y eps : ℝ) (hx : 1-eps ≤ x) (hy : y ≤ eps) :
    1-2*eps ≤ x-y := by linarith

theorem distance_sq (x y : ℝ) : (x-y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x+y)]

theorem priced (x y k : ℝ) (hk : k ≤ 0) (h : x ≤ 4*y) : 4*k*y ≤ k*x := by
  linarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr h)]

theorem ref_sp (x y z r u v w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hz : z ≤ 4*x) (hr : r ≤ 4*x) (hv : v ≤ 0) (hw : w ≤ 0)
    (hl : 719/1000 ≤ 1+4*(v+w)) :
    719/1000*x ≤ x+u*y+v*z+w*r := by
  linarith [priced z x v hv hz, priced r x w hw hr, mul_nonneg hu hy,
    mul_le_mul_of_nonneg_right hl hx]

theorem ref_tm (x y z v w : ℝ) (hx : 0 ≤ x) (hy : y ≤ 8*x) (hz : z ≤ 8*x)
    (hv : v ≤ 0) (hw : w ≤ 0) (hl : 291/1000 ≤ 1+8*(v+w)) :
    291/1000*x ≤ x+v*y+w*z := by
  linarith [priced y (2*x) v hv (by linarith), priced z (2*x) w hw (by linarith),
    mul_le_mul_of_nonneg_right hl hx]

end UnifiedTheory.Audit.WilsonFitLimit
