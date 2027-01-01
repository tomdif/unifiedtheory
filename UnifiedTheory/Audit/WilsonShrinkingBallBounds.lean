/-
  Finite deductions for the Wilson shrinking ball comparison.
  The limiting lower bound for the inner pairs and the local test are inputs.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShrinkingBallBounds
open Finset

theorem exact_remainder (x : ℝ) (hx : 0 ≤ x) :
    x^2 - 3*x + 4*x/(1+x) = x*(x-1)^2/(1+x) := by
  field_simp
  ring

theorem matching_coefficients (d o : ℝ) (ho : 0 < o) :
    (1+(d-o)/(2*o))*o = (d+o)/2 ∧
    (1+(d-o)/(2*o))*d - (d+o)/2 = (1+(d-o)/(2*o))*(d-o) := by
  constructor <;> field_simp <;> ring

theorem nonnegative_remainder (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x^2 - 3*x + 4*x/(1+x) := by
  rw [exact_remainder x hx]
  positivity

theorem partial_cover {ι : Type*} (I J : Finset ι) (p : ι → ℝ) (r a s : ℝ)
    (hsub : I ⊆ J) (hp : ∀ j ∈ J, 0 ≤ p j)
    (ha : 0 ≤ a) (hs : 0 < s) (ht : ∑ j ∈ J, p j = s) :
    (∑ j ∈ I, r^2 * p j * (r^2*a/s)) ≤ r^4*a := by
  have h : (∑ j ∈ I, p j) ≤ s := by
    rw [← ht]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hp j hj)
  rw [← sum_mul, ← mul_sum]
  calc
    _ ≤ r^2*s*(r^2*a/s) := by gcongr
    _ = _ := by field_simp

theorem simultaneous_loss (x t n f w k y j i θ γ : ℝ)
    (ho : x+t+n+f ≤ w+k) (ht' : θ ≤ 1)
    (hg : 0 ≤ γ) (hj : j ≤ f) (hi : i ≤ n) :
    x + (1-θ)*(t+j) + γ*i - θ*y
      ≤ w+k-(1-γ)*n-θ*(t+f+y) := by
  linarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hi hg]

theorem bounded_losses (θ γ n t f y h : ℝ)
    (ht : 0 < θ) (hg : γ < 1) (hn : 0 ≤ n) (htf : 0 ≤ t+f+y)
    (hcost : (1-γ)*n+θ*(t+f+y) ≤ h) :
    n ≤ h/(1-γ) ∧ t+f+y ≤ h/θ := by
  constructor
  · rw [le_div_iff₀ (by linarith : 0 < 1-γ)]
    linarith [mul_nonneg ht.le htf]
  · rw [le_div_iff₀ ht]
    linarith [mul_nonneg (sub_nonneg.mpr hg.le) hn]

theorem recover_response (x t n f w k y d : ℝ)
    (hid : x+t+n+f = w+k) (hy : y = x-3*w+4*d) :
    4*d-2*w = y+t+n+f-k := by linarith

theorem balanced_patch (r s n e c : ℝ)
    (hn : 0 < n) (he : c = e/(4*n)) :
    4*r^2*s*c = s*r^2*e/n := by
  rw [he]
  field_simp

theorem scale_energy (i c l d e : ℝ) (hd : 0 < d) :
    i*(c^2*l*d^2)^3*(e/d^2)*l = i*c^6*l^4*d^4*e := by
  field_simp

theorem scale_second (i c l d u : ℝ) (hd : 0 < d) :
    i*(c^2*l*d^2)^4*(u/d^4)/2 = i*c^8*l^4*d^4*u/2 := by
  field_simp

theorem physical_bound (i c a γ σ α e u v : ℝ) (hi : 0 < i) (hc : 0 < c)
    (h : i*c^6*((1-γ)*a*e - c^2*u/2) + 4*α*v ≤ i*c^6*σ*e) :
    2*((1-γ)*a-σ)/c^2*e + 8*α/(i*c^8)*v ≤ u := by
  apply le_of_mul_le_mul_left _ (show 0 < i*c^8 by positivity)
  field_simp
  linarith

theorem zero_energy (i c α u v : ℝ) (hi : 0 < i) (hc : 0 < c)
    (h : 4*α*v ≤ i*c^8*u/2) :
    8*α/(i*c^8)*v ≤ u := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < i*c^8)]
  linarith

theorem high_second_moment (e u c k : ℝ) (hu : e^2 ≤ u)
    (h : u ≤ c*e+k) : u ≤ c^2+2*k := by
  nlinarith [sq_nonneg (e-c)]

theorem discard_charge (c m e u : ℝ) (hc : c ≤ m)
    (he : 0 ≤ e) (h : m*e ≤ u) : c*e ≤ u :=
  (mul_le_mul_of_nonneg_right hc he).trans h

theorem atom_bound (u v t k : ℝ) (ht : 0 < t) (hk : 0 < k)
    (h : k*v ≤ u) (hu : u ≤ 1/t^2) : v ≤ 1/(k*t^2) := by
  rw [le_div_iff₀ (by positivity : 0 < k*t^2)]
  rw [le_div_iff₀ (by positivity : 0 < t^2)] at hu
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem selected_coefficient (p : ℝ) (hp : 0 < p) :
    (2/3)*(2*(14/(15*p^2))) = 56/(45*p^2) ∧
    (2/3)*(2*((1-3/10)*(14/(15*p^2)))) = (14/(15*p))^2 := by
  constructor <;> field_simp <;> ring

theorem finite_tilt {ι : Type*} (I : Finset ι) (r s l f : ι → ℝ)
    (hl : ∀ j ∈ I, s j * l j = r j) :
    (∑ j ∈ I, s j * (l j * f j)) = ∑ j ∈ I, r j * f j := by
  apply sum_congr rfl
  intro j hj
  rw [← mul_assoc, hl j hj]

theorem tail_power (p t c : ℝ) (hp : 0 < p) (ht : 0 < t)
    (h : p^16 ≤ c^16*(p/t)) : t*p^15 ≤ c^16 := by
  rw [← mul_div_assoc, le_div_iff₀ ht] at h
  apply le_of_mul_le_mul_right _ hp
  linarith

end UnifiedTheory.Audit.WilsonShrinkingBallBounds
