/-
  Counting, phase cancellation estimates and the half-step obstruction on a thermal ring.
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
namespace UnifiedTheory.Audit.WilsonRankStepFinite
open Finset
open scoped RealInnerProductSpace


theorem shell_exponent (d m j : ℤ) :
    j*(2*d-j)-2*m*j = (d-m)^2-(j-(d-m))^2 := by ring

theorem count_exponent (d m : ℤ) :
    2*d*m+2*(m-1)^2+2^2-(m-2)^2-2-4*d*m =
      (d-m)^2-d^2 := by ring

theorem common_mass (r : ℝ) (hr : 0 ≤ r) (h : r ≤ 1) :
    1-8*r ≤ (1-r)^6/(1+2*r) := by
  have hl : ∀ n : ℕ, 1-(n:ℝ)*r ≤ (1-r)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have ht := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-r by linarith)
      have hp : 0 ≤ (n:ℝ)*r^2 := by positivity
      nlinarith
  have hv := hl 6
  norm_num at hv
  rw [le_div_iff₀ (by positivity : 0 < 1+2*r)]
  nlinarith

theorem rank_one_projector {K : Type*} [CommRing K] (x y a b u v : K)
    (h : a*x+b*y=1) :
    a*(x*(a*u+b*v))+b*(y*(a*u+b*v)) = a*u+b*v := by
  calc
    _ = (a*x+b*y)*(a*u+b*v) := by ring
    _ = _ := by rw [h, one_mul]

theorem gap_decomposition (u v d e z a b p : ℝ)
    (hu : u=z+d) (hv : v=z+e) (ha : a= -p) (hb : b=e-d-p) :
    v-u=b-a := by linarith

theorem invariant_line (x y z w t : ℝ) :
    (-t)*(x+t*y)+(z+t*w)=0 ↔
      (x+t*y)*t=z+t*w := by constructor <;> intro h <;> linarith

theorem phase_cost (t u : ℝ) (h : 0 ≤ t) (hl : 0 ≤ u) (hu : u ≤ t) :
    u+(1-u)*t ≤ 2*t := by nlinarith

theorem nonzero_row (x q : ℝ) (hq : 1 ≤ q) (hx : 1 < x) :
    (x/q-1)/(x-1) ≤ 1/q := by
  rw [div_le_iff₀ (by linarith : 0 < x-1)]
  field_simp
  linarith

theorem parseval_bound {ι : Type*} [Fintype ι] (a b c d : ι → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (ha : ∑ i, a i ≤ 1) (hb : ∑ i, b i ≤ 1)
    (hc : ∀ i, c i ≤ t*a i) (hd : ∀ i, d i ≤ t*b i) :
    ∑ i, (c i+d i)/2 ≤ t := by
  rw [← sum_div, sum_add_distrib]
  have h1 := sum_le_sum (s:=univ) (fun i _ => hc i)
  have h2 := sum_le_sum (s:=univ) (fun i _ => hd i)
  rw [← mul_sum] at h1 h2
  nlinarith

theorem covariance_tv (r a b x y t u : ℝ) (hr : 0 ≤ r)
    (hab : |a-b| ≤ 2*r)
    (hx : |x| ≤ 1) (hu : |u| ≤ 1)
    (hxt : |x-t| ≤ 2*r) (hyu : |y-u| ≤ 2*r) :
    |(a-x*y)-(b-t*u)| ≤ 6*r := by
  have h₁ : |x*(y-u)| ≤ 2*r := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hx hyu (abs_nonneg _) (by norm_num)) (by simp)
  have h₂ : |(x-t)*u| ≤ 2*r := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hxt hu (abs_nonneg _) (by linarith)) (by simp)
  rw [abs_le] at hab h₁ h₂ ⊢
  constructor <;> linarith

theorem mass_and_offset (q : ℝ) (hq : 1 < q) :
    5/q+6*(8/(q-1)) ≤ 53/(q-1) := by
  have h : 0 < q-1 := by linarith
  field_simp
  linarith

theorem corner_polynomial {K : Type*} [CommRing K] (q u : K) :
    (1-u)*(1-q*u) = 1-(q+1)*u+q*u^2 := by ring

theorem no_fractional_mass (c q u : ℝ)
    (hc : 0 < c) (hu : u < 1) (hq : 1 < q*u) :
    c*(1-u)*(1-q*u) < 0 := by
  exact mul_neg_of_pos_of_neg (mul_pos hc (sub_pos.mpr hu)) (by linarith)

theorem restart_half_step (t z : ℝ) (ht : 19/20 ≤ t) (hz : 3/2 < z) :
    1-t*z < 0 := by nlinarith

end UnifiedTheory.Audit.WilsonRankStepFinite
