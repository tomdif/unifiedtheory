/-
  Powers of the local stencil, corrected square and covariance truncation.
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
namespace UnifiedTheory.Audit.WilsonInteriorSecondBounds
open Finset
open scoped RealInnerProductSpace


theorem transport_powers (g r : ℝ) (hg : 0 ≤ g) (hr : 0 < r)
    (hc : g*r^3 ≤ 1) :
    g^2*r^2 ≤ 1/(r^2)^2 ∧ g/r ≤ 1/(r^2)^2 := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_le_sq' (show (-1:ℝ) ≤ g*r^3 by
      have : 0 ≤ g*r^3 := by positivity
      linarith) hc]
  · rw [div_le_div_iff₀ hr (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc hr.le]

theorem projected_second (R g e d : ℝ) (hr : 0 < R)
    (hg : g^2*R^3 ≤ 1) (he : |e| ≤ 1/R) (hd : |d| ≤ 1/R^4) :
    |g^2*e+d| ≤ 2/R^4 := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg g)]
  have hu : g^2 * (1/R) ≤ 1/R^4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hr (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hg hr.le]
  have hw := (mul_le_mul_of_nonneg_left he (sq_nonneg g)).trans hu
  calc
    _ ≤ 1/R^4+1/R^4 := add_le_add hw hd
    _ = _ := by ring

theorem shorter_force (b r a d t : ℝ) (hb : 0 < b) (hr : 0 < r)
    (hc : r^3 ≤ b) (ha : a ≤ t/r^2) (ht : 0 ≤ t) (hd : d ≤ t*r/b) :
    a+d ≤ 2*t/r^2 := by
  have h : t*r/b ≤ t/r^2 := by
    rw [div_le_div_iff₀ hb (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hc ht]
  calc
    _ ≤ t/r^2 + t/r^2 := add_le_add ha (hd.trans h)
    _ = _ := by ring

theorem frozen_force (v w g p h k : ℝ) :
    v + g^2*w + 2*g*(g*p+g^2*h) + g^2*(k+g*v)
      = v + g^2*(w+2*p+k)+g^3*(2*h+v) := by ring

theorem color_product (x y z a b c : ℝ) :
    x*(b*z-c*y)+y*(c*x-a*z)+z*(a*y-b*x)=0 := by ring

theorem gaussian_square (a b c x y z : ℝ)
    (h1 : a=3/4) (h2 : b=3/4) (h3 : c=3/4)
    (h4 : x=1/4) (h5 : y=1/4) (h6 : z=1/4) :
    (a+b+c+2*(x+y+z))/4=15/16 := by linarith

theorem coefficient_normalization (x y z s r : ℝ)
    (h : x = 3/2+s*y+z) :
    x/2 + s*(15/16+r)/2 = 3/4+s*(y/2+15/32)+(z+s*r)/2 := by
  rw [h]
  ring

theorem fixed_stencil (b x a c d j : ℝ) (hb : 0 < b)
    (hc : |x-(a+c/b)| ≤ d) (he : |x-(a+j/b)| ≤ d) :
    |c-j| ≤ 2*b*d := by
  rw [abs_le] at hc he ⊢
  have hi : -(2*d) ≤ (c-j)/b ∧ (c-j)/b ≤ 2*d := by
    rw [sub_div]
    constructor <;> linarith
  rw [le_div_iff₀ hb, div_le_iff₀ hb] at hi
  constructor <;> linarith

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem corrected_square (y w z : E) (g : ℝ) :
    ‖y‖^2=2*⟪y,w+g • z⟫-‖w+g • z‖^2+‖y-(w+g • z)‖^2 := by
  rw [norm_sub_sq_real]
  ring

theorem orthogonal_correction (w z : E) (h : ⟪w,z⟫=0) (g : ℝ) :
    ‖w+g • z‖^2 = ‖w‖^2+g^2*‖z‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem separated_predictions (x y z w : E)
    (h1 : ⟪x-z,y⟫=0) (h3 : ⟪z,y-w⟫=0) :
    ⟪x,y⟫=⟪z,w⟫ := by
  rw [inner_sub_left] at h1
  rw [inner_sub_right] at h3
  linarith

theorem exterior_charge (x y : E) (r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |⟪x,y⟫| ≤ r^2 := by
  rw [sq]
  exact (abs_real_inner_le_norm x y).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem finite_covariance_lower (s : Finset ι) (u v : ι → E) (a : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i * (a j * (⟪u i,u j⟫-⟪v i,v j⟫))
      ≤ ‖∑ i ∈ s, a i • u i‖^2 := by
  let z := ∑ i ∈ s, a i • v i
  have h : (∑ i ∈ s, ∑ j ∈ s, a i * (a j * ⟪v i,v j⟫))=‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [z]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [real_inner_comm (v i) (v j)]
  have k : (∑ i ∈ s, ∑ j ∈ s, a i * (a j * ⟪u i,u j⟫))=‖∑ i ∈ s, a i • u i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [real_inner_comm (u i) (u j)]
  simp only [mul_sub,sum_sub_distrib,h,k]
  exact sub_le_self _ (sq_nonneg _)

end Hilbert

end UnifiedTheory.Audit.WilsonInteriorSecondBounds
