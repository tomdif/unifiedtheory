/-
  Two-copy record bounds, orthogonal predictions, and the local force square.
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
namespace UnifiedTheory.Audit.WilsonSumChainBounds
open Finset
open scoped RealInnerProductSpace


theorem transmission (a d k n : ℝ) (ha : 0 ≤ a) (hd : 0 < d)
    (hk : 0 < k) (hn : 0 < n) (h1 : a*d ≤ k)
    (h2 : a*(n*k) ≤ d) : n*a^2 ≤ 1 := by
  have h := mul_le_mul h1 h2 (by positivity) hk.le
  apply le_of_mul_le_mul_right _ (show 0 < d*k by positivity)
  nlinarith only [h]

theorem frequency_tail (a n : ℝ) (hn : 12 ≤ n) (h : n*a^2 ≤ 1) :
    a < 7/24 := by
  by_contra! hh
  nlinarith only [h,hh,mul_le_mul_of_nonneg_right hn (sq_nonneg a)]

theorem fundamental_channels :
    (2:ℝ)*(17/36)=17/18 ∧ 2*(7/24:ℝ) < 17/18 ∧
      (5/16:ℝ)^2 < (1/2)^2*(17/18) := by norm_num

theorem forced_pair (x y : ℝ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    |x-y| = 2-|x+y| := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

theorem product_baseline (a b : ℝ) (h : 1/2 ≤ b) (ha : 0 ≤ a) :
    a / b ≤ 2*a := by
  rw [div_le_iff₀ (by linarith : 0 < b)]
  nlinarith

theorem update_increment (p q m z : ℝ) (h : 0 < 1+p*z) :
    (m+q*z)/(1+p*z)-m = z*(q-m*p)/(1+p*z) := by
  have hd : 1+p*z ≠ 0 := h.ne'
  rw [sub_eq_iff_eq_add, div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd]
  ring

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem one_color_cost (s : Finset ι) (u : ι → E) (x : E)
    (hu : ∀ i ∈ s, ‖u i‖^2 ≤ 16)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i,u j⟫ = 0) :
    ∑ i ∈ s, ⟪x,u i⟫^2 ≤ 16*‖x‖^2 := by
  classical
  let z := ∑ i ∈ s, ⟪x,u i⟫ • u i
  have h1 : ⟪x,z⟫ = ∑ i ∈ s, ⟪x,u i⟫^2 := by
    simp [z,inner_sum,real_inner_smul_right,sq]
  have h2 : ⟪z,z⟫ ≤ 16 * ∑ i ∈ s, ⟪x,u i⟫^2 := by
    simp only [z,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [sum_eq_single_of_mem i hi]
    · rw [real_inner_self_eq_norm_sq]
      nlinarith only [mul_le_mul_of_nonneg_left (hu i hi) (sq_nonneg ⟪x,u i⟫)]
    · intro j hj hji
      rw [h j hj i hi hji]
      ring
  have ht := real_inner_self_nonneg (x := (16:ℝ) • x - z)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm x z] at ht
  linarith only [h1,h2,ht]

theorem projection_deficit (x y : E) :
    2*⟪x,y⟫-‖y‖^2=‖x‖^2-‖x-y‖^2 := by
  rw [norm_sub_sq_real]
  ring

theorem energy_error (x a : E) (eps : ℝ) (h : ‖x-a‖ ≤ eps) :
    ‖x‖^2 ≤ 2*⟪x,a⟫-‖a‖^2+eps^2 := by
  rw [projection_deficit]
  nlinarith [norm_nonneg (x-a)]

end Hilbert

theorem martingale_budget (s v a k r m j t : ℝ)
    (h : s ≤ 2*t*(2*(16*k*v)+8*a^2*(r+m*(512*j*t)))) :
    s ≤ 64*k*t*v+16*a^2*t*(r+512*m*j*t) := by
  apply h.trans
  exact le_of_eq (by ring)

theorem scalar_moment (x y b : ℝ) (h : y=1-x) :
    b*y = b*(1-x^2)/2+b*y^2/2 := by rw [h]; ring

theorem force_square_estimate (u v c e r a d : ℝ)
    (hu : u=2*v-c+e) (hv : |v-a| ≤ r)
    (hc : |c-d| ≤ r) (he : 0 ≤ e) (he' : e ≤ r) :
    |u-(2*a-d)| ≤ 4*r := by
  rw [abs_le] at hv hc ⊢
  constructor <;> linarith

theorem three_axes (x y z q r : ℝ) (hx : |x-1/2| ≤ r)
    (hy : |y-1/2| ≤ r) (hz : |z-1/2| ≤ r)
    (hq : |q-(x+y+z)/2| ≤ r) : |q-3/4| ≤ 5*r/2 := by
  rw [abs_le] at hx hy hz hq ⊢
  constructor <;> linarith

theorem speed_division (m e : ℝ) (hm : 0 < m) :
    (1/m)*(m*(e/3))=e/3 := by field_simp

theorem signed_mixture (v d w a t n b j k : ℝ)
    (hv : v=w+d) (hw : w ≤ 6*n/b*t+j) (hd : d ≤ k)
    (ha : 6*t ≤ a) (hn : 0 ≤ n) (hb : 0 < b) :
    v ≤ n/b*a+(j+k) := by
  have hx := mul_le_mul_of_nonneg_left ha (show 0 ≤ n/b by positivity)
  rw [mul_div_assoc] at hw
  linarith only [hv,hw,hd,hx]

end UnifiedTheory.Audit.WilsonSumChainBounds
