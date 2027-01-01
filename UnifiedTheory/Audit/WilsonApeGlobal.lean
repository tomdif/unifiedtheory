/-
Finite inequalities for WILSON_APE2_GLOBAL.md and WILSON_APE2_RESPONSE.md.
This file includes the signed movement estimate in a real inner product space
and the bounds for the two-connector exchange. The discrete path witness has
a separate rational checker. No assertion here of a formalized gauge integral.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonApeGlobal

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projected_square (g z : E) (hg : inner ℝ g g = 1) :
    inner ℝ g z ≤ (1 + inner ℝ z z) / 2 := by
  have h := real_inner_self_nonneg (x := g-z)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hg, real_inner_comm g z] at h
  linarith

/-- Signed support before averaging over the finite reflection group.
The scalars a and b include the denominator of the projection. -/
theorem signed_move (g y q : E) (a b : ℝ)
    (hg : inner ℝ g g = 1) (hy : inner ℝ y y = 1) (hq : inner ℝ q q = 1) :
    (a+b)*inner ℝ g y + (b-a)*inner ℝ g q ≤
    1/2 + 2*b^2 + (a^2-b^2)*inner ℝ (y-q) (y-q)/2 := by
  have h := projected_square g ((a+b) • y + (b-a) • q) hg
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hy,hq,real_inner_comm q y] at h
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hy,hq,real_inner_comm q y]
  linarith only [h]

/-- A weighted inner product inequality for either exchange component. -/
theorem weighted_pair (x y : E) (t : ℝ) (ht : 0 < t) :
    2 * inner ℝ x y ≤ t * inner ℝ x x + inner ℝ y y / t := by
  have h := real_inner_self_nonneg (x := t • x-y)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x y] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith only [h]

theorem unit_pair_projection (g x : E) (hg : inner ℝ g g = 1) :
    inner ℝ (x - (inner ℝ g x) • g) (x - (inner ℝ g x) • g) =
      inner ℝ x x - (inner ℝ g x)^2 := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hg,real_inner_comm x g]
  ring

theorem exchange_orthogonal (x y : E) (h : inner ℝ x x = inner ℝ y y) :
    inner ℝ (x-y) (x+y) = 0 := by
  simp only [inner_sub_left,inner_add_right,h,real_inner_comm y x]
  ring

end Geometry

theorem radial_support (c z : ℝ) (h : (2-c/12)^2 ≤ 4-10*z/3) :
    z ≤ c/10-c^2/480 := by
  linarith only [h]

theorem double_move (c z : ℝ) (h : (2-c)^2 ≤ 4-z) :
    z ≤ 4*c-c^2 := by
  linarith only [h]

theorem pin_change (y p f r : ℝ) (h : |y-p| ≤ r) :
    f*p ≤ f*y+|f| * r := by
  have k := mul_le_mul_of_nonneg_left h (abs_nonneg f)
  rw [← abs_mul] at k
  linarith [neg_le_abs (f*(y-p))]

theorem box_product (r x t u : ℝ) (h : 0 ≤ (t-r)*(x-u)) :
    (1-r)*(u-1/2)+(x-u)*(1-t) ≤ (1-r)*(x-1/2) := by
  linarith only [h]

theorem radial_pair_variance (m r s v : ℝ) (hm : m = 1-r)
    (hv : 9*v = 25*m^2 + 4 - 20*(1-s)) :
    9*(1-v) = 50*r-25*r^2-20*s := by
  rw [hm] at hv
  linarith only [hv]

theorem radial_secant (l r h : ℝ) (hl : l ≤ r) (hh : r ≤ h) :
    (50-25*(l+h))*r+25*l*h ≤ 50*r-25*r^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

theorem signed_exchange (k l w w' u v : ℝ) (hk : 0 < k) (hl : k ≤ l)
    (hu : w ≤ u) (hv : v ≤ w') :
    (l-k)*w+(1/l-1/k)*w' ≤ (l-k)*u+(1/l-1/k)*v := by
  have hi := one_div_le_one_div_of_le hk hl
  exact add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl))
    (mul_le_mul_of_nonpos_left hv (sub_nonpos.mpr hi))

/-- Algebra of removing the common projection from the exchange-even
components. Here h is the squared denominator and A is the side cost. -/
theorem exchange_bound (k l h u v q j A : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hh : 0 < h)
    (pair : 2*(1-2*h*A+h^2*A^2/2) ≤
      h*(k*u+v/k) + 2*h*q*j + l*(1-h*(u+q^2)) + (1-h*(v+j^2))/l) :
    (l-k)*u+(1/l-1/k)*v+(l*q-j)^2/l ≤
      4*A-h*A^2+(l-1)^2/(l*h) := by
  field_simp at pair ⊢
  linarith only [pair]

theorem tangent_lower (z c : ℝ) : 2*c*z-c^2 ≤ z^2 := by
  linarith only [sq_nonneg (z-c)]

theorem chord_upper (z c : ℝ) (hc : 0 < c) :
    z ≤ (z^2+c^2)/(2*c) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*c)]
  linarith only [sq_nonneg (z-c)]

theorem incompatible_rows {ι : Type*} (s : Finset ι) (f b : ι → ℝ) (cost : ℝ)
    (hf : ∀ i ∈ s, f i ≤ 0) (hb : ∀ i ∈ s, 0 ≤ b i)
    (w : 0 < cost + ∑ i ∈ s, b i * f i) : 0 < cost := by
  have h : (∑ i ∈ s, b i * f i) ≤ 0 := Finset.sum_nonpos fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (hb i hi) (hf i hi)
  linarith

theorem flip_excess (x y : ℝ) (h : 1001/1000*y ≤ x) :
    (x+y)/2001 ≤ x-y := by
  linarith

theorem collar_weight (k : ℕ) (a c r : ℝ) (hr : 0 ≤ r)
    (h : c*(1-r) ≤ a*r) : c*((1-r)*r^k) ≤ a*r^(k+1) := by
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hr k)]

theorem reversed_fraction (p : ℝ) (hp : 2*p < 1) :
    1 + p/(1-2*p) = (1-p)/(1-2*p) := by
  have hn : 1-2*p ≠ 0 := by linarith
  rw [eq_div_iff hn, add_mul, one_mul, div_mul_cancel₀ p hn]
  ring

theorem flip_slope (p : ℝ) (lo : 448031292/1000000000 ≤ p)
    (hi : 2*p ≤ 9554060851/10000000000) : 21 < 4*(1-p)/(1-2*p) := by
  rw [lt_div_iff₀ (by linarith : 0 < 1-2*p)]
  linarith

end UnifiedTheory.Audit.WilsonApeGlobal
