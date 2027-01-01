/-
  Algebra for replacing the two middle spins of a length-three path,
  passing to short intervals and compressing a positive response.
  The Wilson integral and uniformity arguments are separate.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonChainBridgeBounds

section RealSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair_edge (x y p q : E) :
    inner ℝ (x+p) (y+q) + inner ℝ (x-p) (y-q) =
      2 * (inner ℝ x y + inner ℝ p q) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

theorem field_sum (a x p : E) :
    inner ℝ a (x+p) + inner ℝ a (x-p) = 2 * inner ℝ a x := by
  simp only [inner_add_right, inner_sub_right]
  ring

theorem orthogonal_budget (x y z : E) (hx : inner ℝ x x = 1)
    (hz : inner ℝ z z = 1) (hy : inner ℝ y y = 1)
    (h : inner ℝ x z = 0) :
    (inner ℝ x y)^2 + (inner ℝ z y)^2 ≤ 1 := by
  have h' := real_inner_self_nonneg
    (x := y - (inner ℝ x y) • x - (inner ℝ z y) • z)
  have hzx : inner ℝ z x = 0 := by rw [real_inner_comm, h]
  simp only [inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, hx, hz, hy, h, hzx,
    show inner ℝ y x = inner ℝ x y from real_inner_comm _ _,
    show inner ℝ y z = inner ℝ z y from real_inner_comm _ _] at h'
  linarith

theorem orthogonal_split (x y : E) (ho : inner ℝ x y = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real, ho]
  ring

end RealSpace

theorem projection_length (a c l : ℝ) (hl : 0 ≤ l)
    (h : a^2 + c^2 ≤ 1) (hp : l^2 = 1 - c^2) : a ≤ l := by
  nlinarith

theorem spin_norm (m q r : ℝ) (hs : m^2+q^2 = 1) (hr : r^2 = 3) :
    m^2 + (q/2)^2 + (r*q/2)^2 = 1 := by
  linarith [congrArg (fun t : ℝ => t*q^2) hr]

theorem middle_edge (a b c r : ℝ) (hr : r^2 = 3) (hc : a ≤ c) :
    a/2 ≤ ((-a+r*b+r^2*c)/4+(-a-r*b+r^2*c)/4)/2 := by
  linarith [congrArg (fun t : ℝ => t*c) hr]

theorem three_edge_loss (x y z u v w : ℝ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hu : x/2 ≤ u) (hv : y/2 ≤ v) (hw : z/2 ≤ w) :
    2*((x+y+z)-(u+v+w)) ≤ 3 := by linarith

theorem opposite_ends (t l : ℝ) (h : l^2 = 2-2*t) :
    3/2 - (t+l) = (l-1)^2/2 := by linarith

theorem two_cap_loss (u v l r c : ℝ)
    (hl : l ≤ 6) (hr : r ≤ 6) (hc : -(u^2+v^2)/2 ≤ c) :
    l*u^2/2 + r*v^2/2 - c ≤ 7/2*(u^2+v^2) := by
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg u),
    mul_le_mul_of_nonneg_right hr (sq_nonneg v)]

theorem two_residuals (a b m : ℝ) :
    (a-b)^2 ≤ 2*((a-m)^2+(b-m)^2) := by
  linarith [sq_nonneg (a+b-2*m)]

theorem length_cost (n c f x : ℝ) (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hf : f ≤ 3*x) : n*(4*c*f)/2 ≤ 6*n*c*x := by
  linarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hn hc)]

theorem alignment (a b : ℝ) (hb : 0 ≤ b)
    (ha' : a ≤ 104/100) (hb' : b ≤ 108/100) :
    5 < 16-4*(a+b)-a*b := by
  linarith [mul_le_mul ha' hb' hb (by norm_num : (0:ℝ) ≤ 104/100)]

theorem maximizing_field (a x : ℝ) (ha : 292/100 ≤ a)
    (hx : 0 ≤ x) : (3:ℝ)^2 < a^2 + 1 + 2*x := by nlinarith

theorem pair_defect (x y z r : ℝ)
    (h : (1-r)*(x+y) ≤ x+y+2*z) :
    -2*z ≤ r*(x+y) := by linarith

theorem degree_two (x y z r : ℝ) (hr : 0 ≤ r)
    (hy : y ≤ 2*x) (hz : -z ≤ r*y) :
    (1-2*r)*x ≤ x+z := by
  linarith [mul_le_mul_of_nonneg_left hy hr]

theorem heat_exponent (u : ℝ) (hu : 1 ≤ u) (hv : u ≤ 10/9) :
    -1/10+(u-1)^2 ≤ -(1:ℝ)/16 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem price_threshold (d p : ℝ) (h : 1/100 ≤ d) (hp : d^2 = 2*p) :
    1/20000 ≤ p := by nlinarith

theorem union_exponent (b k c : ℝ) (hk : 0 ≤ k)
    (h : c*k ≤ b/160000) :
    -b*k/80000+c*k^2 ≤ -b*k/160000 := by
  linarith [mul_le_mul_of_nonneg_right h hk]

theorem block_multiplicity (v u g e m : ℝ)
    (hu : v ≤ g+2*u) (hg : g ≤ m*e) (he : u ≤ 2*m*e) :
    v ≤ 5*m*e := by linarith

theorem norm_square_increment (x y r : ℝ) (hy' : y ≤ 1)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ≤ y+r) :
    x^2 ≤ y^2+2*r+r^2 := by
  nlinarith [mul_self_le_mul_self hx h, mul_le_mul_of_nonneg_right hy' hr]

theorem compressed_deficit (d v w d' v' w' r t s e : ℝ)
    (hs : 0 ≤ s)
    (hd : d ≤ d'+e) (hv : v = v'+r) (hw : w' ≤ w+r) :
    4*d+t*v-s*w ≤ 4*d'+t*v'-s*w'+4*e+(t+s)*r := by
  rw [hv]
  linarith [mul_le_mul_of_nonneg_left hw hs]

end UnifiedTheory.Audit.WilsonChainBridgeBounds
