/-
  Finite steps for WILSON_SEAM_ENDPOINTS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSeamEndpoints
open Real Finset

theorem twisted_ratio {x y e : ℝ} (he : 0 ≤ e) (hs : e ≤ 1/2)
    (hx : |x-1| ≤ e) (hy : |y-1| ≤ e) :
    |x/y-1| ≤ 4*e := by
  rw [abs_le] at hx hy ⊢
  have ht : 0 < y := by linarith
  have h : e/2 ≤ e*y :=
    by nlinarith
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ ht]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ ht]
    linarith

theorem disjoint_color_budgets {a b c d H : ℝ}
    (ha : a ≤ H) (hb : b ≤ H) (hc : c ≤ H) (hd : d ≤ H) :
    (a+b+c+d)/4 ≤ H := by linarith

theorem tangent_bound {g K L d M : ℝ} (hg : 0 < g) (hk : 0 ≤ K)
    (hl : L ≤ M*g^2) (ht : K+g*d ≤ L) :
    d ≤ M*g := by
  apply le_of_mul_le_mul_left _ hg
  linarith only [hk,hl,ht]

theorem nonnegative_response {g K d : ℝ} (hg : 0 < g)
    (hk : 0 ≤ K) (ht : K-g*d ≤ 0) : 0 ≤ d := by
  apply nonneg_of_mul_nonneg_right _ hg
  linarith

theorem difference_one_sided {x y t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ t)
    (hy : 0 ≤ y) (hy' : y ≤ t) : |x-y| ≤ t := by
  rw [abs_le]
  constructor <;> linarith

theorem square_coefficient (w z : ℝ) :
    4 * (4*w*z/(4:ℝ)^4) = w*z/16 := by ring

theorem chord_identity (x : ℝ) :
    2*(1-x) = (1-x^2)+(1-x)^2 := by ring

theorem product_chords (x y : ℝ) :
    x*y = 1-((1-x^2)+(1-y^2))/2-(x-y)^2/2 := by ring

theorem chord_cost (x y : ℝ) : (x-y)^2/2 ≤ (1-x)^2+(1-y)^2 := by
  nlinarith [sq_nonneg (2-x-y)]

theorem centered_two_faces {p r s u v w A B t z : ℝ}
    (hr : |r-A| ≤ t) (hs : |s-B| ≤ t) (hu : 0 ≤ u)
    (hu' : u ≤ z) (hp : p = 1-(r+s)/2-u)
    (hv : v = 1-(A+B)/2) (hw : w = t+z) :
    |p-v| ≤ w := by
  rw [abs_le] at hr hs ⊢
  constructor <;> linarith

theorem score_contrast {x y c p q a e r s : ℝ}
    (ha : 0 ≤ a) (hp : |p-q| ≤ e)
    (hx : |x-c-a*p| ≤ r) (hy : |y-c-a*q| ≤ r) (hs : s = a*e+2*r) :
    |x-y| ≤ s := by
  rw [abs_le] at hp hx hy ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.1 ha,
                            mul_le_mul_of_nonneg_left hp.2 ha]

theorem two_cutoff (N b : ℝ) (hb : b ≠ 0) (hN : N ≠ 0) :
    (2*N^2)^3*b*(1/(N^3*b))^2 = 8/b := by
  field_simp
  ring

theorem three_cutoff (n t : ℝ) (hn : n ≠ 0) (ht : t ≠ 0) :
    (2*n^4)^3*((t^2/n^3)^4/(t^9)+(t^2/n^3)^6)
    = 8*(1/t+t^12/n^6) := by
  field_simp
  ring

theorem middle_intervals (u v x y p q : ℝ)
    (h : x = 32*(u+v)) (h' : y = 48*(p+q)) :
    32*(v-3/2*q) = (x-y)-32*u+48*p := by
  rw [h,h']
  ring

theorem threshold_rescale :
    48*(2903/1500000:ℚ) = 32*(2903/1000000:ℚ) ∧
    48*(2898/1500000:ℚ) = 32*(2898/1000000:ℚ) := by norm_num

end UnifiedTheory.Audit.WilsonSeamEndpoints
