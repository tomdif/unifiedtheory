/-
  Finite algebra in the open gauge, replacement and quantitative row estimates.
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
namespace UnifiedTheory.Audit.WilsonBoundaryCoolingBounds
open Finset
open scoped RealInnerProductSpace


theorem small_gauge_absorb (x c s : ℝ) (hx : 0 ≤ x)
    (hs : c*x ≤ 1/2) (h : x ≤ c*(s+x^2)) :
    x ≤ 2*c*s := by
  nlinarith [mul_le_mul_of_nonneg_right hs hx]

theorem gaussian_price_deviation (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x-y| ≤ z) :
    |x^2-y^2| ≤ z*(2*y+z) := by
  have hz : 0 ≤ z := le_trans (abs_nonneg _) h
  have hb := (abs_le.mp h).2
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy), mul_comm (x+y)]
  exact mul_le_mul h (by linarith) (add_nonneg hx hy) hz

theorem projection_price (x y z c : ℝ) (h : x ≤ c*y+z)
    (hc : 0 ≤ c) (h1 : y ≤ z) : x ≤ (c+1)*z := by
  linarith [mul_le_mul_of_nonneg_left h1 hc]

theorem tile_rank (t : ℝ) (ht : 0 < t) :
    4*t^3*(t-1)-t^4+1 = 3*t^4-4*t^3+1 ∧
    4*t^3*(t-1) ≤ 4*t^4 := by
  constructor
  · ring
  · linarith [(by positivity : 0 < t^3)]

theorem reflection_count (k a b : ℤ) :
    (2*a+k)+(2*b+k)=2*(a+b+k) := by ring

theorem reflection_drop (a b l r m : ℤ) :
    (2*a+2*l+m)+(2*b+2*r+m)<2*(a+b+l+r+m+1) := by linarith

theorem surface_window (u d : ℝ) (hd : d < 1/4) (ha : 4*u-1 < d) :
    u < 5/16 := by linarith

theorem surface_choice (u : ℝ) (hu : 1/4 < u) (hh : u < 5/16) :
    ∃ d v : ℝ, 0 < d ∧ 4*u-1 < d ∧ d < v ∧ v < 1/4 := by
  exact ⟨(4*u-1+1/4)/2, (4*u-1+3/4)/4,
    by linarith, by linarith, by linarith, by linarith⟩

theorem separation_slack (x y z e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x+y+(61/200)*z ≤ e+(3/10)*z) : z ≤ 200*e := by
  linarith

theorem row_gain (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : x^2 ≤ c*(x+y)*y) : x ≤ (2*c+1)*y := by
  by_contra! hlt
  have h1 : y < x := by linarith [mul_nonneg hc hy]
  have h2 := mul_le_mul_of_nonneg_right (show x+y ≤ 2*x by linarith)
    (mul_nonneg hc hy)
  linarith [mul_lt_mul_of_pos_left hlt (by linarith : 0 < x), mul_nonneg hx hy]

theorem row_blend (x y z : ℝ) :
    ((x+y+z)+(x+y))/2 = x+y+z/2 := by ring

theorem annulus_step (h H C e : ℝ) (hc : 0 ≤ C)
    (ha : h ≤ C*(H-h)+e) :
    h ≤ (C*H+e)/(1+C) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+C)]
  linarith

theorem replacement_error (x y w : ℝ) (hw : 0 < w)
    (h : |x| ≤ 2*|y|) : x^2/w ≤ 4*y^2/w := by
  apply div_le_div_of_nonneg_right _ hw.le
  nlinarith [mul_self_le_mul_self (abs_nonneg x) h, sq_abs x, sq_abs y]

theorem weighted_decay (d v : ℝ) (h : d < v) :
    2*d-2*v < 0 := by linarith

theorem scaled_moment_decay (p u : ℝ) (h : u < p/2) :
    u-p/2 < 0 := by linarith

theorem extended_constant (p : ℝ) (hp : 0 < p) :
    2*(5/16)/(3*p^2) = 5/(24*p^2) := by
  field_simp
  ring

theorem relative_gain (p : ℝ) (hp : 0 < p) :
    5/(24*p^2) = 5/4*(1/(6*p^2)) := by
  field_simp
  ring

theorem retained_constant (p : ℝ) (hp : 0 < p) :
    (1-(3:ℝ)/10)*(5/(24*p^2)) = 7/(48*p^2) := by
  field_simp
  ring

theorem summation_one_step (a b x y : ℝ) :
    (b-a)*x + b*(y-x) = b*y-a*x := by ring

theorem cube_root_edge (t : ℝ) (ht : t < 1/3) :
    3/2*t-1/2 < 0 ∧ 6*t-1 < 3*t ∧ 4*t-1/2 < 3*t := by
  constructor
  · linarith
  constructor <;> linarith

theorem recursion_step (y : ℝ) :
    (1:ℝ)/3-(1+y)/4 = (1/3-y)/4 := by ring

theorem recursion_exact (u : ℕ → ℝ) (h0 : u 0 = 1/4)
    (hs : ∀ n, u (n+1) = (1+u n)/4) (n : ℕ) :
    1/3-u n = (1/12)*(1/4:ℝ)^n := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih => rw [hs, recursion_step, ih, pow_succ]; ring

theorem nested_seam_cost (x y c X Y : ℝ) (hc : 0 ≤ c) (h : x ≤ y)
    (k : X ≤ Y) : x*c+X ≤ y*c+Y :=
  add_le_add (mul_le_mul_of_nonneg_right h hc) k

theorem nested_change_exponent (d v t s : ℝ) (hd : d < v)
    (hs : 0 < s) (ht : t < s/2) : t + 2*d - 2*v - s < 0 := by linarith

theorem cube_root_constant (p : ℝ) (hp : 0 < p) :
    2*(1/3)/(3*p^2) = 2/(9*p^2) ∧
      2/(9*p^2) = 4/3*(1/(6*p^2)) ∧
      (1-(3:ℝ)/10)*(2/(9*p^2)) = 7/(45*p^2) := by
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem two_directions (a b s : ℝ) (hab : 0 ≤ a) (h : a ≤ b)
    (hc : 0 ≤ s) (k : b*s ≤ 1) : a*s ≤ 1 ∧ 0 ≤ a*s := by
  exact ⟨le_trans (mul_le_mul_of_nonneg_right h hc) k, mul_nonneg hab hc⟩

theorem flux_capacity (c x y : ℝ) (hx : 0 < x)
    (h : 1 ≤ x*y) (h1 : y^2 ≤ c) : 1/x^2 ≤ c := by
  rw [div_le_iff₀ (by positivity : 0 < x^2)]
  have h2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) h
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]

theorem flux_constant (p : ℝ) (hp : 0 < p) :
    1/((1/2)/(2*p^2))=4*p^2 := by
  field_simp
  norm_num

theorem upper_rotation_constant (p : ℝ) :
    2*p^2/((1:ℝ)/3) = 6*p^2 := by ring

end UnifiedTheory.Audit.WilsonBoundaryCoolingBounds
