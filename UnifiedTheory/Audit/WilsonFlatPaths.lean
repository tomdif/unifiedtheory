/-
Algebra and finite counting for WILSON_FLAT_PATHS.md,
WILSON_DIRECTIONAL_SITES.md, WILSON_SEAM_EDGE.md and WILSON_ISLAND_SURFACE.md.
The geometric, stochastic, integration and spectral arguments are in the notes.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonFlatPaths

theorem pair_field (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2+b^2+2*a*b*z ≤ a^2+b^2+2*a*b*max z 0 := by
  have h := mul_le_mul_of_nonneg_left (le_max_left z 0) (show 0 ≤ 2*a*b by positivity)
  linarith

theorem field_envelope (a A b B z Z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ A) (hv : b ≤ B) (hz : 0 ≤ z) (ht : z ≤ Z) :
    a^2+b^2+2*a*b*z ≤ A^2+B^2+2*A*B*Z := by
  have h1 : 0 ≤ A := by linarith
  have h2 := mul_le_mul hu hv hb h1
  have h3 := mul_le_mul h2 ht hz (show 0 ≤ A*B by nlinarith)
  nlinarith

theorem auxiliary_prices (b g : ℝ) :
    b + 3*5*b*(1/3)^2 = 8/3*b ∧
    g + 2*5*g*(1/2)^2 = 7/2*g ∧
    2*5*b*(1/2)^2 + g*(1/4+2*(1/2)^2+1/4) = 5/2*b+g := by
  constructor
  · ring
  · constructor <;> ring

theorem incidence (m s a d t : ℕ) (hn : 1 ≤ m)
    (hi : s+2*a+2*d+3*t = 12*m) (he : a+2*t = 4*(m-1)) :
    (s+a+d+t)+d = 8*m+4 := by omega

theorem axis (x y z m d : ℕ) (h : x+y+z+2*d = 16*m+8) :
    16*m+8 ≤ 3*x+2*d ∨ 16*m+8 ≤ 3*y+2*d ∨ 16*m+8 ≤ 3*z+2*d := by omega

def pairs (b : ℕ) := (5-b)*(5-b-1)/2 - (2-b)

theorem terminal (b : ℕ) (h : b ≤ 5) : 2*pairs b ≤ 16 := by
  interval_cases b <;> decide

theorem straight_rows (b : ℕ) (h : 1 ≤ b) (k : b ≤ 5) :
    (1+((b:ℝ)-1)*(81/100))^3*(381/500:ℝ)^(16-2*pairs b) < (999/1000:ℝ)^3 := by
  interval_cases b <;> norm_num [pairs]

theorem turn_rows (b : ℕ) (h : 1 ≤ b) (k : b ≤ 4) :
    ((1+((b:ℝ)-1)*(81/100))/(81/100))^3*(381/500:ℝ)^(16-2*pairs b)
      < (999/1000:ℝ)^3 := by
  interval_cases b <;> norm_num [pairs]

theorem ordinary_rows :
    (1:ℝ)+4*(81/100) ≤ 106/25 ∧ (1:ℝ)+3*(81/100) ≤ 106/25*(81/100) := by norm_num

theorem price_of_turns (n₁ n₂ n₃ m a b c : ℝ)
    (h : n₁+2*n₂+3*n₃ = 12*m) (h₁ : 0 ≤ n₁) (h₃ : n₃ ≤ m)
    (ha : 2*a ≤ b) (hc : 3*b ≤ 2*c) :
    (2/3)*(n₁*a+n₂*b+n₃*c) ≤ m*(3*b+(2/3)*c) := by
  have s := mul_le_mul_of_nonneg_left ha h₁
  have t := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h₃)
  linarith [congrArg (fun x : ℝ => x*b) h]

theorem trace_penalty (x y D : ℝ) (h : (x-y)^2 ≤ D) :
    8 - 8*x*y ≤ 8 + 2*D := by nlinarith [sq_nonneg (x+y)]

theorem angular_average (tr r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : tr ≤ 96+2*r) : (1-s)*r+s*(tr-r)/3 ≤ r+32*s := by
  nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem loop_cost (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem sea_floor (e X Y E : ℝ) (h : e*X ≤ Y) (k : Y ≤ 64*E) :
    e/64*X ≤ E := by linarith

theorem cell_width (n l : ℝ) (h : 17/4 < n)
    (hl : n-1 ≤ 2*l) (hu : 2*l ≤ n+1) :
    n^2 ≤ 17/4*l*(n-l) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem surface_induction (n l : ℝ) (h : 17/4 < n)
    (hl : n-1 ≤ 2*l) (hu : 2*l ≤ n+1) :
    n^3*(1/l+1/n)+17/4*l^2 ≤ 17/4*n^2 := by
  have hn : 0 < n := by linarith
  have hp : 0 < l := by linarith
  have k := mul_le_mul_of_nonneg_left (cell_width n l h hl hu)
    (show 0 ≤ n+l by linarith)
  field_simp
  linarith

theorem surface_base (x : ℝ) (h : x ≤ 17/4) : x^3 ≤ 17/4*x^2 := by
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem nearest_neighbor_price (g : ℝ) : 17/4*(6*g) = 51/2*g := by ring

theorem two_levels (v a b c d e r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hv : v ≤ a+b) (ha : a ≤ c) (hb : b ≤ r*d) (hd : d ≤ e+s*a) :
    v ≤ c+r*(e+s*c) := by
  have h1 : d ≤ e+s*c := by linarith [mul_le_mul_of_nonneg_left ha hs]
  linarith [mul_le_mul_of_nonneg_left h1 hr]

theorem density_ratio (l h : ℝ) (h₁ : l < h) (t : ℝ) (ht : 1 ≤ t) (hd : h ≤ t^2*l) :
    (h-1)*(1-l)/(h-l) ≤ (t-1)/(t+1) := by
  have ha : 0 < t^2*l-l := by linarith
  calc
    _ ≤ (t^2*l-1)*(1-l)/(t^2*l-l) := by
      rw [div_le_div_iff₀ (by linarith) ha]
      linarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (1-l))]
    _ ≤ _ := by
      rw [div_le_div_iff₀ ha (by linarith)]
      linarith [mul_nonneg (show 0 ≤ t+1 by linarith) (sq_nonneg (1-t*l))]

theorem amplitude (m s : ℝ) (hm : 0 < m)
    (h : s*(49/100)^2 ≤ m/400) : s < m/90 := by linarith

theorem good_edges (m E x y : ℝ) (hm : 0 ≤ m) (h : 3*m-3*m/30 ≤ E)
    (hx : x ≤ 6*m/90) (hy : y ≤ m/10) : 5*m/2 ≤ E-x-y := by linarith

theorem net_price : (3/2:ℝ)*(5/2-1) = 9/4 := by norm_num

theorem lower_packet :
    (3:ℝ)*(22/7)^2/8^2+3/16 < 1 := by norm_num

end UnifiedTheory.Audit.WilsonFlatPaths
