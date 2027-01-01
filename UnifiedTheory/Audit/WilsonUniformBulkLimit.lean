import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite arithmetic implications of WILSON_PERIODIC_TRACE_LIMIT and
WILSON_UNIFORM_BULK_LIMIT. The transfer hypotheses, norm monotonicity,
interpolation and limiting arguments are on paper.
-/
namespace UnifiedTheory.Audit.WilsonUniformBulkLimit

theorem cube_subtraction (z a b v : ℝ) :
    z - (16*v)*a = (z - v*b) - 16*v*(a - b/16) := by ring

theorem double_ratio (f g c v : ℝ) :
    2 * (f-v*c) - (g-2*v*c) = 2*f-g := by ring

theorem perron_log_lower (u w : ℝ) (h : w ≤ u) :
    u ≤ 2*u-w := by linarith

theorem square_packing (u v p : ℝ) (hv : v ≤ u^2)
    (hp : 0 ≤ p) (hp' : p ≤ u) (hu : u ≤ 1) :
    (1+p)^2*(1+v) ≤ (1+u)^2*(1+p^2) := by
  have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg (1+p))
  have h2 : u*p ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hu hp)
    (by nlinarith)
  have h3 := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h2)
  linarith

theorem above_one (u v p : ℝ) (hv : v ≤ u)
    (hu : 1 ≤ u) :
    (1+p)^2*(1+v) ≤ (1+u)^2*(1+p^2) := by
  have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg (1+p))
  have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+p^2 by nlinarith [sq_nonneg p])
  have h3 : (1+p)^2 ≤ (1+u)*(1+p^2) := by nlinarith [sq_nonneg (1-p)]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1+u by linarith)
  linarith

theorem exchange_clock (r x y z : ℝ) (hm : 2*x ≤ r*y) :
    2*x-z ≤ r*y-z := by linarith

theorem concave_secant (r x y z : ℝ)
    (hc : y*(r-1) ≤ z+(r-2)*x) :
    r*x-z ≤ (r-1)*(2*x-y) := by linarith

theorem three_lengths (u v w z a b c : ℝ)
    (h1 : v ≤ a*u) (h2 : w ≤ b*v) (h3 : z ≤ c*w)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    z ≤ u*(a*b*c) := by
  calc
    z ≤ c*w := h3
    _ ≤ c*(b*v) := mul_le_mul_of_nonneg_left h2 hc
    _ ≤ c*(b*(a*u)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hb) hc
    _ = _ := by ring

theorem wall_loss (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (a-1)*(b-1)*(c-1) ≤ a*b*c := by
  have hb' : 0 ≤ b-1 := by linarith
  have hc' : 0 ≤ c-1 := by linarith
  apply mul_le_mul _ (by linarith) hc' (mul_nonneg (by linarith) (by linarith))
  exact mul_le_mul (by linarith) (by linarith) hb' (by linarith)

theorem four_walls (u v w x y a b c d C : ℝ)
    (h1 : u-v ≤ C*a) (h2 : v-w ≤ C*b)
    (h3 : w-x ≤ C*c) (h4 : x-y ≤ C*d) :
    u-y ≤ C*(a+b+c+d) := by linarith

theorem mixed_error (p q r s C : ℝ) (h1 : 0 ≤ p-r) (h2 : p-r ≤ C)
    (h3 : 0 ≤ q-s) (h4 : q-s ≤ C) :
    -C ≤ (p-q)-(r-s) ∧ (p-q)-(r-s) ≤ C := by
  constructor <;> linarith

theorem pressure_cauchy (p q x y u v C a : ℝ)
    (hp : p+x = u) (hq : q+y = v)
    (hu : u ≤ C) (hv : 0 ≤ v) (hxy : y-x ≤ a) :
    p-q ≤ C+a := by linarith

theorem cube_recurrence (p q c : ℝ) (h : c ≤ 16*p-q) :
    c-15*p ≤ (c-15*q)/16 := by linarith

theorem uniform_floor (p q c : ℝ) (h : p ≤ q) (hs : c ≤ 16*p-q) :
    c ≤ 15*p := by linarith

theorem coercive_tail (h q : ℝ) (hn : 0 ≤ h)
    (hq : q < 1) (hb : h ≤ q*h) : h = 0 := by
  by_contra hne
  have hp : 0 < h := lt_of_le_of_ne hn (Ne.symm hne)
  have hn' := mul_pos (sub_pos.mpr hq) hp
  linarith

end UnifiedTheory.Audit.WilsonUniformBulkLimit

