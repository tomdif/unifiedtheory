/-
Scalar and ordered-sum steps of WILSON_PARITY_CLOCKS.md.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonParityClocks

theorem haar_constant : ((8:ℝ)/9)^2 * (5/4) = 1-1/81 := by norm_num

theorem rank_contradiction {m x : ℝ} (h : 1-1/81 < m^2)
    (h1 : 0 ≤ m) (h2 : m ≤ 8/9*x) (h3 : x^2 ≤ 5/4) :
    False := by nlinarith

theorem clipped_loss {r b : ℝ} (h : r ≤ 2*b) (hr : 2 ≤ r) :
    (r-2)^2 ≤ 4*(b-1)^2 := by nlinarith

theorem clipped_mass {x y : ℝ} (hy : 0 ≤ y)
    (hy2 : y^2 ≤ 2/100000000) (hx : 1-2*y ≤ x) :
    99/100 ≤ x^2 := by
  have h : y ≤ 1/1000 := by nlinarith
  have hx1 : 998/1000 ≤ x := by linarith
  nlinarith

theorem fourth_control {x : ℝ} (hx : x^2 ≤ 4) :
    x^4 ≤ 4*x^2 := by
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

theorem odd_overlap {e y d : ℝ} (hd : 0 < d) (he : e ≤ 4*17^2*d/100000000)
    (h : d*y ≤ e) : y ≤ 4*17^2/100000000 := by
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith

theorem disjoint_five :
    5*4+20*4*17^2/(100000000:ℝ) < (5*99/100)^2 := by norm_num

theorem overlap_contradiction {e s : ℝ}
    (hl : 5*99/100 ≤ s) (hs : s^2 ≤ e)
    (hu : e ≤ 5*4+20*4*17^2/100000000) : False := by
  nlinarith [disjoint_five]

theorem five_multiples :
    (32:ℝ)^2/2^16 = 1/64 := by norm_num

theorem variation_budget :
    (4:ℝ)^2*(4/100000)*(4+4/100000) < (1/10)^2 := by norm_num

theorem decision {a b : ℝ} (ha : 9/10 < a) (hab : a-b ≤ 1/10)
    (hb : b ≤ 1/4) : False := by linarith

theorem folded_error_budget :
    (192:ℝ)/2^25+1/200 < 1/80 := by norm_num

theorem terms : (3:ℕ)*4^3=192 := by norm_num

theorem product_error (d : ℝ) :
    6*(3*(2*d)*5^2)=900*d := by ring

theorem perm_losses {a b c d e : ℝ} (h0 : 2*b ≤ a+c) (h1 : 2*c ≤ b+d)
    (h2 : 2*d ≤ c+e) :
    a+c+e-(b+c+d) ≥ 0 ∧
    a+c+e-3*c ≥ a+c-2*b ∧ a+c+e-3*c ≥ c+e-2*d ∧
    a+c+e-(2*b+e) ≥ 0 ∧ a+c+e-(a+2*d) ≥ 0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem loss_or {a b c d e u : ℝ} (h0 : 2*b ≤ a+c) (h1 : 2*c ≤ b+d)
    (h2 : 2*d ≤ c+e)
    (h : a+c+e-3*c ≤ u ∨ a+c+e-(2*b+e) ≤ u ∨ a+c+e-(a+2*d) ≤ u) :
    a+c-2*b ≤ u ∨ c+e-2*d ≤ u := by
  rcases h with h|h|h
  · exact Or.inl (le_trans (perm_losses h0 h1 h2).2.1 h)
  · left; linarith
  · right; linarith

theorem concave_gain {r m x : ℝ} (hx : 0 ≤ x) (hr : 1/2 ≤ r)
    (hc : r*x ≤ m) : x ≤ 2*m := by
  linarith only [hc,mul_le_mul_of_nonneg_right hr hx]

theorem affine_identity (a b : ℝ) :
    a+2*b=5*(a+b)-4*(a+(3/4)*b) := by ring

theorem affine_removal {a b c d : ℝ} (hc : 0 ≤ c) (hm : 4*b ≤ 3*a)
    (he : c ≤ 5*b-4*a+d) : b ≤ 3*d := by linarith

theorem disk_lengths {v r B : ℝ} (hv : 2*v ≤ r) (hr : r ≤ 22*B/10)
    (hB : 0 ≤ B) : v+8*r/3 ≤ 8*B := by linarith

theorem parity_cover (u v y : Bool) :
    (u = true ∧ v = true ∧ y = true) ∨ (u = false ∨ v = false ∨ y = false) := by
  cases u <;> cases v <;> cases y <;> decide

end UnifiedTheory.Audit.WilsonParityClocks

