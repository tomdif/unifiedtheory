/-
Finite calculations for WILSON_NEUTRAL_PURITY.md.
The transfer representations, compactness and analytic estimates are
separate inputs. The concavity obstruction only needs four orders.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonNeutralPurity

/-- Put k = b+1 and read the orders at clocks 1, 2, 2+1/k, 4.
    The chord between 2 and 4 forces the first step to be at least one,
    whereas the chord through 2 makes it smaller than one. -/
theorem no_integer_orders {a b c d k : ℕ} (hb : 0 < b) (hk : k = b+1)
    (doubling : 2*b ≤ d)
    (left : a + k*c ≤ (k+1)*b)
    (right : (2*k-1)*b + d ≤ 2*k*c) : False := by
  have hk' : 0 < k := by omega
  have hstep : b < c := by
    by_contra! hc
    have hmul := Nat.mul_le_mul_left (2*k) hc
    have hi : 2*k-1+1=2*k := by omega
    have hid := congrArg (fun i : ℕ => i*b) hi
    nlinarith
  have hn := Nat.mul_le_mul_left k (show b+1 ≤ c from hstep)
  nlinarith

theorem single_twist_lower {p Z r : ℝ} (h : p - (Z - p) ≤ r) :
    2*p - Z ≤ r := by linarith

theorem disjoint_tests {p Z star : ℝ} (hp : 1 ≤ p)
    (hs : p + 3 * (2*p-Z) / 8 ≤ star) (hz : Z ≤ 11/10) :
    107/80 ≤ star := by linarith

/-- The triple-odd character can have fractional limiting weight
    before the twist comparisons. -/
theorem character_limits {a b c : ℝ} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : 0 ≤ c) (hd : c ≤ 1)
    (two : 0 ≤ 1-a-b+c)
    (three : 0 ≤ 1-3*a+3*b-c)
    (erase₂ : 1-a-b+c ≤ 1+a-b-c)
    (erase₃ : 1-3*a+3*b-c ≤ 1+a-b-c) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact Or.inl ⟨ha, hb, by linarith⟩
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr ⟨ha, hb, by linarith⟩

/-- Spatial control of the normalized log from the two power sums. -/
theorem spatial_change {u v w p x y z r : ℝ} (h : u < v)
    (hn : 0 ≤ z) (lower : (v-u)*y ≤ v*p-u*r)
    (upper : v*p-u*r ≤ w*x-u*z) (hu : 0 ≤ u) :
    y ≤ w*x/(v-u) := by
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith only [lower, upper, mul_nonneg hu hn]

theorem resize_factor {s n : ℝ} (hs : 0 < s) (hn : n ≤ 3001*s/2000) :
    2*n/(2*s-n) ≤ 7 := by
  have d : 0 < 2*s-n := by linarith
  rw [div_le_iff₀ d]
  linarith

theorem rate {s n : ℝ} (hs : 0 < s) (hp : 0 < n)
    (hn : n ≤ 3001*s/2000) :
    5/s ≤ (12-301/100)/n := by
  rw [div_le_div_iff₀ hs hp]
  linarith

theorem three_steps {a b c d : ℝ} (hb : b ≤ 7*a) (hc : c ≤ 7*b)
    (hd : d ≤ 7*c) : 2*d ≤ 2*7^3*a := by linarith

theorem square_budget {x : ℝ} (h : x^2 ≤ 128 / 10^20) :
    2*7^3*x < 1/10^6 := by
  by_contra! h'
  have b : 1/10^6 ≤ 2*7^3*x := h'
  nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/10^6) b]

theorem switch_ratio {a b X Y t : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (eq : a*Y = b*X) (h : b ≤ t*Y) : a ≤ t*X := by
  apply le_of_mul_le_mul_right _ hY
  linarith only [eq, mul_le_mul_of_nonneg_right h hX.le]

theorem rotated_charge {x r z : ℝ} (hr : 0 ≤ r) (hz : z ≤ 2)
    (h : x ≤ z*r) : x ≤ 2*r := by
  linarith only [h, mul_le_mul_of_nonneg_right hz hr]

theorem flux_union {x y z cost u : ℝ} (cover : u ≤ x+y+z)
    (hx : x ≤ cost) (hy : y ≤ cost) (hz : z ≤ cost) : u ≤ 3*cost := by
  linarith

theorem flux_power {g L k T : ℝ} (hk : 0 < k) :
    (g*L/3)*(T/(2*k)) = g*L*T/(6*k) := by
  field_simp
  ring

theorem modulus_distance {x gap y : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hl : 0 < gap) (h : gap*(1-x^2) ≤ y) : 2-2*x ≤ 2*y/gap := by
  rw [le_div_iff₀ hl]
  have h2 : 0 ≤ x-x*x := by nlinarith
  linarith only [h, mul_nonneg hl.le h2]

/-- Compare a complete bounded strip, before separating its readings. -/
theorem whole_strip {x y z d t : ℝ} (h : |x-y| ≤ d) (k : |y-z| ≤ 2*t) :
    |x-z| ≤ d+2*t := by
  rw [abs_le] at h k ⊢
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonNeutralPurity

