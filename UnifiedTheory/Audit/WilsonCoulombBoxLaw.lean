/-
Finite comparisons used in WILSON_COULOMB_BOX_LAW.md. The Ward formula,
regularity estimates and integration of the probability measures are separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCoulombBoxLaw

-- The extension argument uses the two inequalities on the projection pairing.
theorem extension_floor (x g c : ℝ) (hx : 0 < x) (hc : 0 < c)
    (h : x^2 ≤ g * (c*x)) : x / c ≤ g := by
  rw [div_le_iff₀ hc]
  apply le_of_mul_le_mul_right _ hx
  linarith

theorem pure_gauge_unique (x a : ℝ) (ha : a < 1)
    (h : x^2 ≤ a*x^2) : x=0 := by
  by_contra hn
  exact (not_lt_of_ge h)
    (by simpa using mul_lt_mul_of_pos_right ha (sq_pos_of_ne_zero hn))

theorem inverse_stability (x c a : ℝ) (ha : a ≤ 1/2)
    (hx : 0 ≤ x) (h : x ≤ c + a*x) : x ≤ 2*c := by
  nlinarith

-- One cyclic component of the frame-divergence cancellation, in any rotated basis.
theorem moving_color {ι : Type*} [Fintype ι] (k u v : ι → ℝ) :
    (∑ i, ((k i * u i) * v i - (k i * v i) * u i)) = 0 := by
  apply sum_eq_zero
  intro i _
  ring

theorem derivative_cross {ι : Type*} [Fintype ι] (k t u v : ι → ℝ) :
    (∑ i, ((k i * u i) * (t i * v i) - (k i * v i) * (t i * u i))) = 0 := by
  apply sum_eq_zero
  intro i _
  ring

theorem product_remainder (k t u v e f g h : ℝ) :
    (k*u+e)*(t*v+h)-(k*v+f)*(t*u+g) =
      k*(u*h-v*g)+t*(e*v-f*u)+(e*h-f*g) := by ring

theorem truncated_weight (r b : ℝ) (hr : 1 ≤ r) (hb : r^2 ≤ b) :
    r^2/b ≤ 1 := by
  have hp : 0 < b := by nlinarith
  exact (div_le_iff₀ hp).mpr (by linarith)

theorem same_frame (r b : ℝ) (hr : 1 ≤ r) (hb : r^2 ≤ b) :
    r/b ≤ 1 := by
  have hp : 0 < b := by nlinarith
  exact (div_le_iff₀ hp).mpr (by nlinarith)

theorem quadratic_scale (r b : ℝ) (hr : 1 ≤ r) (hb : r^2 ≤ b) :
    r^2/b^2 ≤ 1/r^2 := by
  have hp : 0 < b := by nlinarith
  have hq : 0 < r := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_self_le_mul_self (sq_nonneg r) hb]

theorem frame_square_terms (r b : ℝ) (hr : 1 ≤ r) (hb : r^2 ≤ b) :
    1/(r*b^2)+1/b^3 ≤ 2/(r^2)^2 := by
  have hp : 0 < b := by nlinarith
  have hq : 0 < r := by linarith
  have h1 : 1/(r*b^2) ≤ 1/(r^2)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ b^2 := by nlinarith [mul_self_le_mul_self (sq_nonneg r) hb]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg b)]
  have h2 : 1/b^3 ≤ 1/(r^2)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ b^2 := by nlinarith [mul_self_le_mul_self (sq_nonneg r) hb]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ b by nlinarith) (sq_nonneg b)]
  have u := add_le_add h1 h2
  convert u using 1
  ring

theorem frame_product_terms (r b : ℝ) (hr : 0 < r) (hb : 0 < b) :
    (r/b) * (1/r^2) / b + (r/b)^2 * (1/r^3 + 1/r^2/b) =
           2/(r*b^2) + 1/b^3 := by field_simp; ring

theorem smoothed_norm (y a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : y^2 ≤ a*y+c^2) : y ≤ a+c := by
  by_contra! k
  nlinarith [mul_pos (sub_pos.mpr k) (show 0 < y+c by linarith)]

theorem shared_path_square {ι : Type*} [Fintype ι] (w k : ι → ℝ)
    (a b : ℝ) (h : ∀ i, 0 ≤ w i) (hk : ∀ i, k i ≤ a)
    (hs : ∑ i, w i ≤ b) (ha : 0 ≤ a) : ∑ i, w i*k i ≤ a*b := by
  calc
    _ ≤ ∑ i, a*w i := by
      apply sum_le_sum
      intro i _
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hk i) (h i)
    _ = a * ∑ i, w i := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs ha

theorem row_square {ι : Type*} [Fintype ι] (w k : ι → ℝ) (a : ℝ)
    (h : ∀ i, |w i| ≤ a*k i) :
    ∑ i, (w i)^2 ≤ a^2 * ∑ i, (k i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h' := mul_self_le_mul_self (abs_nonneg _) (h i)
  rw [← sq, sq_abs, ← sq, mul_pow] at h'
  exact h'

theorem row_to_hilbert_schmidt {ι : Type*} [Fintype ι] (w : ι → ℝ) (a c : ℝ)
    (h : ∀ i, w i ≤ a^2*c) : ∑ i, w i ≤ (Fintype.card ι : ℝ)*a^2*c := by
  calc
    _ ≤ ∑ _i : ι, a^2*c := sum_le_sum (fun i _ => h i)
    _ = _ := by simp [mul_assoc]

theorem stein_residual_split (x m c h w r : ℝ)
    (h1 : x*w=m*h+r) : c*h-x*w=(c-m)*h-r := by linarith

theorem stein_variation (x u v e r t : ℝ)
    (h : x=u+v+e) (hu : |u| ≤ r) (hv : |v| ≤ t) :
    |x| ≤ r+t+|e| := by
  rw [h]
  linarith [abs_add_le (u+v) e, abs_add_le u v]

theorem variance_to_soft_mass (m v c g : ℝ) (hg : 0 < g)
    (h : g*m ≤ v) (k : v ≤ c) : m ≤ c/g :=
  (le_div_iff₀ hg).mpr (by linarith)

end UnifiedTheory.Audit.WilsonCoulombBoxLaw

