/-
  Algebraic steps for WILSON_PLAQUETTE_SOURCE_ENTROPY.md.
  The Wilson integrals and analytic estimates remain separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonPlaquetteSourceEntropy
open Real Finset

theorem coset_volume (x : ℝ) :
    (x/2)*(2*x)*x*x = x^4 := by ring

theorem diagonal_coordinates (j r b : ℤ) :
    j*b+(j+2*r)*b = 2*((j+r)*b) ∧ j*b-(j+2*r)*b=2*(-r*b) := by
  constructor <;> ring

theorem sign_alternation (j r : ℤ) :
    (-1:ℤ)^(j+r+1).toNat = -(-1:ℤ)^(j+r).toNat ∨ j+r<0 := by
  by_cases h : 0 ≤ j+r
  · left
    rw [show (j+r+1).toNat=(j+r).toNat+1 by omega, pow_succ]
    ring
  · exact Or.inr (lt_of_not_ge h)

theorem telescoped_source (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, (f i-f (i+1))=f 0-f n := by
  rw [sum_range_sub']

theorem separate_scalar (x s m w : ℝ) (h : m=6*w) :
    x-w=(s-m)/6+(6*x-s)/6 := by linarith

theorem large_source {t e : ℝ} (he : 0 < e) (ht : e/6 ≤ |t|) :
    2*|t| ≤ (12/e)*t^2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  have h := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  nlinarith only [h, sq_abs t]

theorem entropy_array {p d h c : ℝ} (hc : 0 < c)
    (hm : p/(2*c) ≤ d+h+c*(1/(2*c))^2*p) :
    p ≤ 4*c*(d+h) := by
  field_simp at hm ⊢
  linarith

theorem rectangular_cost {p d h c : ℝ} (hm : p ≤ h+(d+c*(2:ℝ)^2)/2) :
    p ≤ h+d/2+2*c := by linarith

theorem signed_row {x y a b : ℝ} (h : x-y = -a)
    (ha : 0 ≤ a) (hb : y ≤ b) : x ≤ b := by linarith

theorem contact_bound {x y r z : ℝ} (h : x ≤ y+z)
    (hr : 1 ≤ r) (hk : 0 ≤ y) (hz : z ≤ r*(1-y)) :
    x ≤ r := by
  linarith only [h,hz, mul_le_mul_of_nonneg_right hr hk]

theorem shifted_moment {n a b : ℝ} (hn : 0 < n)
    (h : a ≤ n*b) : a/n^2 ≤ b/n := by
  field_simp
  linarith

theorem line_budget {n r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) (h : r ≤ n) :
    (n^3*(n/r)+n^2)/n^4 ≤ 2/r := by
  have hp : 0 < n := by linarith
  field_simp
  nlinarith

theorem line_difference (x y z : ℝ) :
    (x-z)^2 ≤ 2*(x-y)^2+2*(y-z)^2 := by
  linarith only [sq_nonneg (x-2*y+z)]

theorem length_split (t s l : ℝ) :
    (s-2*l)/2 + (2*t-s)/2=t-l := by ring

theorem length_margin {t s l : ℝ} (hl : l ≤ t/2)
    (hs : t ≤ s) (hu : 2*s ≤ 3*t) :
    0 ≤ s-2*l ∧ t/2 ≤ 2*t-s := by constructor <;> linarith

theorem bridge_square {u v w : ℝ} (h : u^2 ≤ v*w) (hv : 0 ≤ v)
    (hw : 0 ≤ w) : 2*u ≤ v+w := by
  nlinarith only [h,sq_nonneg (v-w),hv,hw]

theorem pressure_comparison {s t a b x k : ℝ}
    (he : s ≤ a) (h0 : b ≤ t+k) (hm : a-b-x ≤ 0) :
    s-t ≤ x+k := by linarith

theorem transfer_cost {p q a b c : ℝ}
    (h : p ≤ a+q/2) (k : q ≤ b+4*c) :
    p ≤ a+b/2+2*c := by linarith

end UnifiedTheory.Audit.WilsonPlaquetteSourceEntropy
