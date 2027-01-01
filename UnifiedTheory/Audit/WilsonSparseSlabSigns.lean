/-
  Finite deductions for WILSON_SPARSE_SLAB_SIGNS.md.
  The probability laws, geometric decompositions and limits are inputs.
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
namespace UnifiedTheory.Audit.WilsonSparseSlabSigns
open Real Finset

theorem bridge_second {a b z w : ℝ} (ha : 0 < a) (hz : 0 < z) (hw : 0 < w) :
    (a^2/z)*((z/w)*(b/a))^2 = z*b^2/w^2 := by
  field_simp

theorem slab_exponents (N h : ℝ) : 2*h+(N/2-4*h)+2*h=N/2 := by ring

theorem short_kernel {N h : ℝ} (h0 : h ≤ N/32) :
    3*N/4 ≤ 2*(N/2-4*h) := by linarith

theorem moment_product {r x y u v : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    r/(x*y) = r/(u*v)*(u/x)*(v/y) := by
  field_simp

theorem envelope_sum {ι : Type} (s : Finset ι) (k f : ι → ℝ) (u : ℝ)
    (hu : 0 < u) (h : ∑ i ∈ s, k i*f i = u) :
    ∑ i ∈ s, (k i*f i)/u = 1 := by
  simp only [div_eq_mul_inv, ← sum_mul, h, mul_inv_cancel₀ hu.ne']

theorem product_marginal_error {a b c : ℝ} (hab : a ≤ b+c)
    (hbc : b ≤ 2*c) : a ≤ 3*c := by linarith

theorem likelihood_split {x y s z a c : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : 0 < a) (hc : 0 < c) (hy : 0 < y) :
    (x*y/z)^2/(x*a/s*(y*c/s)) = x*y*s^2/(z^2*a*c) := by
  by_cases hx : x = 0
  · simp [hx]
  field_simp

theorem event_comparison {A B v f W : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hv : 0 ≤ v) (h : f^2 ≤ A*v) (hg : W^2 ≤ f^2*B)
    (hc : B ≤ A) : W^2 ≤ A^2*v := by
  linarith only [hg, mul_le_mul_of_nonneg_right h hb,
    mul_le_mul_of_nonneg_left hc (mul_nonneg ha hv)]

theorem distinct_slot_order (x : ℝ) :
    x*(x-1)+x = x^2 := by ring

theorem expected_count {a b : ℝ} (hb : 0 ≤ b)
    (h : b ≤ a) : b+b^2 ≤ a+a^2 := by nlinarith

theorem tail_count (v q b : ℝ) : v*q^6/b^2 = v*q^4*q^2/b^2 := by ring

theorem scale_exact {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    let V := u^6
    let b := s^6
    let j := u^5*s
    let K := V*(j/V)^4
    let R2 := u^2*b
    K = u^2*s^4 ∧ V*(j/V)^6/b^2 = 1/b ∧
      R2*K^2/(b^3*V)=1/s^4 ∧ s*K/R2=1/s := by
  dsimp
  repeat' apply And.intro
  all_goals field_simp

theorem scale_sharp {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    let V := u^6
    let b := s^3
    let j := u^5*s
    let K := V*(j/V)^4
    let R2 := u^2
    V*(j/V)^6/b^2=1 ∧ R2*K^2/(b^3*V)=1/s ∧ s*K/(b^2*R2)=1/s := by
  dsimp
  repeat' apply And.intro
  all_goals field_simp

theorem coverage_count {a b total : ℝ} (ha : a ≤ total/4)
    (hb : b ≤ total/4) : total/2 ≤ total-a-b := by linarith

theorem skip_prefix {x y z : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y)
    (hz : y ≤ 1) (he : 1-x ≤ z) :
    0 ≤ (1-x*y)-(1-y) ∧ (1-x*y)-(1-y) ≤ z := by
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hx) hy]
  · linarith only [he,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)]

theorem loss_threshold : (1-0.04082:ℝ)^2*(1+0.08698)>1 := by norm_num

end UnifiedTheory.Audit.WilsonSparseSlabSigns
