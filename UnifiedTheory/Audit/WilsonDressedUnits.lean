/-
Scalar normalization in WILSON_DRESSED_UNITS.
The subset identity, moment estimates and the magnetic lower bounds are inputs.
-/
import UnifiedTheory.Audit.WilsonEigenvalueBudget

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonDressedUnits

theorem subset_charge (B t T D x : ℝ) (hx : 0 ≤ x)
    (hb : B ≤ x*t) (hi : t ≤ T) (ht : T ≤ 1.080704*D) :
    B ≤ (1.080704*x)*D := by
  calc
    B ≤ x*t := hb
    _ ≤ x*(1.080704*D) := mul_le_mul_of_nonneg_left (hi.trans ht) hx
    _ = _ := by ring

theorem convert_charge (B D u a g : ℝ) (hu : 0 < u)
    (h : B ≤ a*D) (ha : 0 ≤ a) (hg : 0 < g)
    (hl : g*D ≤ u) : B/u ≤ a/g := by
  rw [div_le_div_iff₀ hu hg]
  calc
    B*g ≤ a*D*g := mul_le_mul_of_nonneg_right h hg.le
    _ = a*(g*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl ha

theorem normalize_together (B C D u a g L : ℝ)
    (hu : 0 < u) (hg : 0 < g) (hL : 0 < L) (hl : L ≤ u)
    (hc : 0 ≤ C) (hb : B ≤ a*D) (ha : 0 ≤ a)
    (hd : g*D ≤ u) :
    (B+C)/u ≤ (L*(a/g)+C)/L := by
  have h := convert_charge B D u a g hu hb ha hg hd
  have k : C/u ≤ C/L := by
    rw [div_le_div_iff₀ hu hL]
    exact mul_le_mul_of_nonneg_left hl hc
  rw [add_div, add_div, mul_div_cancel_left₀ _ hL.ne']
  exact add_le_add h k

theorem missing_factor (T t : ℝ) (ht : 1.729105 ≤ T)
    (h : T ≤ 1.0144^18*t) : 1.3367 < t := by
  linarith

theorem skew : (0.032674:ℝ)/0.967086 < 0.033787 ∧
     (0.032674:ℝ)/0.967086 > 0.033786 := by norm_num

theorem correction : (0.067926:ℝ)/0.967086 < 0.070238 ∧
    0.094164 < (1.67219:ℝ)*0.067926/0.967086 ∧
    (1.67219:ℝ)*0.067926/0.967086 < 0.117451 := by norm_num

end UnifiedTheory.Audit.WilsonDressedUnits

