import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two power inequalities for enlarging a clock by between one ninth
and one eighth. The first retains the long reading in a transverse move.
The second accounts for the off-diagonal sum in the new purity. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

variable {a b U c r : ℝ}

theorem pace_square (ha : 0 ≤ a) (hU : 0 < U) (hu : a ≤ U)
    (he : c ≤ 1/2) (hp : c^4 ≤ U) (hb : a ≤ b^8) :
    a * (1-b^2) ≤ (1-c)*U := by
  have hx : c*a ≤ U*b^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity : 0 ≤ U*b^2)
    rw [mul_pow, mul_pow, ← pow_mul]
    calc
      c^4 * a^4 = c^4 * a^3 * a := by ring
      _ ≤ U * U^3 * b^8 := mul_le_mul
        (mul_le_mul hp (pow_le_pow_left₀ ha hu 3) (by positivity) hU.le)
        hb ha (by positivity)
      _ = _ := by ring
  have hm : 0 ≤ U-c*(U+a) := by
    have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ U+a by positivity)
    linarith only [ht,hu]
  apply le_of_mul_le_mul_left _ hU
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hm,mul_le_mul_of_nonneg_left hx ha]

theorem pace_linear (ha : 0 ≤ a) (hU : 0 < U) (hu : a ≤ U)
    (hr : 0 < r) (hp : U ≤ r^9) (hb : 0 ≤ b) (he : b^9 ≤ a) :
    b ≤ r ∧ r*(U-a) ≤ 9*U*(r-b) := by
  have h : b ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) hr.le (he.trans (hu.trans hp))
  have hd : (b/r)^9 ≤ a/U := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hU]
    exact mul_le_mul he hp hU.le ha
  have hz := one_add_mul_le_pow (show -2 ≤ b/r-1 by
    linarith [div_nonneg hb hr.le]) 9
  rw [show 1+(b/r-1)=b/r by ring] at hz
  have hm := hz.trans hd
  push_cast at hm
  field_simp at hm
  exact ⟨h,by linarith only [hm]⟩

theorem pace_pair (ha : 0 ≤ a) (hU : 0 < U) (hu : a ≤ U)
    (hr : 0 < r) (hp : U ≤ r^9) (hb : 0 ≤ b) (he : b^9 ≤ a) (hs : 10*U*r ≤ 2)
    {W : ℝ} (hw : W ≤ r*U) :
    2*(a*b) + (a*b)*W - (a*b)^2 ≤ 2*r*a := by
  obtain ⟨h,hx⟩ := pace_linear ha hU hu hr hp hb he
  have hg : b*(r*U-a*b) ≤ 2*(r-b) := by
    have ht : r*U-a*b ≤ 10*U*(r-b) := by
      linarith only [hx,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]
    have hl := mul_le_mul_of_nonneg_left ht hb
    have hk := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)
    have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg hU.le (sub_nonneg.mpr h))
    linarith only [hl,hk,h₁]
  linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hg ha]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
