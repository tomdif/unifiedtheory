/-
Scalar comparison and the signed orbit Jensen inequality in WILSON_MK_WINDOW.md.
The gauge integrals, the sign disintegration and the interval enclosures are separate.
-/
import UnifiedTheory.Audit.WilsonAspectSeed
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonMkWindow

open Real

/-- Excess of the conditional signed score over the orbit deficit. -/
theorem excess {r z : ℝ} (h : -1 < r) (hz : 0 ≤ z) (y : ℝ) :
    2 * (y + r * z) / ((1 + z) * (1 + r)) - 2 * r / (1 + r) =
      2 * (y - r) / ((1 + z) * (1 + r)) := by
  have hp : 0 < 1 + r := by linarith
  field_simp
  ring

/-- Pair the possibly negative first coefficient with the second one. -/
theorem compensate {s t u v x y : ℝ} (hu : s - t ≤ u) (hv : t - s ≤ v)
    (hst : s ≤ t) (hx : 0 ≤ x) (hxy : x ≤ y) : 0 ≤ u * x + v * y := by
  have hy := hx.trans hxy
  nlinarith [mul_le_mul_of_nonneg_right hu hx, mul_le_mul_of_nonneg_right hv hy,
    mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hxy)]

def G (a r v : ℝ) := (exp v - r) / (1 + exp (a * v))

def slope (a r v : ℝ) :=
  (exp v + (1 - a) * exp v * exp (a * v) + a * r * exp (a * v)) /
    (1 + exp (a * v)) ^ 2

def curvature (a r x y : ℝ) :=
  (x * ((1 - y) + (1 - a) * (3 + a) * y + (1 - a) ^ 2 * y ^ 2) +
    r * a ^ 2 * y * (1 - y)) / (1 + y) ^ 3

theorem G_deriv (a r v : ℝ) : HasDerivAt (G a r) (slope a r v) v := by
  have hy := ((hasDerivAt_id' v).const_mul a).exp
  have h := ((hasDerivAt_exp v).sub_const r).div (hy.const_add 1)
    (show 1 + exp (a * v) ≠ 0 by positivity)
  unfold G slope
  convert h using 1
  field_simp
  ring

theorem slope_deriv (a r v : ℝ) :
    HasDerivAt (slope a r) (curvature a r (exp v) (exp (a * v))) v := by
  have hx := hasDerivAt_exp v
  have hy := ((hasDerivAt_id' v).const_mul a).exp
  have hn := (hx.add ((hx.const_mul (1-a)).mul hy)).add (hy.const_mul (a * r))
  have h := hn.div ((hy.const_add 1).pow 2)
    (show (1 + exp (a * v)) ^ 2 ≠ 0 by positivity)
  unfold slope curvature
  convert h using 1
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

theorem G_convex {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hr : 0 ≤ r) :
    ConvexOn ℝ (Set.Iic 0) (G a r) := by
  have h : deriv (G a r) = slope a r := funext fun v => (G_deriv a r v).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Iic (0 : ℝ))
  · exact fun v _ => (G_deriv a r v).differentiableAt.differentiableWithinAt
  · rw [h]
    exact fun v _ => (slope_deriv a r v).differentiableAt.differentiableWithinAt
  · intro v hv
    change 0 ≤ deriv (deriv (G a r)) v
    rw [h, (slope_deriv a r v).deriv]
    have hy : 0 ≤ 1 - exp (a * v) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha hv))
    have ht : 0 ≤ 1 - a := sub_nonneg.mpr hb
    unfold curvature
    positivity

/-- Weighted form. For the orbit application v i = m log tᵢ, with weights 1/m. -/
theorem orbit_jensen {ι : Type*} {s : Finset ι} {w v : ι → ℝ} {a r : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (hr : 0 < r) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hone : ∑ i ∈ s, w i = 1) (hv : ∀ i ∈ s, v i ≤ 0)
    (hmean : ∑ i ∈ s, w i * v i = log r) :
    0 ≤ ∑ i ∈ s, w i * ((exp (v i) - r) / (1 + exp (a * v i))) := by
  have h := (G_convex ha hb hr.le).map_sum_le (p := v) hw hone hv
  simpa only [smul_eq_mul, hmean, G, exp_log hr, sub_self, zero_div] using h

theorem window_budget {δ coarse cost : ℝ}
    (hd : δ ≤ (1028 / 10000) * (cost + coarse))
    (hc : coarse ≤ 12 / 1000) (hb : cost ≤ 600 / 1000) :
    δ ≤ 629136 / 10000000 := by linarith

end UnifiedTheory.Audit.WilsonMkWindow
