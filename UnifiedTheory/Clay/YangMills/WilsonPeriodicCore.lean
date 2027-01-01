import Mathlib

/-! Two estimates used in the periodic Wilson box argument. The measure
in the Gram identity may be the restriction of slice Haar to the
small-action set. Real eigenvectors suffice for the real kernel. -/

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonPeriodicCore

/-- The antisymmetric squared difference integrates to the Gram
determinant, retaining the overlap lost when both vectors are restricted
to the small-action set. -/
theorem integrated_wedge {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (h w : X → ℝ)
    (hh : Integrable (fun x => h x ^ 2) μ)
    (hw : Integrable (fun x => w x ^ 2) μ)
    (hhw : Integrable (fun x => h x * w x) μ) :
    (∫ z : X × X, (h z.1 * w z.2 - w z.1 * h z.2)^2 ∂μ.prod μ) / 2 =
      (∫ x, h x ^ 2 ∂μ) * (∫ x, w x ^ 2 ∂μ) - (∫ x, h x * w x ∂μ)^2 := by
  let a (z : X × X) := h z.1 ^ 2 * w z.2 ^ 2
  let b (z : X × X) := w z.1 ^ 2 * h z.2 ^ 2
  let c (z : X × X) := (h z.1 * w z.1) * (h z.2 * w z.2)
  have ha : Integrable a (μ.prod μ) := hh.mul_prod hw
  have hb : Integrable b (μ.prod μ) := hw.mul_prod hh
  have hc : Integrable c (μ.prod μ) := hhw.mul_prod hhw
  have hab : Integrable (fun z => a z + b z) (μ.prod μ) := ha.add hb
  have heq (z : X × X) :
      (h z.1 * w z.2 - w z.1 * h z.2)^2 = a z + b z - 2 * c z := by
    dsimp [a,b,c]
    ring
  simp_rw [heq]
  rw [integral_sub hab (hc.const_mul 2), integral_add ha hb,
    integral_const_mul]
  have ia := integral_prod_mul (μ := μ) (ν := μ) (fun x => h x ^ 2) (fun x => w x ^ 2)
  have ib := integral_prod_mul (μ := μ) (ν := μ) (fun x => w x ^ 2) (fun x => h x ^ 2)
  have ic := integral_prod_mul (μ := μ) (ν := μ) (fun x => h x * w x) (fun x => h x * w x)
  dsimp only [a,b,c]
  rw [ia, ib, ic]
  ring

/-- Orthogonal imaginary winding vectors stay away from the imaginary
parts of any commuting quaternion pair, which share an axis. -/
theorem commuting_axis_error (t a b x y z : ℝ) (haxis : x^2 + y^2 + z^2 = 1) :
    t^2 ≤ (t-a*x)^2 + (a*y)^2 + (a*z)^2 +
             (b*x)^2 + (t-b*y)^2 + (b*z)^2 := by
  have hid :
      (t-a*x)^2 + (a*y)^2 + (a*z)^2 + (b*x)^2 + (t-b*y)^2 + (b*z)^2 =
      t^2 + (a-t*x)^2 + (b-t*y)^2 + (t*z)^2 := by
    linear_combination (a^2 + b^2 - t^2) * haxis
  rw [hid]
  nlinarith only [sq_nonneg (a-t*x), sq_nonneg (b-t*y), sq_nonneg (t*z)]

end UnifiedTheory.Clay.YangMills.WilsonPeriodicCore
