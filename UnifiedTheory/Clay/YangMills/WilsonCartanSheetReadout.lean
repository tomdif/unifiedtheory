import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two spectator plaquette axes read the real part of the complex square
in the fixed plane of a Cartan transport. Its second moment stays positive
when the plane carries at least half the spin length and its angular
distribution has the indicated fourth-moment symmetry. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonCartanSheetReadout

open MeasureTheory
open scoped Quaternion

private def axisJ : ℍ := ⟨0, 0, 1, 0⟩
private def axisK : ℍ := ⟨0, 0, 0, 1⟩

/-- The two diagonal adjoint readings cancel all components outside the
fixed plane, including for a nonunit average of quaternions. -/
theorem two_reference_readout (q : ℍ) :
    ((q * axisJ * star q).imJ + (q * axisK * star q).imK) / 2 =
      q.re ^ 2 - q.imI ^ 2 := by
  simp [axisJ, axisK, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- Both orientations of the electric center give the same readout. -/
theorem center_even (q : ℍ) :
    (-q).re ^ 2 - (-q).imI ^ 2 = q.re ^ 2 - q.imI ^ 2 := by simp

/-- A rotation of the complex square trades its real and imaginary parts.
Equality of their second moments and the lower plane weight suffice. -/
theorem readout_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x y : Ω → ℝ)
    (hlen : Integrable (fun u => x u ^ 2 + y u ^ 2) μ)
    (hre : Integrable (fun u => (x u ^ 2 - y u ^ 2) ^ 2) μ)
    (him : Integrable (fun u => (2 * x u * y u) ^ 2) μ)
    (hplane : 1 / 2 ≤ ∫ u, (x u ^ 2 + y u ^ 2) ∂μ)
    (hsym : (∫ u, (x u ^ 2 - y u ^ 2) ^ 2 ∂μ) =
      ∫ u, (2 * x u * y u) ^ 2 ∂μ) :
    1 / 8 ≤ ∫ u, (x u ^ 2 - y u ^ 2) ^ 2 ∂μ := by
  have h := integral_mono (hlen.sub (integrable_const (1 / 4 : ℝ)))
    (hre.add him) (fun u => by
      change x u ^ 2 + y u ^ 2 - 1 / 4 ≤
        (x u ^ 2 - y u ^ 2) ^ 2 + (2 * x u * y u) ^ 2
      nlinarith only [sq_nonneg (x u ^ 2 + y u ^ 2 - 1 / 2)])
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub hlen (integrable_const _), integral_add hre him] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

end UnifiedTheory.Clay.YangMills.WilsonCartanSheetReadout
