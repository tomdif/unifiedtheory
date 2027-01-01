import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Exact finite-link identity for the Wilson commutator tested on a
spatial cut in CurvatureFrameStatisticsOnTheWilsonLowEnergyBand.txt. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonPlaquetteCommutatorPrice

/-- Squared area of the parallelogram spanned by two imaginary parts. -/
def imagAreaSq (p q : Quaternion ℝ) : ℝ :=
  (p.imJ * q.imK - p.imK * q.imJ)^2 +
  (p.imK * q.imI - p.imI * q.imK)^2 +
  (p.imI * q.imJ - p.imJ * q.imI)^2

theorem real_commutator_of_unit (p q : Quaternion ℝ)
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    1 - (p * q * star p * star q).re = 2 * imagAreaSq p q := by
  calc
    _ = Quaternion.normSq p * Quaternion.normSq q -
        (p * q * star p * star q).re := by rw [hp, hq, one_mul]
    _ = _ := by
      simp only [imagAreaSq, Quaternion.normSq_def', Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
      ring

end UnifiedTheory.Clay.YangMills.WilsonPlaquetteCommutatorPrice
