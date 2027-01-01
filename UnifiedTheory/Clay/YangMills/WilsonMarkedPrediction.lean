import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! Bounding observation on a retained mark by its actual heat
matrix element and a single unmarked endpoint defect. -/

namespace UnifiedTheory.Clay.YangMills.WilsonMarkedPrediction

open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a retained event, take Q to be its indicator multiplier on path L2
and P the conditional expectation given the record. Then PQx=QPx. -/
theorem marked_prediction (P Q : E →L[ℂ] E) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hQ : ∀ v, ‖Q v‖ ≤ ‖v‖) (x y : E) :
    ‖inner ℂ (P (Q x)) (P (Q y))‖ ≤ (inner ℂ (Q x) (Q y)).re + ‖x-y‖^2/2 := by
  have hc := norm_inner_le_norm (𝕜 := ℂ) (P (Q x)) (P (Q y))
  have hp := mul_le_mul (hP (Q x)) (hP (Q y)) (norm_nonneg _) (norm_nonneg _)
  have hdiff := hQ (x-y)
  rw [map_sub] at hdiff
  have hs := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
  have hpol := norm_sub_sq (𝕜 := ℂ) (Q x) (Q y)
  change ‖Q x-Q y‖^2 = ‖Q x‖^2 - 2*(inner ℂ (Q x) (Q y)).re + ‖Q y‖^2 at hpol
  apply hc.trans (hp.trans ?_)
  nlinarith only [hs,hpol,sq_nonneg (‖Q x‖-‖Q y‖)]

end UnifiedTheory.Clay.YangMills.WilsonMarkedPrediction
