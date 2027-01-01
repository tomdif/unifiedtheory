import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A flat metric at which the log-transverse spatial gauge symbol has
negative determinant. Continuity from the identity is used in the companion
derivation to identify loss of ellipticity along the flat family. -/
namespace KFTensorGaugeSymbol

noncomputable section

def wave : Fin 3 → ℝ := ![1, 1/16, 1/256]
def inverseMetric : Fin 3 → ℝ := ![1/32768, 1, 32768]

/-- Divided differences of the logarithm for eigenvalues (2^15,1,2^-15). -/
def weights (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/32768, 15*x/32767, 30*x/(32768-1/32768);
     15*x/32767, 1, 15*x/(1-1/32768);
     30*x/(32768-1/32768), 15*x/(1-1/32768), 32768]

def symbol (x : ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then ∑ a : Fin 3, weights x i a * (wave a)^2 else 0) +
  wave i * wave j * (weights x i j - 2/3 * inverseMetric j)

theorem determinant (x : ℝ) : Matrix.det (symbol x) =
    5*x*(2899102924800*x^2 - 16681534095426863985*x + 9277483930334856712) /
    9670816261107224439422976 := by
  simp [Matrix.det_fin_three, symbol, weights, wave, inverseMetric, Fin.sum_univ_three]
  ring

theorem negativeAtFlatShear : Matrix.det (symbol (Real.log 2)) < 0 := by
  rw [determinant]
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  have hs : (Real.log 2)^2 < 1 := by
    nlinarith [mul_pos (show 0 < 1 - Real.log 2 by linarith) (show 0 < 1 + Real.log 2 by linarith)]
  have hn : 2899102924800*(Real.log 2)^2 - 16681534095426863985*Real.log 2 + 9277483930334856712 < 0 := by
    linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hn) (by norm_num)

end
end KFTensorGaugeSymbol
