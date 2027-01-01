import Mathlib.Tactic

/-! Algebraic identities used in the spatial spin-vacuum construction. -/
namespace SpatialVacuumClock

/-- With the row-wise cofactor convention this is its invertible
linearization expressed in a coframe. -/
theorem inverse_cofactor_variation (w : Matrix (Fin 3) (Fin 3) ℝ) :
    let u := ((w.trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - w.transpose
    (u.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - u.transpose = w := by
  dsimp only
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_transpose,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_transpose]
  norm_num
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Frozen symbol on the constraint surface, including a cosmological term. -/
theorem measured_acceleration_on_shell (w : Matrix (Fin 3) (Fin 3) ℝ) (Λ : ℝ)
    (hr : w.trace = -Λ) (hs : w.transpose = w) :
    (w.trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - w.transpose +
      (Λ / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = -w := by
  rw [hr, hs]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
             smul_eq_mul]
  ring

theorem retarded_rod_acceleration (l r s : ℝ)
    (hc : 2*s + ((r-l)^2+(r+l)^2)/4 = 0) :
    s+3*(r-l)^2/8-(r+l)^2/8 = -l*r := by
  linear_combination hc/2

theorem retarded_screen_components (l r s : ℝ)
    (hc : 2*s + ((r-l)^2+(r+l)^2)/4 = 0) :
    -s+(r-l)^2/4-(r+l)^2/2 = -3*l*r/2 ∧
    -3*s-3*(r-l)^2/4 = 3*l*r/2 := by
  constructor
  · linear_combination -hc/2
  · linear_combination -3*hc/2

/-- A deterministic readout can have a conditional signal at the final
time. Four independently analyzed product amplitudes cancel it here. -/
theorem product_transmission_minor {K : Type*} [CommRing K] (a b c d s : K) :
    (a*c*s)*(b*d*s)-(a*d*s)*(b*c*s)=0 := by ring

end SpatialVacuumClock
