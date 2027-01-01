import Mathlib.Tactic

/-! Coefficient identities for the weak-field tensor model. The Fourier
triangle interpolation and the finite-spin spectral calculation are separate
checks. Here the trace, normal kinetic energy and spatial stress can be
varied independently. -/

namespace KFTensorConstraintExchange

-- For a transverse hard polarization in its propagation frame, e² is a
-- scalar times the projector onto the transverse two-plane.
theorem hardPolarization (a b : ℝ) :
    a * b + b * (-a) = 0 ∧ a^2 + b^2 = b^2 + (-a)^2 := by
  constructor <;> ring

def softVertex (b trH hnn energy : ℝ) : ℝ :=
  (2 * (trH - hnn) + hnn + b * trH) * energy

theorem universalSoftVertex (trH hnn energy : ℝ) :
    softVertex (-2) trH hnn energy = -hnn * energy := by
  unfold softVertex
  ring

theorem traceCouplingForced (b : ℝ)
    (h : ∀ t n : ℝ, softVertex b t n 1 = -n) : b = -2 := by
  have h₁ := h 1 0
  norm_num [softVertex] at h₁
  linarith

-- k²/λ² times the one-source normal energy; jT2 denotes the squared
-- transverse current. Conservation sets jL = uρ and TLL = u²ρ.
noncomputable def normalEnergy (A B ρ τ jT2 u : ℝ) : ℝ :=
  (ρ^2 / 2 - A * ρ^2) / 2 +
  (2 * jT2 + (1-B) * (u*ρ)^2) / 2 - ρ * (τ - u^2*ρ) / 2

noncomputable def einsteinNormalEnergy (ρ τ jT2 u : ℝ) : ℝ :=
  -ρ^2 / 4 - ρ*τ / 2 + jT2 + 3*(u*ρ)^2 / 4

theorem normalExchange (ρ τ jT2 u : ℝ) :
    normalEnergy 1 (1/2) ρ τ jT2 u = einsteinNormalEnergy ρ τ jT2 u := by
  unfold normalEnergy einsteinNormalEnergy
  ring

theorem signedCoefficientsForced (A B : ℝ)
    (h : ∀ ρ τ jT2 u : ℝ,
      normalEnergy A B ρ τ jT2 u = einsteinNormalEnergy ρ τ jT2 u) :
    A = 1 ∧ B = 1/2 := by
  have h₀ := h 1 0 0 0
  have h₁ := h 1 0 0 1
  norm_num [normalEnergy, einsteinNormalEnergy] at h₀ h₁
  constructor <;> linarith

theorem crossedRayResidue (c : ℝ) :
    (c^2-1/2) + (3/2-2*c) = (1-c)^2 := by ring

end KFTensorConstraintExchange
