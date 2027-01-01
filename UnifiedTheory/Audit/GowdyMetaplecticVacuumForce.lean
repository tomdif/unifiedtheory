import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Differential consequences of the normalized Gaussian mode equation.
The Riccati equation and the mixed derivative data are explicit hypotheses.
The last theorem tests the scalar ambiguity on the Lie algebra of real quadratics. -/

set_option autoImplicit false

namespace UnifiedTheory.Audit.GowdyMetaplecticVacuumForce
open Set
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- For the wavefunction phase \(+d q^2/2\), its negative parameter
derivative averaged in the centered Gaussian position law is the canonical
connection. The real derivative of the amplitude carries no imaginary part. -/
theorem gaussian_phase_connection (v : ℝ≥0) (dₚ : ℝ) :
    (∫ q : ℝ, (-dₚ/2)*q^2 ∂gaussianReal 0 v) = -(v:ℝ)*dₚ/2 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero] at hv
  rw [integral_const_mul, hv]
  ring

/-- Differentiate the Riccati equation in a parameter on its open domain. -/
theorem riccati_parameter_derivative {S : Set ℝ} (hS : IsOpen S)
    {p : ℝ} (hp : p ∈ S) {energy shear timeShear omegaSq : ℝ → ℝ}
    {eₚ dₚ dₜₚ wₚ : ℝ}
    (equation : S.EqOn omegaSq (fun a => (energy a)^2 - timeShear a - (shear a)^2))
    (he : HasDerivAt energy eₚ p) (hd : HasDerivAt shear dₚ p)
    (hdt : HasDerivAt timeShear dₜₚ p) (hw : HasDerivAt omegaSq wₚ p) :
    wₚ = 2 * energy p * eₚ - dₜₚ - 2 * shear p * dₚ := by
  have ha := equation.deriv hS hp
  have hb : HasDerivAt (fun a => (energy a)^2 - timeShear a - (shear a)^2)
        (2 * energy p * eₚ - dₜₚ - 2 * shear p * dₚ) p := by
    convert ((he.pow 2).sub hdt).sub (hd.pow 2) using 1
    simp
  rw [hw.deriv, hb.deriv] at ha
  exact ha

/-- The time derivative of the normalized Gaussian connection supplies the
part of the parameter force omitted by differentiating the oscillator phase. -/
theorem force_from_connection {t σ d E eₚ dₚ mixed wₚ : ℝ}
    {variance parameterShear : ℝ → ℝ}
    (hvariance : variance t = σ) (hshear : parameterShear t = dₚ)
    (hs : HasDerivAt variance (2 * σ * d) t)
    (hm : HasDerivAt parameterShear mixed t)
    (hnorm : 2 * σ * E = 1)
    (hr : wₚ = 2 * E * eₚ - mixed - 2 * d * dₚ) :
    eₚ / 2 + deriv (fun u => -(variance u * parameterShear u)/2) t = σ * wₚ / 2 := by
  have hc := ((hs.mul hm).neg.div_const 2).deriv
  change deriv (fun u => -(variance u * parameterShear u)/2) t =
    -((2 * σ * d)*parameterShear t + variance t * mixed)/2 at hc
  rw [hc, hvariance, hshear, hr]
  linear_combination -(eₚ/2)*hnorm

/-- The sign of the force for a cyclic momentum coupled through the inverse-square mass. -/
theorem inverse_square_gaussian_force {t p k σ : ℝ} :
    σ * deriv (fun a : ℝ => k^2 + (1/4-a^2)/t^2) p / 2 = -p*σ/t^2 := by
  have h : HasDerivAt (fun a : ℝ => k^2 + (1/4-a^2)/t^2) ((-2*p)/t^2) p := by
    convert ((((hasDerivAt_id p).pow 2).const_sub (1/4)).div_const (t^2)).const_add (k^2)
      using 1
    simp
  rw [h.deriv]
  ring

/-- In a canonical real-width Gaussian gauge, the instantaneous energy differs
from half the phase rate by the temporal connection. -/
theorem energy_connection_split {σ E d dt w : ℝ} (hnorm : 2*σ*E = 1)
    (hr : w = E^2 - dt - d^2) :
    σ*(E^2+d^2+w)/2 = E/2 - σ*dt/2 := by
  rw [hr]
  linear_combination (E/2)*hnorm

/-- A real linear scalar shift of the coefficients of
\(a q^2/2+bq\pi+c\pi^2/2\) cannot vanish on every canonical Poisson bracket
unless all three coefficients of the shift vanish. -/
theorem no_scalar_character_of_quadratics {l m n : ℝ}
    (h : ∀ a b c A B C : ℝ,
      l*(2*(a*B-b*A)) + m*(a*C-c*A) + n*(2*(b*C-c*B)) = 0) :
    l=0 ∧ m=0 ∧ n=0 := by
  have h₁ := h 1 0 0 0 1 0
  have h₂ := h 1 0 0 0 0 1
  have h₃ := h 0 1 0 0 0 1
  norm_num at h₁ h₂ h₃
  exact ⟨by linarith, h₂, by linarith⟩

end UnifiedTheory.Audit.GowdyMetaplecticVacuumForce
