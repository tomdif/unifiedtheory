import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Group

/-! Haar convolution of central noise on the four incidences of an oriented plaquette. -/

open MeasureTheory

namespace WilsonFlatFrame

variable {G : Type*} [Group G]

/-- The source and target carry face-local frames. The link has traversal orientation. -/
def port (k : G → ℝ) (q a b : G) : ℝ := k ((a * q)⁻¹ * b)

def Central (k : G → ℝ) : Prop := ∀ r x, k (r * x * r⁻¹) = k x

theorem reverse_port {k : G → ℝ} (hc : Central k) (hs : ∀ x, k x⁻¹ = k x)
    (q a b : G) : port k q⁻¹ b a = port k q a b := by
  unfold port
  have h : (b * q⁻¹)⁻¹ * a = q * (((a * q)⁻¹ * b)⁻¹) * q⁻¹ := by group
  rw [h, hc, hs]

variable [MeasurableSpace G] [MeasurableMul G]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

noncomputable def convolution (k l : G → ℝ) (y : G) : ℝ :=
  ∫ x, k x * l (x⁻¹ * y) ∂μ

theorem integrate_middle_frame {k : G → ℝ} (hc : Central k) (l : G → ℝ)
    (q r a c : G) :
    (∫ b, port k q a b * port l r b c ∂μ) =
      port (convolution μ k l) (q * r) a c := by
  let f := fun b => port k q a b * port l r b c
  change (∫ b, f b ∂μ) = _
  calc
    _ = ∫ x, f ((a * q * r) * x * r⁻¹) ∂μ := by
      calc
        _ = ∫ y, f (y * r⁻¹) ∂μ := (integral_mul_right_eq_self f r⁻¹).symm
        _ = _ := (integral_mul_left_eq_self (fun y => f (y * r⁻¹)) (a * q * r)).symm
    _ = _ := by
      unfold port convolution
      apply integral_congr_ae
      filter_upwards with x
      dsimp [f, port]
      have h₁ : (a * q)⁻¹ * (a * q * r * x * r⁻¹) = r * x * r⁻¹ := by group
      have h₂ : (a * q * r * x * r⁻¹ * r)⁻¹ * c = x⁻¹ * ((a * (q * r))⁻¹ * c) := by group
      rw [h₁, h₂, hc]

/-- Integrating four independent frames recovers the fourfold convolution at the
inverse oriented holonomy. An inversion-symmetric face weight gives the same
value at the forward holonomy. -/
theorem four_frame_plaquette [IsProbabilityMeasure μ] {k : G → ℝ} (hc : Central k)
    (q₁ q₂ q₃ q₄ : G) :
    (∫ a, (∫ b, port k q₁ a b *
      (∫ c, port k q₂ b c *
        (∫ d, port k q₃ c d * port k q₄ d a ∂μ) ∂μ) ∂μ) ∂μ) =
      convolution μ k (convolution μ k (convolution μ k k)) (q₁ * (q₂ * (q₃ * q₄)))⁻¹ := by
  simp_rw [integrate_middle_frame μ hc]
  change (∫ a, convolution μ k (convolution μ k (convolution μ k k))
      ((a * (q₁ * (q₂ * (q₃ * q₄))))⁻¹ * a) ∂μ) = _
  simp

end WilsonFlatFrame
