import Mathlib.Tactic

/-! Local algebra of the area register, optical constraints and a shared spin-two cell.
Continuum convergence, the clock interaction and the boundary preparations are analyzed
separately in TENSOR_PACKET_SELF_GRAVITY.md. -/
namespace OpticalRegister

theorem area_step_inverse {A : Type*} [AddCommGroup A] (l r b : A) :
    l+r-(l+r-b) = b := by abel

theorem ground_density_ratio (f g a : ℝ) (hf : f ≠ 0) (ha : a ≠ 0)
    (h : f = a*g) : g^2/f^2 = 1/a^2 := by
  field_simp
  rw [h]
  ring

/-- Target normal coordinates at a point. X and Y are the u and v shear
velocities and M is their mixed covariant derivative. -/
theorem propagate_u (rho A B x₁ x₂ y₁ y₂ m₁ m₂ c : ℝ)
    (hc : 2*c = x₁*y₁+x₂*y₂)
    (h₁ : 2*rho*m₁ = -A*y₁-B*x₁) (h₂ : 2*rho*m₂ = -A*y₂-B*x₂) :
    2*A*c+B*(x₁^2+x₂^2)+2*rho*(x₁*m₁+x₂*m₂) = 0 := by
  linear_combination A*hc+x₁*h₁+x₂*h₂

theorem optical_boundary_constraint (r v w speed : ℝ) (hr : r ≠ 0) :
    2*(2*v^2+2*r*w)-(2*r*v)^2/r^2+r^2*speed = 4*r*w+r^2*speed := by
  field_simp
  ring

theorem residual_from_optical_spring (r w speed strength : ℝ) (hr : r ≠ 0)
    (h : 4*w = -strength*r*speed) :
    -2*w/r-speed/2 = (strength-1)*speed/2 := by
  field_simp
  linear_combination -h

theorem swap_second_moment (K : ℝ) :
    (1+K)/2*(1-K)^2+(1-K)/2*(-1-K)^2 = 1-K^2 := by ring

def spinQuartic (a b c d e z : ℂ) := a+b*z+c*z^2+d*z^3+e*z^4

theorem six_screen_compatibility (a b c d e : ℂ) :
    -(spinQuartic a b c d e 0) + 5 * spinQuartic a b c d e 1
      - 10 * spinQuartic a b c d e 2 + 10 * spinQuartic a b c d e 3
      - 5 * spinQuartic a b c d e 4 + spinQuartic a b c d e 5 = 0 := by
  dsimp [spinQuartic]
  ring

#print axioms area_step_inverse
#print axioms ground_density_ratio
#print axioms propagate_u
#print axioms optical_boundary_constraint
#print axioms residual_from_optical_spring
#print axioms swap_second_moment
#print axioms six_screen_compatibility
end OpticalRegister
