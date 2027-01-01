import Mathlib.Tactic

namespace KFRetardedSourceExchange

/-- Mixed density/stress, longitudinal-current, and density terms in the
    constrained energy, in units of its transverse-tensor coupling. -/
def Matches (a u v h g : ℝ) : Prop :=
  a*(1+2*v) = 1 ∧ 1-g-2*a*v = 1/2 ∧ a^2*(1/2-h)-2*a*u = -1/2

theorem coefficients_forced (a u v h g : ℝ) (hm : Matches a u v h g) :
    a = 1/2+g ∧ 2*a*v = 1-a ∧ 2*a*u = a^2*(1/2-h)+1/2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hm
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem positive_wave_solution (a u v : ℝ) :
    Matches a u v 0 0 ↔ a = 1/2 ∧ u = 5/8 ∧ v = 1/2 := by
  constructor
  · intro hm
    obtain ⟨ha,hv,hu⟩ := coefficients_forced a u v 0 0 hm
    norm_num at ha
    subst a
    norm_num at hv hu ⊢
    exact ⟨hu,hv⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [Matches]

theorem angular_deficits (x : ℝ) (hm : x ≠ 1) (hp : x ≠ -1) :
    2/(1-x^2) - ((1+x)^4/(16*(1-x))+(1-x)^4/(16*(1+x))) = (15+5*x^2)/8 ∧
    2/(1-x^2) - ((1+x)^2/(4*(1-x))+(1-x)^2/(4*(1+x))) = 3/2 := by
  have h₁ : 1-x ≠ 0 := by intro h; apply hm; linarith
  have h₂ : 1+x ≠ 0 := by intro h; apply hp; linarith
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  constructor <;> field_simp [h₁,h₂] <;> ring

/-- Each possible placement of the strain leg in the column-stress
    vertex contributes its part of the same Yang--Mills numerator. -/
theorem three_wave_sum_and_ward_shift (x y z a b c t : ℂ) :
    let v := x*a+y*b+z*c
    (-2*x*a*v)+(-2*y*b*v)+(-2*z*c*v) = -2*v^2 ∧
    x*a+y*(b+t*z)+z*(c-t*y) = v := by
  dsimp
  constructor <;> ring

/-- The coefficient left after multiplying the canonical four-wave
    interaction by D^2 at a complex spatial root D = k dot k = 0.
    Conservation and the on-shell hard-wave momenta have already been
    inserted. The three lines are the normal kinetic, scalar/force,
    and momentum/propagator contributions. -/
theorem spatial_pole_density_improvement (w a b g h c : ℂ) :
    -w^2*a*b + w^2*((b+c*h)*a+(a+c*g)*b)/4
      + 2*w^2*(b*g+a*h) + w^2*a*b/2 - w^2*(b*g+a*h)
    = (1+c/4)*w^2*(b*g+a*h) := by ring

end KFRetardedSourceExchange

#print axioms KFRetardedSourceExchange.coefficients_forced
#print axioms KFRetardedSourceExchange.positive_wave_solution
#print axioms KFRetardedSourceExchange.angular_deficits
#print axioms KFRetardedSourceExchange.three_wave_sum_and_ward_shift
#print axioms KFRetardedSourceExchange.spatial_pole_density_improvement
