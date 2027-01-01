import Mathlib.Tactic

/-! Algebraic steps in the cut, virtual-triplet, and vacuum-overlap calculations.
The time sewing and the identification of a physical clock are model inputs. -/

namespace VacuumShearDynamics

theorem sector_trace_bound {n : ℕ} (p r d : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i) (hr : ∀ i, r i ≤ d i)
    (hn : ∑ i, p i = 1) : ∑ i, p i * (r i / d i) ≤ 1 := by
  rw [← hn]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (hp i) ((div_le_one (hd i)).mpr (hr i))

theorem exchange_ratio (u : ℝ) :
    4 * (6 + 14*u) = 8 + 28*u ↔ u = -(4/7) := by
  constructor <;> intro h <;> linarith

theorem disk_overlap_denominator (x y v w : ℝ) :
    1 - 2*(x*v+y*w) + (x^2+y^2)*(v^2+w^2) =
      (1-x^2-y^2)*(1-v^2-w^2) + (x-v)^2 + (y-w)^2 := by ring

/-- After subtracting the two-polarization wave equations, the two
derivatives of the proposed clock one-form agree. A=P_t, B=P_z,
C=Q_t, D=Q_z, e=exp(2P). E and F are the two normal accelerations. -/
theorem flux_integrability (t A B C D e U V E F S T : ℝ)
    (hP : t*E + A - t*U = t*e*(C^2-D^2))
    (hQ : t*F + C - t*V = -2*t*(A*C-B*D)) :
    t*(2*A*S + 2*B*U + 2*B*e*(C^2+D^2) + 2*e*(C*T+D*V)) =
      2*(A*B+e*C*D) +
      2*t*(E*B+A*S+2*A*e*C*D+e*(F*D+C*T)) := by
  linear_combination -2*B*hP - 2*e*D*hQ

/-- Independent Bianchi I Hamiltonian constraint from three directional
expansion rates in areal coordinates; l is the time derivative of lambda. -/
theorem homogeneous_einstein_constraint (t p l : ℝ) (ht : t ≠ 0) :
    ((t*l-1)/(4*t)) * ((1+p)/(2*t)+(1-p)/(2*t)) +
      ((1+p)/(2*t))*((1-p)/(2*t)) = (t*l-p^2)/(4*t^2) := by
  field_simp
  ring

theorem clock_scale_selection (t p c : ℝ) (ht : t ≠ 0) (hp : p ≠ 0) :
    ((c-1)*p^2)/(4*t^2) = 0 ↔ c = 1 := by
  constructor
  · intro h
    have hn := (div_eq_zero_iff.mp h).resolve_right (by positivity : 4*t^2 ≠ 0)
    rcases mul_eq_zero.mp hn with hc | hz
    · linarith
    · exact False.elim ((pow_ne_zero 2 hp) hz)
  · rintro rfl
    simp

/-- In an orthonormal frame of a positive base metric, the coefficient of
shear in the independent area equation is strictly positive if area varies. -/
theorem varying_area_shear_source {n : ℕ} (v : Fin n → ℝ) (i : Fin n)
    (hv : v i ≠ 0) : 0 < (∑ j, (v j)^2) / 2 := by
  have hh : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hi : 0 < (v i)^2 := sq_pos_of_ne_zero hv
  linarith

/-- With a null conjugate and areal time the two zero-stress constraints
return the lapse gradient. -/
theorem null_pair_clock (t ht hz energy flux : ℝ)
    (plus : 2*(ht+hz)+t*(energy+2*flux) = 0)
    (minus : 2*(ht-hz)+t*(energy-2*flux) = 0) :
    -2*ht = t*energy ∧ -2*hz = 2*t*flux := by
  constructor <;> linarith

#print axioms varying_area_shear_source
#print axioms null_pair_clock
#print axioms sector_trace_bound
#print axioms exchange_ratio
#print axioms disk_overlap_denominator
#print axioms flux_integrability
#print axioms homogeneous_einstein_constraint
#print axioms clock_scale_selection
end VacuumShearDynamics
