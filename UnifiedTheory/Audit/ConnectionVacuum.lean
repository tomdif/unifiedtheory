import Mathlib.Tactic

/-! Finite algebra behind the oscillator, link-momentum, spatial-flux and
three-state calculations in §§51–55 of TENSOR_PACKET_SELF_GRAVITY.md. -/

namespace ConnectionVacuum

theorem color_casimir_bound (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem link_wavepacket_energy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p f : V) :
    ‖p‖^2 + ‖p+f‖^2 = (‖2 • p+f‖^2 + ‖f‖^2)/2 := by
  have h := parallelogram_law_with_norm ℝ (p+f) p
  rw [add_sub_cancel_left, show p+f+p = 2 • p+f by abel] at h
  nlinarith only [h]

/-- E is the invertible triad acting on the left of the pair register.
The linear map c collects the antisymmetric part and the trace. -/
theorem nonzero_flux_vacuum_iff {V W Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] (E : V ≃ₗ[ℂ] W)
    (c : V →ₗ[ℂ] Z) (B : W) (d : Z) :
    (∃ (s : ℂ) (v : V), (s ≠ 0 ∨ v ≠ 0) ∧ E v = s • B ∧ c v = s • d) ↔
    c (E.symm B) = d := by
  constructor
  · rintro ⟨s,v,h,he,hc⟩
    have hv : v = s • E.symm B := E.injective (by simpa using he)
    have hs : s ≠ 0 := by
      rintro rfl
      simp_all
    rw [hv, map_smul] at hc
    exact (smul_right_injective Z hs) hc
  · intro h
    exact ⟨1, E.symm B, Or.inl one_ne_zero, by simp, by simpa using h⟩

theorem anisotropic_scale_rate (x y z V : ℝ) (h : V*(x+y+z)=1) :
    V*x^2 - V*(x^2+y^2+z^2)/2+(x+y+z)/2-x = V*y*z := by
  linear_combination (x-y-z)/2 * h

theorem real_three_state_weights (x y z : ℝ) (h : x+y+z=0)
    (norm : x^2+y^2+z^2=1) :
    (1-2*x^2)+(1-2*y^2)+(1-2*z^2)=1 ∧
    (1-2*x^2)^2+(1-2*y^2)^2+(1-2*z^2)^2=1 := by
  have hz : z = -(x+y) := by linarith
  rw [hz] at norm ⊢
  constructor
  · nlinarith
  · linear_combination (2*(x^2+y^2+(x+y)^2)-2)*norm

end ConnectionVacuum
