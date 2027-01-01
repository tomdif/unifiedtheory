import Mathlib

namespace UnifiedTheory.FlatVacuumLapse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A zero of a positive semidefinite symmetric quadratic form annihilates its bilinear form. -/
theorem hessian_null_covector (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (v : E) (hv : B v v = 0) (w : E) : B v w = 0 := by
  by_contra hn
  let t : ℝ := -(B w w + 1) / (2 * B v w)
  have ht : t * (2 * B v w) = -(B w w + 1) := by
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have hx := hp (t • v + w)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hv, mul_zero, zero_add] at hx
  rw [← hs v w] at hx
  nlinarith [ht]

/-- In flat stationary canonical evolution an isotropic anchor cannot have a nonzero
image under a positive lapse Hessian. The symplectic pairing is in its first slot. -/
theorem isotropic_anchor_stationary (omega B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (nondeg : ∀ y : E, (∀ w, omega y w = 0) → y = 0)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (L : E →ₗ[ℝ] E) (flow : ∀ x w, omega (L x) w = B x w)
    (v u : E) (normalBracket : L v = u) (firstClass : omega u v = 0) :
    u = 0 := by
  have hv : B v v = 0 := by rw [← flow, normalBracket, firstClass]
  apply nondeg
  intro w
  rw [← normalBracket, flow]
  exact hessian_null_covector B hs hp v hv w

#print axioms isotropic_anchor_stationary

end UnifiedTheory.FlatVacuumLapse
