import Mathlib.Tactic

/-! The two private quaternion links in a transported pair of imaginary
plaquettes enter through a rank-three partial isometry. Projecting away
one radial direction at either end leaves a squared Hilbert--Schmidt
norm of at least one. The Wilson conditional laws are analytic inputs
to the application of this real linear algebra lemma. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonTwoPlaquetteInnovation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def transverse (u x : ι → ℝ) (i : ι) : ℝ :=
  x i - u i * ∑ j, u j * x j

theorem transverse_energy (u x : ι → ℝ) (hu : ∑ i, (u i)^2 = 1) :
    ∑ i, (transverse u x i)^2 = ∑ i, (x i)^2 - (∑ i, u i * x i)^2 := by
  let c := ∑ i, u i * x i
  calc
    ∑ i, (transverse u x i)^2 =
        ∑ i, ((x i)^2 - (2*c)*(u i*x i) + c^2*(u i)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          change (x i-u i*c)^2 = _
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hu]
      change _ - (2*c)*c + c^2*1 = _ - c^2
      ring

private theorem transverse_commutes (M : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (j : κ) :
    (∑ i, u i * transverse v (M i) j) =
      transverse v (fun k => ∑ i, u i * M i k) j := by
  unfold transverse
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  calc
    ∑ i, u i * (v j * ∑ k, v k * M i k) =
        v j * ∑ i, ∑ k, v k * (u i * M i k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- A partial isometry of rank three satisfies all three energy hypotheses.
The proof charges at most one unit of squared norm to each radial direction. -/
theorem retained_pair_energy
    (M : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∑ i, (u i)^2 = 1) (hv : ∑ j, (v j)^2 = 1)
    (htrace : 3 ≤ ∑ i, ∑ j, (M i j)^2)
    (hMv : ∑ i, (∑ j, v j * M i j)^2 ≤ 1)
    (hMu : ∑ j, (∑ i, u i * M i j)^2 ≤ 1) :
    1 ≤ ∑ j, ∑ i, (transverse u (fun l => transverse v (M l) j) i)^2 := by
  simp_rw [transverse_energy _ _ hu, transverse_commutes M u v]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun j i => (transverse v (M i) j)^2)]
  simp_rw [transverse_energy _ _ hv]
  rw [Finset.sum_sub_distrib]
  nlinarith only [htrace, hMv, hMu, sq_nonneg (∑ j, v j * ∑ i, u i * M i j)]

/-- Componentwise errors in the matrix of heat moments control the
quadratic form of any complex signed space-time combination. -/
theorem heat_gram_error (A B : ι → ι → ℂ) (c : ι → ℂ) (δ : ℝ)
    (h : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    ‖∑ i, ∑ j, star (c i) * c j * (A i j - B i j)‖ ≤
      δ * (∑ i, ‖c i‖)^2 := by
  calc
    _ ≤ ∑ i, ‖∑ j, star (c i) * c j * (A i j - B i j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖star (c i) * c j * (A i j - B i j)‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖c i‖ * (‖c j‖ * δ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul, norm_star, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i j) (by positivity)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

end UnifiedTheory.Clay.YangMills.WilsonTwoPlaquetteInnovation
