/-
The scalar choice of a rotation for a pair of SU(2) Wilson links.
The geometric estimate on the pair's score and the probability bound
for the Wilson bridge are analytical arguments in the accompanying note.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonTwoLinkStapleRegret

/-- A single admissible cosine displacement works for every staple size
in the interval. The gain includes the worst possible axial loss of five
times that displacement. -/
theorem exists_rotation_with_uniform_gain (u : ℝ) (hu : 0 ≤ u)
    (hsmall : u < 1 / 6) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ u →
        (1 - 6 * u) ^ 2 / (10 * (1 - u)) ≤
          -5 * t + Real.sqrt (h ^ 2 + 2 * (1 - h) * t) - h := by
  let g := (1 - 6 * u) / 5
  let t := g * (2 * u + g) / (2 * (1 - u))
  have hden : 0 < 1 - u := by linarith
  have hg : 0 ≤ g := by dsimp [g]; linarith
  have hgub : g ≤ 1 / 5 := by dsimp [g]; linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htu : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 - u))).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hgub) (by linarith : 0 ≤ 2 * u + g)]
  refine ⟨t, ht, htu, ?_⟩
  intro h hh hlu
  have hidentity : 2 * (1 - u) * t = g * (2 * u + g) := by
    dsimp [t]
    field_simp [ne_of_gt hden]
  have hsq : (h + g) ^ 2 ≤ h ^ 2 + 2 * (1 - h) * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlu) hg,
      mul_nonneg (sub_nonneg.mpr hlu) ht]
  have hroot : h + g ≤ Real.sqrt (h ^ 2 + 2 * (1 - h) * t) := by
    calc
      h + g = Real.sqrt ((h + g) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  have hgain : (1 - 6 * u) ^ 2 / (10 * (1 - u)) = g - 5 * t := by
    dsimp [g, t]
    field_simp [ne_of_gt hden]
    ring
  linarith

end UnifiedTheory.Clay.YangMills.WilsonTwoLinkStapleRegret
