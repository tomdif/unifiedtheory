import Mathlib

/-! Algebra used in the angular Lorentz average and in the leading
spatial momentum dependence of the strong-coupling Wilson face band. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSpatialHeatComparison

/-- The elementary endpoint calculation for the angular average
of (A - B z)⁻³ over z in [-1,1]. -/
theorem angular_primitive (A B : ℝ) (hB : B ≠ 0)
    (hm : A - B ≠ 0) (hp : A + B ≠ 0) :
    (1 / (A-B)^2 - 1 / (A+B)^2) / (4*B) =
      A / ((A-B)*(A+B))^2 := by
  field_simp
  ring

/-- On two equal invariant-mass shells the factor A² - B² simplifies. -/
theorem shell_denominator (E E' M p k : ℝ)
    (hin : E^2 = M^2 + k^2) (hout : E'^2 = M^2 + p^2) :
    (E*E')^2 - (k*p)^2 = M^2 * (E^2 + p^2) := by
  calc
    _ = E^2 * E'^2 - k^2 * p^2 := by ring
    _ = M^2 * (E^2 + p^2) := by rw [hout, hin]; ring

/-- Normalizing the shell angular factor by its orbit Jacobian gives
the three-dimensional Cauchy density up to its overall 1/π². -/
theorem cauchy_shell_factor (E E' M p : ℝ) (hm : M ≠ 0) (he : E' ≠ 0)
    (hd : E^2 + p^2 ≠ 0) :
    (E*E'/M^2) / ((E^2+p^2)/M^2)^2 / (M^2*E') = E/(E^2+p^2)^2 := by
  field_simp

/-- The constant orientation vector gives this quadratic decrement:
the three diagonal entries each contribute the same sum, and every
pair of different orientations contributes twice. -/
theorem face_band_curvature (x y z : ℝ) :
    (3*(x+y+z) + 2*((x+y)+(y+z)+(z+x)))/3 =
      (7/3 : ℝ)*(x+y+z) := by ring

/-- If a nonmeagre set of sources obeys some member of a countable
list of decay bounds, one bound holds on an entire ball. The time
index is unrestricted and the source space need not be separable. -/
theorem local_decay_ball {X ι T : Type*} [PseudoMetricSpace X] [Countable ι]
    (signal : T → X → ℝ) (hs : ∀ t, Continuous (signal t))
    (bound : ι → T → ℝ)
    (hlarge : ¬IsMeagre {x | ∃ i, ∀ t, signal t x ≤ bound i t}) :
    ∃ i x r, 0 < r ∧ ∀ y ∈ Metric.ball x r, ∀ t, signal t y ≤ bound i t := by
  let S := fun i => {x : X | ∀ t, signal t x ≤ bound i t}
  have hclosed (i : ι) : IsClosed (S i) := by
    have heq : S i = ⋂ t, {x : X | signal t x ≤ bound i t} := by
      ext x
      simp [S]
    rw [heq]
    exact isClosed_iInter (fun t => isClosed_le (hs t) continuous_const)
  have hi : ∃ i, (interior (S i)).Nonempty := by
    by_contra hn
    apply hlarge
    have hm (i : ι) : IsMeagre (S i) := by
      apply IsNowhereDense.isMeagre
      apply (hclosed i).isNowhereDense_iff.mpr
      exact Set.not_nonempty_iff_eq_empty.mp (fun h => hn ⟨i, h⟩)
    apply (isMeagre_iUnion hm).mono
    intro x hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  exact ⟨i, x, r, hr, fun _ hy => interior_subset (hball hy)⟩

end UnifiedTheory.Clay.YangMills.WilsonSpatialHeatComparison
