import UnifiedTheory.Clay.YangMills.OSPhysicalDecay
import UnifiedTheory.Clay.YangMills.OSOneTimeGap

/-! Passing a screened, source-indexed covariance estimate to the actual
connected OS forms. The time argument below is the half-separation of the
two reflected sources. The common decay rate for the surviving conditional
means and their identification with these sources are physical inputs. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.OSSparseSourceDecay

open Filter MeasureTheory ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open KernelHilbertCompletion OSScalarDynamics
open scoped NNReal Topology

variable {W : Hierarchy} {plane : Plane} {hp : Positive W plane}

/-- The real connected diagonal with total time separation `2t`. -/
noncomputable def connectedDiagonal (i : Label) (t : ℝ≥0) : ℝ :=
  (kernel W plane (i, shift (t + t) i)).re -
    ‖inner ℂ (OSVacuumSector.vacuum W plane hp)
      (canonical (positiveKernel W plane hp) i)‖ ^ 2

/-- The mesh threshold can depend on the fixed source and time. The time
threshold and the prefactor can depend on the source. -/
structure ScreenedDiagonalEstimate (m : ℝ) where
  fiber : Label → ℝ≥0 → ℕ → ℝ
  means : Label → ℝ≥0 → ℕ → ℝ
  fiberLimit : ∀ i t, Tendsto (fiber i t) atTop (𝓝 0)
  gramLimit : ∀ i t, Tendsto (fun j => fiber i t j + means i t j)
    atTop (𝓝 (connectedDiagonal (hp := hp) i t))
  meanBound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ᶠ j : ℕ in atTop,
    means i t j ≤ C * Real.exp (-2 * m * (t : ℝ))

theorem diagonalDecay_of_screening {m : ℝ} (h : ScreenedDiagonalEstimate (hp := hp) m) :
    OSPhysicalDecay.EventualDiagonalDecay (hp := hp) m := by
  intro i
  obtain ⟨C, hC, hbound⟩ := h.meanBound i
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with t ht
  have hmean : Tendsto (h.means i t) atTop (𝓝 (connectedDiagonal (hp := hp) i t)) := by
    simpa using (h.gramLimit i t).sub (h.fiberLimit i t)
  exact le_of_tendsto hmean ht

/-- Every finite complex superposition gets the same one-time factor. -/
theorem oneTimeContraction_of_screening (D : Evolution W plane hp)
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    {m : ℝ} (hm : 0 ≤ m) (h : ScreenedDiagonalEstimate (hp := hp) m) (T : ℝ≥0) :
    OSOneTimeGap.OneTimeContraction (W := W) (plane := plane) T
      (Real.exp (-2 * m * (T : ℝ))) := by
  intro c
  exact OSPhysicalDecay.quadraticDecay_of_eventualDiagonalDecay D hn m hm
    (diagonalDecay_of_screening h) c T

/-- The exponent in the surviving diagonal covariance is the physical
Hamiltonian gap bound in the existing full-Schwartz spectral package. -/
theorem spectralRequirements_of_screening (D : Evolution W plane hp)
    (hfull : FullPositiveTimeReflection.Positive W plane)
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    {m : ℝ} (hm : 0 < m) (h : ScreenedDiagonalEstimate (hp := hp) m)
    (w : FullSchwartzHamiltonian.State W plane hfull) (hw : w ≠ 0)
    (ho : inner ℂ (RenormalizedFullOSLimit.fullVacuum W plane hfull) w = 0) :
    SpectralGap.SpectralRequirements
      (FullSchwartzHamiltonian.hamiltonian W plane hp hfull D)
      (RenormalizedFullOSLimit.fullVacuum W plane hfull) m :=
  OSPhysicalDecay.full_spectralRequirements_of_eventualDiagonalDecay D hfull hn m hm
    (diagonalDecay_of_screening h) w hw ho

end UnifiedTheory.Clay.YangMills.OSSparseSourceDecay
