import YM.EveryPhase.Light

/-! A sharper, fixed-phase version of the upstream shell bound. This removes
the compact-phase supremum from its constant. The localization radius and
the adjoint-vector norm remain explicit; this is not a mass-gap theorem. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalInfrared
open Function Filter Set YM YM.Spec YM.Boundary YM.Next.BOUNDARY YM.Spectral
open YM.Mink Probe MeasureTheory Measure YM.EveryPhase
open scoped Topology NNReal ENNReal InnerProductSpace ComplexConjugate Interval

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}
  {f : YM.Extraction.Order} {F : YM.Spec.Final C f S} (L : YM.EveryPhase.Almanac F)

theorem spectral_total (i : F.α.space.X) (w : SumOfWords S) :
    (νletter L i w).real univ = ‖stands (L.actors i).operators w‖ ^ 2 := by
  have h : ((νletter L i w).real univ : ℂ) =
      inner ℂ (stands (L.actors i).operators w) (stands (L.actors i).operators w) := by
    unfold νletter
    rw [(L.actors i).momentum.at_pair MeasurableSet.univ, (L.actors i).momentum.all]
    rfl
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hr
  exact hr.trans (by
    simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (stands (L.actors i).operators w)))

def localPrice (i : F.α.space.X) (w : SumOfWords S) (R : ℝ) : ℝ :=
  2 * (fee R (‖stands (L.actors i).operators w‖ ^ 2 +
    ‖stands (L.actors i).operators (reverseP F.action.J w)‖ ^ 2) *
    (Probe.pref YM.Space3)⁻¹ * (2 * Real.pi))

/-- Keep the actual phase norms and the supplied locality radius explicit. -/
theorem localized_light_bound (i : F.α.space.X) (w : SumOfWords S) (R : ℝ)
    (hR : ∀ x : YM.Space3, R < ‖x‖ → averaged (delta (L.actors i) w) x = 0)
    (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    (νletter L i w).real (lowE u) ≤ localPrice L i w R * u ^ 2 := by
  let M := ‖stands (L.actors i).operators w‖ ^ 2 +
    ‖stands (L.actors i).operators (reverseP F.action.J w)‖ ^ 2
  let A := fee R M * (Probe.pref YM.Space3)⁻¹ * (2 * Real.pi)
  have hA : 0 ≤ A := by
    unfold A fee M
    have hp := Probe.prepos (V := YM.Space3)
    positivity
  apply YM.EveryPhase.dyadic (νletter L i w) A hA ?_ u hu
  intro v hv
  have hc x (hx : R < ‖x‖) := hR x hx
  unfold delta at hc
  rw [L.letters] at hc
  apply YM.EveryPhase.annulus
    (ν := νletter L i (reverseP F.action.J w))
    (YM.EveryPhase.cave (L.cores i) _) (YM.EveryPhase.cave (L.cores i) _) ?_ hv hc
  change (νletter L i w).real univ +
    (νletter L i (reverseP F.action.J w)).real univ ≤ M
  rw [spectral_total L, spectral_total L]

/-- The price uses just the chosen phase, rather than the supremum over all
phases appearing in `EveryPhase.word_bound`. The radius works for all phases. -/
theorem fixed_phase_light_bound (w : SumOfWords S) (hw : finite w) :
    ∃ R : ℝ, ∀ (i : F.α.space.X) (u : ℝ), u ∈ Ioc (0 : ℝ) 1 →
      (νletter L i w).real (lowE u) ≤ localPrice L i w R * u ^ 2 := by
  obtain ⟨R, hR⟩ := YM.EveryPhase.late L w hw
  exact ⟨R, fun i u hu => localized_light_bound L i w R (hR i) u hu⟩

/-- A concrete remaining analytic target. Only states in the low-energy band
need approximants. Their locality/adjoint cost must beat the inverse-square
threshold. Qualitative density does not give this cost control. -/
def LowEnergyLocalization (i : F.α.space.X) (ε : ℝ) : Prop :=
  ∀ x : (L.actors i).operators.H, (L.actors i).momentum.region (lowE ε) x = x →
    ∃ (w : SumOfWords S) (R : ℝ),
      (∀ y : YM.Space3, R < ‖y‖ → averaged (delta (L.actors i) w) y = 0) ∧
      ‖x - stands (L.actors i).operators w‖ ≤ (1 / 4 : ℝ) * ‖x‖ ∧
      localPrice L i w R * ε ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2

theorem low_projection_norm_le (i : F.α.space.X) (ε : ℝ)
    (x : (L.actors i).operators.H) :
    ‖(L.actors i).momentum.region (lowE ε) x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (L.actors i).momentum.same (measurable_low ε)]
  have hm := measureReal_mono (μ := (L.actors i).momentum.diagonal x)
    (subset_univ (lowE ε))
  rw [(L.actors i).momentum.same MeasurableSet.univ, (L.actors i).momentum.all] at hm
  exact hm

/-- A nonzero soft state forces the localization price of every sufficiently
accurate approximant to grow at least as ε⁻². This is an unconditional bound
on the proposed approximation mechanism, not an assumption of a gap. -/
theorem localization_cost_lower (i : F.α.space.X) (ε : ℝ)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (x : (L.actors i).operators.H)
    (hx : (L.actors i).momentum.region (lowE ε) x = x)
    (w : SumOfWords S) (R : ℝ)
    (hR : ∀ y : YM.Space3, R < ‖y‖ → averaged (delta (L.actors i) w) y = 0)
    (ha : ‖x - stands (L.actors i).operators w‖ ≤ (1 / 4 : ℝ) * ‖x‖) :
    (9 / 16 : ℝ) * ‖x‖ ^ 2 ≤ localPrice L i w R * ε ^ 2 := by
  let P := (L.actors i).momentum.region (lowE ε)
  let v := stands (L.actors i).operators w
  have he : x = P (x - v) + P v := by rw [map_sub, hx, sub_add_cancel]
  have ht : ‖x‖ ≤ (1 / 4 : ℝ) * ‖x‖ + ‖P v‖ := by
    calc
      _ = ‖P (x - v) + P v‖ := congrArg norm he
      _ ≤ ‖P (x - v)‖ + ‖P v‖ := norm_add_le _ _
      _ ≤ ‖x - v‖ + ‖P v‖ := add_le_add (low_projection_norm_le L i ε _) le_rfl
      _ ≤ _ := add_le_add ha le_rfl
  have hb : (9 / 16 : ℝ) * ‖x‖ ^ 2 ≤ ‖P v‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (P v)]
  have hs := localized_light_bound L i w R hR ε hε
  rw [νletter, (L.actors i).momentum.same (measurable_low ε)] at hs
  exact hb.trans hs

/-- This concerns the actual energy-momentum PVM of the chosen upstream
phase. It excludes continuous spectrum in the band as well as eigenvalues.
The localization hypothesis remains unproved for Yang--Mills. -/
theorem no_low_energy_of_localization (i : F.α.space.X) (ε : ℝ)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hloc : LowEnergyLocalization L i ε) :
    (L.actors i).momentum.region (lowE ε) = 0 := by
  let P := (L.actors i).momentum.region (lowE ε)
  have hid x : P (P x) = P x := (L.actors i).momentum.idempotent (measurable_low ε) x
  change P = 0
  ext y
  obtain ⟨w, R, hR, ha, hb⟩ := hloc (P y) (hid y)
  have hl := localization_cost_lower L i ε hε (P y) (hid y) w R hR ha
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (P y)]

end UnifiedTheory.Clay.YangMills.ExternalInfrared
