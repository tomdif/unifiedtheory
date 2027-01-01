/- A concrete instance of `WilsonTransferKernel.wilson_sector_double`: every
finite gauge group with its uniform probability measure.

The general theorem assumes an invariant probability measure on the gauge
group. Here that hypothesis is discharged for finite groups (for example `Z₂`,
`Z_N`, or finite subgroups of `SU(2)`), so the theorem is not vacuous. Compact
Lie groups with Haar measure are not treated here. -/
import UnifiedTheory.Clay.YangMills.Twisted.WilsonTransferKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.Twisted.WilsonFiniteGroup

open UnifiedTheory.Clay.YangMills.Twisted.WilsonTransferKernel

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The uniform probability measure on a finite group. -/
noncomputable def uniformMeasure (G : Type*) [MeasurableSpace G] : Measure G :=
  ProbabilityTheory.uniformOn (Set.univ : Set G)

instance : IsProbabilityMeasure (uniformMeasure G) := by
  unfold uniformMeasure; infer_instance

theorem map_count_of_bijective (e : G → G) (he : e.Bijective) :
    Measure.map e Measure.count = Measure.count := by
  ext s hs
  rw [Measure.map_apply .of_discrete hs, Measure.count_apply .of_discrete,
    Measure.count_apply hs, Set.encard_preimage_of_bijective he]

theorem map_uniformMeasure_of_bijective (e : G → G) (he : e.Bijective) :
    Measure.map e (uniformMeasure G) = uniformMeasure G := by
  unfold uniformMeasure ProbabilityTheory.uniformOn ProbabilityTheory.cond
  rw [Measure.restrict_univ, Measure.map_smul, map_count_of_bijective e he]

instance : (uniformMeasure G).IsMulLeftInvariant :=
  ⟨fun g => map_uniformMeasure_of_bijective (g * ·) (Group.mulLeft_bijective g)⟩

instance : (uniformMeasure G).IsInvInvariant :=
  ⟨map_uniformMeasure_of_bijective Inv.inv inv_involutive.bijective⟩

/-- **Sector doubling for every finite gauge group**, uniform measure, any finite
spatial graph and plaquette family. Measurability is automatic. -/
theorem finiteGroup_wilson_sector_double {V E : Type*} [Fintype V] [Fintype E]
    (src tgt : E → V) (φ ψ : G → ℝ) (P : Finset (List (E × Bool)))
    {cφ : ℝ} (hφb : ∀ h, |φ h| ≤ cφ)
    (hφinv : ∀ h, φ h⁻¹ = φ h) (hφconj : ∀ k h, φ (k * h * k⁻¹) = φ h)
    {cψ : ℝ} (hψb : ∀ h, |ψ h| ≤ cψ)
    (c : E → G) (hc : ∀ e h, c e * h = h * c e) (hc2 : ∀ e, c e * c e = 1)
    (hP : ∀ p ∈ P, holonomy c p = 1) :
    let μ := Measure.pi fun _ : E => uniformMeasure G
    let ν := Measure.pi fun _ : V => uniformMeasure G
    let w := stepWeight src tgt φ (plaquetteWeight ψ P)
    (periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) id
        - periodicZ μ ((ν.prod (μ.prod ν)).prod (μ.prod (ν.prod (μ.prod ν))))
          (double (double w)) (linkTwist c)) / 2
      ≤ ((periodicZ μ (ν.prod (μ.prod ν)) (double w) id
          - periodicZ μ (ν.prod (μ.prod ν)) (double w) (linkTwist c)) / 2) ^ 2 :=
  wilson_sector_double (uniformMeasure G) src tgt φ ψ P .of_discrete hφb hφinv hφconj
    .of_discrete hψb c hc hc2 hP

end UnifiedTheory.Clay.YangMills.Twisted.WilsonFiniteGroup
