import CombinedAcceptance
import Adapter

/-! Apply the local field bridge to each reconstructed phase of ONE accepted
October construction. The Wilson family, refinement, table and Final witness
remain in the conclusion. This does not identify that family with the existing
UnifiedTheory conditional RG candidate, and does not assert a spectral gap. -/

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalOctober

open YM YM.Table

variable {g : _root_.YangMills.GaugeGroup} {C : Family g.core}
variable {o : Extraction.Order} {S : Table C.book}

/-- The original acceptance certificate and its field translation share F. -/
structure Adapted (hg : g.IsSimple) (F : Spec.Final C o S) : Prop where
  accepted : YMReview.Acceptance.Accepted hg F
  phase_fields : ∃ L : EveryPhase.Almanac F,
    ∃ ha : ∀ i, (_root_.YangMills.view (L.actors i)).Axioms,
    ∀ i, let T := _root_.YangMills.view (L.actors i)
      let A := fields T (ha i)
      LocalFields.WeakTempered A ∧ LocalFields.Locality A ∧
      LocalFields.Cyclic A ∧ FieldAdjoints.AdjointCompatible A T.adjointLabel ∧
      (∀ x : LocalFields.Spacetime,
        T.translations.operator (coordinates x) (A.vacuum : _) = (A.vacuum : _)) ∧
      (∀ u, (∀ x : LocalFields.Spacetime, T.translations.operator (coordinates x) u = u) →
        ∃ c : ℂ, c • (A.vacuum : _) = u)

theorem adapt_accepted (hg : g.IsSimple) (F : Spec.Final C o S)
    (h : YMReview.Acceptance.Accepted hg F) : Adapted hg F := by
  obtain ⟨L, _, _, _, _, _, _, _, ha, _⟩ := h.source
  refine ⟨h, L, ha, fun i => ?_⟩
  exact ⟨weak_tempered _ (ha i), locality _ (ha i), cyclicity _ (ha i), adjoints _ (ha i),
    vacuum_fixed _ (ha i), vacuum_unique _ (ha i)⟩

/-- No new analytic premise: the pinned combined theorem supplies the witness.
Nontriviality, complete local covariance/spectrum adapters and mass-gap
requirements are not added to this initial field bridge's conclusions. -/
theorem constructed (g : _root_.YangMills.GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S), Adapted hg F := by
  obtain ⟨C, hbC, hC⟩ := YMReview.Acceptance.combined_acceptance g hg b hb
  refine ⟨C, hbC, fun p => ?_⟩
  obtain ⟨q, S, F, hF⟩ := hC p
  exact ⟨q, S, F, adapt_accepted hg F hF⟩

end UnifiedTheory.Clay.YangMills.ExternalOctober
