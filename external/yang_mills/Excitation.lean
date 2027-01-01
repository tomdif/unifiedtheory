import TwoPointPhysicalObservable
import AFSourceBridge
import YM.EveryPhase.Extension
import Constructed

/-
The explicit trace-plant calculation adapts YM/Trace/Estate.lean, gram_value,
from the pinned October source at revision
55ba9fc36293b3f4d52c6b1f813169a0be76ee98. Apache-2.0; see LICENSE.upstream and
NOTICE.upstream. Modified here to retain the actual plant, prove its zero
vacuum overlap, and transfer it to the selected phase and local field words.

This supplies nontriviality for the SAME accepted construction, not a spectral
gap or a finite physical excitation energy. It asserts an existential word
witness, not an explicitly evaluated smearing or a quantitative energy bound.
-/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalExcitation
open YM YM.Table YM.OS YM.Word YM.TraceExtension
open YM.Table.Pairing
open YM.EveryPhase YM.Mink
open Function Set MeasureTheory
open scoped Topology InnerProductSpace

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

theorem selected_nonvacuum (hG : G.Simple)
    (h : Integration.ManuscriptTraceTests.Tests F hG) :
    ∃ x : (L.actors F.α.atPoint).operators.H, x ≠ 0 ∧
      inner ℂ (L.actors F.α.atPoint).operators.vacuum x = 0 := by
  obtain ⟨r, hr, hp⟩ := YMReview.TwoPointScale.selected_positive_somewhere F hG h
  let i := F.α.atPoint
  let T := F.α.ensemble i
  let X := (L.chambers i).GNS
  let q := center F
  let w := Trace.unlabel q (n := 1)
  let y := r • Trace.ticking (2 : ℝ)⁻¹
  have ht := Trace.living_ticks hr
  let b : Future C.book timeAxis := ⟨realize w y, Table.Pairing.living w ht⟩
  have hT := (F.phase.phase.states i).laws
  have respects : T.respects S := fun d => (F.phase.phase.retains i d).symm.le
  have hadj : S.adj F.room.kernel.spin 4 timeAxis q = q :=
    trace_adj F.phase.transport.conserved F.phase.transport.spin
      F.phase.transport.spots (selected_respects F) (selected_hierarchy F)
  have hn : ((‖X.plant b‖^2 : ℝ) : ℂ) = Trace.frontCount (S := S) T r q := by
    have hv := displacement T hT.toSymmetric w w ht ht
    have hy : Table.Pairing.closedUp timeAxis y y = r • Trace.joined :=
      (Trace.uniting r).symm
    trans T.read (r • Trace.joined) (tied w w timeAxis)
    · rw [← hy, ← hv]
      change _ = T.gram timeAxis b.val b.val
      rw [← X.measure]
      push_cast
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (X.plant b)).symm
    rw [← S.at_project T hT.toSymmetric respects (hy ▸ Table.Pairing.spans ht ht)]
    unfold Trace.frontCount
    suffices hk : S.classTokens ∘ tied w w timeAxis = fun _ => ⟨4,q⟩ by rw [hk]; rfl
    funext t
    refine Fin.addCases ?_ ?_ t
    · intro j
      simp only [tied, Fin.append_left, comp_apply]
      change (⟨4,S.project 4 (C.book.adj _ timeAxis (S.representative _ q))⟩ : S.Tag) = Sigma.mk 4 q
      rw [← S.adj_project (H := F.room.kernel.spin), S.rep, hadj]
    · intro j
      simp only [tied, Fin.append_right, comp_apply]
      change Sigma.mk 4 (S.project _ (S.representative _ q)) = Sigma.mk 4 q
      rw [S.rep]
  have hpos : 0 < ‖X.plant b‖^2 := by
    have hs := YMReview.TwoPointScale.phaseValue_selected F r
    change Trace.frontCount (S := S) T r q = euclidean F r at hs
    rw [← hs, ← hn, Complex.ofReal_re] at hp
    exact hp
  have hm : inner ℂ (L.chambers i).omega (X.plant b) = 0 := by
    change inner ℂ (X.plant (air timeAxis)) (X.plant b) = 0
    rw [X.measure]
    change T.expect (reflect [] timeAxis ++ realize w y) = 0
    simp only [reflect, conjugate, List.reverse_nil, List.map_nil, act, List.nil_append]
    rw [Table.readAt]
    change (Trace.state F).read y (Trace.unlabel (center F)) = 0
    rw [YMAFBridge.same_center]
    have hz := Trace.centered_zero F y
    exact hz
  obtain ⟨x, hx⟩ := EveryPhase.reaches L i (X.plant b)
  refine ⟨x, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hx
    rw [← hx, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hpos
    exact (lt_irrefl _ hpos)
  · let U : (L.actors i).operators.H →ₗᵢ[ℂ] (L.chambers i).H :=
      ⟨(L.J i).toLinearMap, (L.links i).acts.scale⟩
    rw [← U.inner_map_map]
    change inner ℂ (L.J i (L.actors i).operators.vacuum) (L.J i x) = 0
    rw [(L.links i).acts.start, hx]
    exact hm

/-- A genuine non-vacuum vector has weight in some finite positive-energy
window of the actual reconstructed PVM. The window is (0,R], so this does
not exclude any neighborhood of zero or assert a uniform mass gap. -/
theorem positive_band_of_nonvacuum (i : F.α.space.X)
    (x : (L.actors i).operators.H) (hx : x ≠ 0)
    (ho : inner ℂ (L.actors i).operators.vacuum x = 0) :
    ∃ R : ℝ, 0 < R ∧ 0 < ((L.actors i).momentum.diagonal x).real (lowE R) := by
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  have hz : μ zeroE = 0 := by
    apply (P.null_pair zeroE_m x).mpr
    rw [EveryPhase.all_plant L i x, ho, zero_smul]
  have hc : μ coneᶜ = 0 := by
    exact (MeasureTheory.ae_iff).mp (EveryPhase.cave (L.cores i) x)
  by_contra hn
  push Not at hn
  have hl : ∀ n : ℕ, μ (lowE ((n : ℝ)+1)) = 0 := by
    intro n
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    exact le_antisymm (hn _ (by positivity)) measureReal_nonneg
  have hu : μ (⋃ n : ℕ, lowE ((n : ℝ)+1)) = 0 := measure_iUnion_null hl
  have hcover : (univ : Set E4) ⊆ (⋃ n : ℕ, lowE ((n : ℝ)+1)) ∪ zeroE ∪ coneᶜ := by
    intro p _
    by_cases hp : p ∈ cone
    · have ht : 0 ≤ p timeAxis := ((cone_self _).mp hp).1
      by_cases ht0 : p timeAxis = 0
      · exact Or.inl (Or.inr ht0)
      · obtain ⟨n, hn⟩ := exists_nat_gt (p timeAxis)
        refine Or.inl (Or.inl (mem_iUnion.mpr ⟨n, ?_⟩))
        exact ⟨lt_of_le_of_ne ht (Ne.symm ht0), by change p timeAxis ≤ (n : ℝ)+1; linarith⟩
    · exact Or.inr hp
  have hall : μ univ = 0 := measure_mono_null hcover
    (measure_union_null (measure_union_null hu hz) hc)
  have hzero := (P.null_pair MeasurableSet.univ x).mp hall
  rw [P.all, ContinuousLinearMap.id_apply] at hzero
  exact hx hzero

theorem selected_positive_band (hG : G.Simple)
    (h : Integration.ManuscriptTraceTests.Tests F hG) :
    ∃ (x : (L.actors F.α.atPoint).operators.H) (R : ℝ),
      x ≠ 0 ∧ inner ℂ (L.actors F.α.atPoint).operators.vacuum x = 0 ∧
        0 < R ∧ 0 < ((L.actors F.α.atPoint).momentum.diagonal x).real (lowE R) := by
  obtain ⟨x, hx, ho⟩ := selected_nonvacuum F L hG h
  obtain ⟨R, hR, hp⟩ := positive_band_of_nonvacuum F L F.α.atPoint x hx ho
  exact ⟨x, R, hx, ho, hR, hp⟩

/-- Cyclicity turns a nonzero vacuum-orthogonal vector into the existing local
word-state nontriviality target. No energy lower bound enters this argument. -/
theorem fields_nontrivial {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (T : YangMills.WightmanTheory H Labels) (hT : T.Axioms)
    (x : H.carrier) (hx : x ≠ 0) (ho : inner ℂ (T.fields.vacuum : H.carrier) x = 0) :
    LocalFields.Nontrivial (ExternalOctober.fields T hT) := by
  let A := ExternalOctober.fields T hT
  let K := Submodule.span ℂ ({(A.vacuum : H.carrier)} : Set H.carrier)
  have hclosed : IsClosed (K : Set H.carrier) := K.closed_of_finiteDimensional
  by_contra hn
  change ¬ ∃ w, (LocalFields.wordState A w : H.carrier) ∉ K at hn
  push Not at hn
  have hs : Submodule.span ℂ (Set.range (fun w => (LocalFields.wordState A w : H.carrier))) ≤ K :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hn)
  have hd := ExternalOctober.cyclicity T hT
  have hmem : x ∈ K := hclosed.closure_subset_iff.mpr hs (hd x)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hz : c = 0 := by
    change inner ℂ (A.vacuum : H.carrier) x = 0 at ho
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, A.vacuum_norm] at ho
    simpa using ho
  apply hx
  rw [← hc, hz, zero_smul]

theorem selected_local_nontrivial (hG : G.Simple)
    (h : Integration.ManuscriptTraceTests.Tests F hG)
    (ha : (YangMills.view (L.actors F.α.atPoint)).Axioms) :
    LocalFields.Nontrivial (ExternalOctober.fields (YangMills.view (L.actors F.α.atPoint)) ha) := by
  obtain ⟨x, hx, ho⟩ := selected_nonvacuum F L hG h
  exact fields_nontrivial _ ha x hx ho

theorem accepted_nontrivial {g : YangMills.GaugeGroup} {C : Family g.core}
    {o : Extraction.Order} {S : Table C.book} (hg : g.IsSimple)
    (F : Spec.Final C o S) (h : YMReview.Acceptance.Accepted hg F) :
    ∃ L : EveryPhase.Almanac F,
      ∃ ha : ∀ i, (YangMills.view (L.actors i)).Axioms,
        LocalFields.Nontrivial (ExternalOctober.fields
          (YangMills.view (L.actors F.α.atPoint)) (ha F.α.atPoint)) := by
  obtain ⟨L, Q, M, X, _, _, hcore, _, ha, _⟩ := h.source
  exact ⟨L, ha, selected_local_nontrivial F L
    (YangMills.GaugeGroup.coreSimple hg) hcore.trace (ha F.α.atPoint)⟩

/-- The same accepted family and Final now supply a non-vacuum local word.
The freely chosen block-kernel penalty remains unrelated to a spectral mass. -/
theorem constructed_nontrivial (g : YangMills.GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S), YMReview.Acceptance.Accepted hg F ∧
          ∃ L : EveryPhase.Almanac F,
            ∃ ha : ∀ i, (YangMills.view (L.actors i)).Axioms,
              LocalFields.Nontrivial (ExternalOctober.fields
                (YangMills.view (L.actors F.α.atPoint)) (ha F.α.atPoint)) := by
  obtain ⟨C, hbC, hC⟩ := YMReview.Acceptance.combined_acceptance g hg b hb
  refine ⟨C, hbC, fun p => ?_⟩
  obtain ⟨q, S, F, hF⟩ := hC p
  exact ⟨q, S, F, hF, accepted_nontrivial hg F hF⟩

end UnifiedTheory.Clay.YangMills.ExternalExcitation

