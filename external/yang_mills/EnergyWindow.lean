import Excitation

/- A single bounded-energy excitation in the same constructed phase.
The lower endpoint depends on the packet. This is not a gap for all states. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalEnergyWindow
open YM YM.Table YM.EveryPhase YM.Mink MeasureTheory Set
open scoped Topology InnerProductSpace NNReal

def band (δ R : ℝ) : Set E4 := time ⁻¹' Ioc δ R

theorem measurable_band (δ R : ℝ) : MeasurableSet (band δ R) :=
  measurableSet_Ioc.preimage clock_cont.measurable

theorem separated_band (μ : Measure E4) [IsFiniteMeasure μ] (R : ℝ)
    (h : 0 < μ.real (lowE R)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ 0 < μ.real (band δ R) := by
  have hm : μ (lowE R) ≠ 0 := by
    intro hz
    have hh := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz
    linarith
  have hcover : lowE R ⊆ ⋃ n : ℕ, band (1/((n : ℝ)+1)) R := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp.1
    exact mem_iUnion.mpr ⟨n, hn, hp.2⟩
  have hu : μ (⋃ n : ℕ, band (1/((n : ℝ)+1)) R) ≠ 0 :=
    fun hz => hm (measure_mono_null hcover hz)
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hu
  refine ⟨1/((n : ℝ)+1), by positivity, ?_, ?_⟩
  · by_contra hR
    have he : band (1/((n : ℝ)+1)) R = ∅ := by
      rw [band, Ioc_eq_empty_of_le (le_of_not_gt hR), preimage_empty]
    rw [he, measure_empty] at hn
    exact (lt_irrefl _ hn)
  · exact ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- The actual spectral projection has precisely the required support. -/
theorem band_supported (i : F.α.space.X) (δ R : ℝ)
    (x : (L.actors i).operators.H) :
    ∀ᵐ p ∂(L.actors i).momentum.diagonal ((L.actors i).momentum.region (band δ R) x),
      δ < time p ∧ time p ≤ R := by
  apply (ae_iff).mpr
  apply ((L.actors i).momentum.null_pair (measurable_band δ R).compl _).mpr
  rw [← ContinuousLinearMap.comp_apply,
    (L.actors i).momentum.joins (measurable_band δ R).compl (measurable_band δ R),
    compl_inter_self, (L.actors i).momentum.none, _root_.zero_apply]

/-- Two-sided decay for one spectrally bounded state. The lower bound prevents
an instantaneous disappearance; the upper bound is not uniform over states. -/
theorem heat_pair_bounds (i : F.α.space.X) (δ R : ℝ)
    (x : (L.actors i).operators.H)
    (hs : ∀ᵐ p ∂(L.actors i).momentum.diagonal x, δ < time p ∧ time p ≤ R)
    (t : ℝ≥0) :
    Real.exp (-(t : ℝ)*R)*‖x‖^2 ≤ (inner ℂ x (bHeat (L.J i) t x)).re ∧
      (inner ℂ x (bHeat (L.J i) t x)).re ≤ Real.exp (-(t : ℝ)*δ)*‖x‖^2 := by
  let μ := (L.actors i).momentum.diagonal x
  have hi := boltz_int μ ((cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1) t
  have hlo := integral_mono_ae (integrable_const (Real.exp (-(t : ℝ)*R))) hi
    (hs.mono fun p hp => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hp.2 (neg_nonpos.mpr t.property)))
  have hhi := integral_mono_ae hi (integrable_const (Real.exp (-(t : ℝ)*δ)))
    (hs.mono fun p hp => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hp.1.le (neg_nonpos.mpr t.property)))
  have hm : μ.real univ = ‖x‖^2 := by
    rw [(L.actors i).momentum.same MeasurableSet.univ, (L.actors i).momentum.all]
    rfl
  rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  simp only [integral_const, smul_eq_mul, hm] at hlo hhi
  exact ⟨by simpa only [mul_comm] using hlo, by simpa only [mul_comm] using hhi⟩

def BoundedExcitation : Prop :=
    ∃ (x : (L.actors F.α.atPoint).operators.H) (δ R : ℝ),
      x ≠ 0 ∧ 0 < δ ∧ δ < R ∧
      inner ℂ (L.actors F.α.atPoint).operators.vacuum x = 0 ∧
      (∀ᵐ p ∂(L.actors F.α.atPoint).momentum.diagonal x, δ < time p ∧ time p ≤ R) ∧
      ∀ t : ℝ≥0, Real.exp (-(t : ℝ)*R)*‖x‖^2 ≤
        (inner ℂ x (bHeat (L.J F.α.atPoint) t x)).re ∧
        (inner ℂ x (bHeat (L.J F.α.atPoint) t x)).re ≤ Real.exp (-(t : ℝ)*δ)*‖x‖^2

/-- A nonzero packet in a separated bounded energy interval, on the actual
selected phase, with its exact heat evolution bounded above and below. -/
theorem selected_packet (hG : G.Simple)
    (h : Integration.ManuscriptTraceTests.Tests F hG) : BoundedExcitation F L := by
  obtain ⟨z, R, _, _, _, hp⟩ := ExternalExcitation.selected_positive_band F L hG h
  let i := F.α.atPoint
  let P := (L.actors i).momentum
  obtain ⟨δ, hδ, hR, hm⟩ := separated_band (P.diagonal z) R hp
  let x := P.region (band δ R) z
  have hx : x ≠ 0 := by
    intro hz
    rw [P.same (measurable_band δ R)] at hm
    change 0 < ‖x‖^2 at hm
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hm
    exact lt_irrefl _ hm
  have hzero : P.region zeroE x = 0 := by
    change P.region zeroE (P.region (band δ R) z) = 0
    rw [← ContinuousLinearMap.comp_apply, P.joins zeroE_m (measurable_band δ R)]
    have he : zeroE ∩ band δ R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hz, hb⟩
      change p timeAxis = 0 at hz
      change δ < p timeAxis ∧ p timeAxis ≤ R at hb
      linarith [hb.1]
    rw [he, P.none, _root_.zero_apply]
  have ho : inner ℂ (L.actors i).operators.vacuum x = 0 := by
    have he := EveryPhase.all_plant L i x
    change P.region zeroE x = _ at he
    rw [hzero] at he
    have hv := congrArg norm he
    simp only [norm_zero, norm_smul, (L.cores i).total.norm, mul_one] at hv
    exact norm_eq_zero.mp hv.symm
  have hs := band_supported F L i δ R z
  exact ⟨x, δ, R, hx, hδ, hR, ho, hs, heat_pair_bounds F L i δ R x hs⟩

omit L in
/-- The field word and spectrally bounded packet belong to the same phase.
The projected packet is not asserted to be a local field word. -/
def ExcitedPhase : Prop :=
  ∃ L : EveryPhase.Almanac F, ∃ ha : ∀ i, (YangMills.view (L.actors i)).Axioms,
    LocalFields.Nontrivial (ExternalOctober.fields
      (YangMills.view (L.actors F.α.atPoint)) (ha F.α.atPoint)) ∧ BoundedExcitation F L

theorem accepted_packet {g : YangMills.GaugeGroup} {C : Family g.core}
    {o : Extraction.Order} {S : Table C.book} (hg : g.IsSimple)
    (F : Spec.Final C o S) (h : YMReview.Acceptance.Accepted hg F) : ExcitedPhase F := by
  obtain ⟨L, Q, M, X, _, _, hcore, _, ha, _⟩ := h.source
  exact ⟨L, ha, ExternalExcitation.selected_local_nontrivial F L
    (YangMills.GaugeGroup.coreSimple hg) hcore.trace (ha F.α.atPoint),
    selected_packet F L (YangMills.GaugeGroup.coreSimple hg) hcore.trace⟩

/-- No extra analytic premise: one accepted family supplies both witnesses.
The existential packet-specific lower energy is not a uniform spectral gap. -/
theorem constructed_packet (g : YangMills.GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S), YMReview.Acceptance.Accepted hg F ∧ ExcitedPhase F := by
  obtain ⟨C, hbC, hC⟩ := YMReview.Acceptance.combined_acceptance g hg b hb
  refine ⟨C, hbC, fun p => ?_⟩
  obtain ⟨q, S, F, hF⟩ := hC p
  exact ⟨q, S, F, hF, accepted_packet hg F hF⟩

end UnifiedTheory.Clay.YangMills.ExternalEnergyWindow
