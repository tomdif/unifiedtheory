import EnergyWindow

/- Exact spectral-gap criterion for the actual upstream phase. The strict
uniform heat estimate is an unproved analytic hypothesis for Yang--Mills. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalHeatGap
open YM YM.Table YM.EveryPhase YM.Mink MeasureTheory Set
open scoped Topology InnerProductSpace NNReal

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- Every nonempty low-energy band supplies an actual slow heat packet. -/
theorem low_packet (i : F.α.space.X) (ε : ℝ)
    (h : (L.actors i).momentum.region (lowE ε) ≠ 0) :
    ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
      inner ℂ (L.actors i).operators.vacuum x = 0 ∧
      (L.actors i).momentum.region (lowE ε) x = x ∧
      ∀ t : ℝ≥0, Real.exp (-(t : ℝ)*ε)*‖x‖^2 ≤
        (inner ℂ x (bHeat (L.J i) t x)).re := by
  let P := (L.actors i).momentum
  have hex : ∃ z, P.region (lowE ε) z ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (ContinuousLinearMap.ext hn)
  obtain ⟨z, hz⟩ := hex
  let x := P.region (lowE ε) z
  have hzero : P.region zeroE x = 0 := by
    change P.region zeroE (P.region (lowE ε) z) = 0
    rw [← ContinuousLinearMap.comp_apply, P.joins zeroE_m (measurable_low ε)]
    have he : zeroE ∩ lowE ε = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hz, hp⟩
      change p timeAxis = 0 at hz
      change 0 < p timeAxis ∧ p timeAxis ≤ ε at hp
      linarith [hp.1]
    rw [he, P.none, _root_.zero_apply]
  have ho : inner ℂ (L.actors i).operators.vacuum x = 0 := by
    have he := EveryPhase.all_plant L i x
    change P.region zeroE x = _ at he
    rw [hzero] at he
    have hv := congrArg norm he
    simp only [norm_zero, norm_smul, (L.cores i).total.norm, mul_one] at hv
    exact norm_eq_zero.mp hv.symm
  refine ⟨x, hz, ho, P.idempotent (measurable_low ε) z, fun t => ?_⟩
  exact (ExternalEnergyWindow.heat_pair_bounds F L i 0 ε x
    (ExternalEnergyWindow.band_supported F L i 0 ε z) t).1

/-- An explicit positive cutoff below which the Boltzmann factor exceeds q. -/
theorem cutoff_exp (t : ℝ≥0) (q : ℝ) (hq : q < 1) :
    0 < (1-q)/((t : ℝ)+1) ∧ q < Real.exp (-(t : ℝ)*((1-q)/((t : ℝ)+1))) := by
  have ht : 0 < (t : ℝ)+1 := by positivity
  have he : 0 < (1-q)/((t : ℝ)+1) := div_pos (sub_pos.mpr hq) ht
  refine ⟨he, lt_of_lt_of_le ?_ (Real.add_one_le_exp _)⟩
  have hid : (t : ℝ)*((1-q)/((t : ℝ)+1)) + (1-q)/((t : ℝ)+1) = 1-q := by
    field_simp
  nlinarith

/-- Only one time and one common q are needed; every vacuum-orthogonal vector
must satisfy the bound, including any hypothetical soft spectral packet. -/
def HeatContraction (i : F.α.space.X) (t : ℝ≥0) (q : ℝ) : Prop :=
  ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
    (inner ℂ x (bHeat (L.J i) t x)).re ≤ q*‖x‖^2

theorem no_low_energy_of_heat_bound (i : F.α.space.X) (t : ℝ≥0) (q ε : ℝ)
    (hq : q < Real.exp (-(t : ℝ)*ε)) (h : HeatContraction F L i t q) :
    (L.actors i).momentum.region (lowE ε) = 0 := by
  by_contra hn
  obtain ⟨x, hx, ho, _, hb⟩ := low_packet F L i ε hn
  have hu := h x ho
  have hl := hb t
  have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith

/-- A genuinely empty positive-energy interval gives a common exponential
rate for the actual heat operator on the whole excited Hilbert space. -/
theorem heat_bound_of_no_low_energy (i : F.α.space.X) (ε : ℝ)
    (h : (L.actors i).momentum.region (lowE ε) = 0) (t : ℝ≥0) :
    HeatContraction F L i t (Real.exp (-(t : ℝ)*ε)) := by
  intro x hx
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  have hzero : P.region zeroE x = 0 := by
    rw [EveryPhase.all_plant L i x, hx, zero_smul]
  have hz : ∀ᵐ p ∂μ, p ∉ zeroE := by
    apply (ae_iff).mpr
    simp only [not_not]
    change P.diagonal x zeroE = 0
    exact (P.null_pair zeroE_m x).mpr hzero
  have hl : ∀ᵐ p ∂μ, p ∉ lowE ε := by
    apply (ae_iff).mpr
    simp only [not_not]
    change P.diagonal x (lowE ε) = 0
    exact (P.null_pair (measurable_low ε) x).mpr
      (show P.region (lowE ε) x = 0 by rw [h, _root_.zero_apply])
  have hs : ∀ᵐ p ∂μ, ε < time p := by
    filter_upwards [cave (L.cores i) x, hz, hl] with p hp hz hl
    have hn := ((cone_self _).mp hp).1
    change p timeAxis ≠ 0 at hz
    change ¬ (0 < p timeAxis ∧ p timeAxis ≤ ε) at hl
    exact lt_of_not_ge (fun he => hl ⟨lt_of_le_of_ne hn hz.symm, he⟩)
  have hi := boltz_int μ ((cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1) t
  have hh := integral_mono_ae hi (integrable_const (Real.exp (-(t : ℝ)*ε)))
    (hs.mono fun p hp => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hp.le (neg_nonpos.mpr t.property)))
  have hm : μ.real univ = ‖x‖^2 := by
    rw [P.same MeasurableSet.univ, P.all]
    rfl
  rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  simpa only [integral_const, smul_eq_mul, hm, mul_comm] using hh

/-- This equivalence is on the upstream PVM and heat semigroup themselves.
It does not identify them with the separate local Hamiltonian interface. -/
theorem gap_iff_one_time (i : F.α.space.X) :
    (∃ ε : ℝ, 0 < ε ∧ (L.actors i).momentum.region (lowE ε) = 0) ↔
      ∃ (t : ℝ≥0) (q : ℝ), 0 < t ∧ q < 1 ∧ HeatContraction F L i t q := by
  constructor
  · rintro ⟨ε, hε, hg⟩
    refine ⟨1, Real.exp (-ε), by norm_num, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε), ?_⟩
    simpa using heat_bound_of_no_low_energy F L i ε hg 1
  · rintro ⟨t, q, _, hq, hh⟩
    have he := cutoff_exp t q hq
    exact ⟨(1-q)/((t : ℝ)+1), he.1,
      no_low_energy_of_heat_bound F L i t q _ he.2 hh⟩

/-- If no positive gap exists, decay is arbitrarily slow at any fixed time.
This is a conditional alternative, not a claim that Yang--Mills is gapless. -/
theorem slow_packet_of_no_gap (i : F.α.space.X)
    (h : ∀ ε : ℝ, 0 < ε → (L.actors i).momentum.region (lowE ε) ≠ 0)
    (t : ℝ≥0) (q : ℝ) (hq : q < 1) :
    ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
      inner ℂ (L.actors i).operators.vacuum x = 0 ∧
      q*‖x‖^2 < (inner ℂ x (bHeat (L.J i) t x)).re := by
  have he := cutoff_exp t q hq
  obtain ⟨x, hx, ho, _, hb⟩ := low_packet F L i _ (h _ he.1)
  refine ⟨x, hx, ho, lt_of_lt_of_le ?_ (hb t)⟩
  exact mul_lt_mul_of_pos_right he.2 (sq_pos_of_pos (norm_pos_iff.mpr hx))

end UnifiedTheory.Clay.YangMills.ExternalHeatGap
