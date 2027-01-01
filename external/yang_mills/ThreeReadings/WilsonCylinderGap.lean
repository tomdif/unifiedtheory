import WilsonCylinderHaar

/-!
A mass floor from three ordinary cylinder partitions. The spatial cube,
clock unit and coupling are exactly those of the Wilson measurements.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

/-- For every smaller exponential rate the dimensionless residual falls
below its exponential on arbitrarily late periods and meshes. -/
def CylinderStarts (a : ℝ) : Prop :=
  ∀ b : ℝ, Real.exp (-a) < b → b < 1 →
    ∃ᶠ v : ℕ in atTop, ∃ᶠ i : ℕ in atTop, ∃ d : ℕ, 0 < d ∧
      cylinderAt C f v i d ≤ (b ^ halfPeriod C f v)^2

theorem cylinder_small {a : ℝ} (h : CylinderStarts C f a)
    {q : ℝ} (hq : Real.exp (-a) < q) (hu : q < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ u in orderedTail, ∃ d : ℕ, 0 < d ∧
      (1+(q^halfPeriod C f u.2.1)⁻¹) * Real.sqrt (cylinderAt C f u.2.1 u.2.2 d) < ε := by
  obtain ⟨b,hb,hbq⟩ := exists_between hq
  have h₁ : 0 < b := (Real.exp_pos _).trans hb
  have h₂ : 0 < q := h₁.trans hbq
  have hv : ∃ᶠ u in orderedTail, ∃ d : ℕ, 0 < d ∧
      cylinderAt C f u.2.1 u.2.2 d ≤ (b ^ halfPeriod C f u.2.1)^2 := by
    intro hn
    obtain ⟨_,hj⟩ := (eventually_curry_iff.mp hn).exists
    apply h b hb (hbq.trans hu)
    exact (eventually_curry_iff.mp hj).mono fun v hv hi => hi hv
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁.le (hbq.trans hu)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h₁ h₂).le ((div_lt_one h₂).mpr hbq))
  rw [zero_add] at ht
  obtain ⟨P,hP⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  refine (hv.and_eventually (large C f P)).mono ?_
  rintro u ⟨⟨d,hd,hc⟩,hp⟩
  refine ⟨d,hd,?_⟩
  have hs := (Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (pow_nonneg h₁.le _))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  simpa only [add_mul,one_mul,← div_eq_inv_mul,div_pow] using hP _ hp

variable {S : YM.Table C.book} (F : Spec.Final C f S)

theorem cylinder_word {a : ℝ} (h : CylinderStarts C f a) (w : Future C.book timeAxis)
    {q : ℝ} (hl : Real.exp (-a) < q) (hu : q < 1) :
    changeAt (wordSequence C f F w) 1 ≤ q * changeAt (wordSequence C f F w) 0 := by
  have hq := (Real.exp_pos _).trans hl
  obtain ⟨M,hM,hfit⟩ := moment_window C f F w
  apply le_of_forall_pos_le_add
  intro ε he
  have hh := cylinder_small C f h hl hu (show 0 < ε/5/M by positivity)
  obtain ⟨u,⟨d,hd,hc⟩,hv⟩ := (hh.and_eventually (hfit 2 (ε/5) (by positivity))).exists
  let p := halfPeriod C f u.2.1
  have ht := (measurement_spread C f u d).sqrt.const_mul (1+(q^p)⁻¹)
  obtain ⟨l,⟨A,hm,hr⟩,hs⟩ := (hv.and (ht.eventually (gt_mem_nhds hc))).exists
  let X := (comparisons C f u l).atSide p p p
  have hf : changeAt (read A) 1 - q * changeAt (read A) 0 ≤ ε / 5 := by
    have hh' : (1+(q^p)⁻¹) * Real.sqrt (spreadLoss X p d) < ε/5/M := hs
    apply (cylinder_three X p d A.F A.W hq hu hd).trans
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans ((lt_div_iff₀ hM).mp hh').le
  have h₀ := (abs_lt.mp (hr 0 (by decide))).2
  have h₁ := (abs_lt.mp (hr 1 (by decide))).1
  have h₂ := (abs_lt.mp (hr 2 (by decide))).2
  unfold changeAt at hf ⊢
  linarith only [hf,h₁,h₂,mul_lt_mul_of_pos_left h₀ hq,
    mul_lt_mul_of_pos_left h₁ hq,mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ ε/5) hu.le]

include F in
theorem cylinder_compare {a : ℝ} (ha : 0 < a) (h : CylinderStarts C f a) :
    Compare C f a := by
  let V := F.α.room
  let q := Real.exp (-a)
  have hu : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  apply (comparison_iff C f V F.room.ordered F.room.kernel.smooth ha).mpr
  apply offFixed_of_triples (WilsonPhaseTransfer.step V) (step_symm V) (step_le V)
    V.GNS.plant V.GNS.dense (Real.exp_pos _) hu
  intro w n
  refine ⟨n,le_rfl,?_⟩
  obtain ⟨v,hv⟩ := shift_vector V w n
  rw [raw_change, raw_change, pow_succ', mul_apply_eq_comp, hv]
  have hh : changeAt (wordSequence C f F v) 1 ≤ q * changeAt (wordSequence C f F v) 0 := by
    have ht : Tendsto (fun r : ℝ => r * changeAt (wordSequence C f F v) 0) (𝓝[>] q)
        (𝓝 (q * changeAt (wordSequence C f F v) 0)) :=
      (continuous_id.mul continuous_const).continuousWithinAt
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT hu] with r hr
    exact cylinder_word C f F h v hr.1 hr.2
  rw [wordSequence,raw_change,raw_change,pow_one,pow_zero,one_apply_eq_self] at hh
  exact hh

theorem cylinder_gap (hs : G.Simple) {a : ℝ} (ha : 0 < a) (h : CylinderStarts C f a) :
    Gapped F.action a ∧ Excited F.action a := by
  have hg := designated_gap F ha (cylinder_compare C f F ha h)
  exact ⟨hg,excited_of_gapped F hs hg⟩

theorem cylinder_phases (L : EveryPhase.Almanac F) {a : ℝ} (ha : 0 < a)
    (h : CylinderStarts C f a) (i : F.α.space.X) : Gapped (L.actors i) a :=
  every_actor F L i ha (cylinder_compare C f F ha h)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
