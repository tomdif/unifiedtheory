import WilsonMassExclusion

/-!
A separate test for at least one phase. It uses only products and moments
in the original ground algebra. Different finite tests may have different
optimizers. A single common phase must pass in the limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Analysis YM.Word Filter MeasureTheory
open WilsonThreeReadings
open scoped NNReal Topology InnerProductSpace

section Moment
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Odd moments cannot conceal a negative value of large magnitude. -/
theorem reaches_ceiling [Nonempty X] {f : X → ℝ} (hf : Continuous f)
    {M : ℝ} (hm : 0 < M) (hu : ∀ x, f x ≤ M)
    (ht : ∀ t : ℝ, 0 < t → t < M → ∃ n : ℕ, Odd n ∧ t^n < ∫ x, f x^n ∂μ) :
    ∃ x, f x = M := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  refine ⟨x, (hu x).eq_or_lt.resolve_right fun hl => ?_⟩
  obtain ⟨t,ht₁,ht₂⟩ := exists_between (max_lt hl hm)
  obtain ⟨n, hn, hc⟩ := ht t ((le_max_right ..).trans_lt ht₁) ht₂
  apply hc.not_ge
  have hi : Integrable (fun x => f x ^ n) μ := (hf.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hk : ∀ y, f y ^ n ≤ t ^ n := fun y =>
    hn.pow_le_pow.mpr ((hx (Set.mem_univ y)).trans ((le_max_left ..).trans ht₁.le))
  simpa using integral_mono hi (integrable_const (t ^ n)) hk

/-- A neighborhood of a maximizing phase has positive measure even when
that phase has weight zero. This gives the reverse implication. -/
theorem high_moment [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (x : X) {t : ℝ} (ht : 0 < t) (hh : t < f x) :
    ∃ n : ℕ, Odd n ∧ t^n < ∫ y, f y^n ∂μ := by
  obtain ⟨b,hb,hx⟩ := exists_between hh
  let s := {y | b < f y}
  have hs : IsOpen s := isOpen_lt continuous_const hf
  have hp : 0 < μ.real s :=
    ENNReal.toReal_pos (hs.measure_pos μ (Set.nonempty_of_mem hx)).ne' (measure_ne_top _ _)
  have hb' := ht.trans hb
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ht hb').le
    ((div_lt_one hb').mpr hb)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hp))
  let n := 2*N+1
  refine ⟨n,⟨N,rfl⟩,?_⟩
  have hpow : t^n < μ.real s * b^n := by
    rw [← div_lt_iff₀ (pow_pos hb' _), ← div_pow]
    exact hN n (by unfold n; omega)
  have hi : Integrable (fun y => f y ^ n) μ := (hf.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hlow : ∀ y, s.indicator (fun _ => b^n) y ≤ f y^n := by
    intro y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      exact pow_le_pow_left₀ hb'.le (le_of_lt hy) _
    rw [Set.indicator_of_notMem hy]
    exact pow_nonneg (hn y) _
  have h := integral_mono ((integrable_const _).indicator hs.measurableSet) hi hlow
  rw [integral_indicator hs.measurableSet, setIntegral_const, smul_eq_mul] at h
  exact hpow.trans_le h
end Moment

variable {G : YM.Gauge} {L : YM.Register G} {S : YM.Table L}
    {V : Chamber S timeAxis} (P : Spread V)
    (R : P.Resolution)

section Batch
variable {W : Type*} (D : W → P.algebra) (s : Finset W) (c : W → ℂ)

def trial (M : ℝ) : P.algebra :=
  (M : ℂ) • (1 : P.algebra) -
    ∑ w ∈ s, star (D w - c w • (1 : P.algebra)) * (D w - c w • (1 : P.algebra))

def cost (x : R.X) : ℝ := ∑ w ∈ s, ‖R.character x (D w) - c w‖ ^ 2

theorem cost_cont (hr : R.Out) : Continuous (cost P R D s c) := by
  exact continuous_finsetSum _ fun w _ => ((hr.weak (D w)).sub continuous_const).norm.pow 2

theorem trial_value (M : ℝ) (x : R.X) :
    R.character x (trial P D s c M) = ↑(M - cost P R D s c x) := by
  simp only [trial, cost, map_sub, map_smul, smul_eq_mul, map_one, mul_one, map_sum,
    map_mul, map_star, Complex.star_def, Complex.ofReal_sub, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [← map_sub, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

def vacuumMoment (B : P.algebra) (n : ℕ) :=
  (inner ℂ V.omega0 ((B ^ n).val V.omega0)).re

theorem moment_value (hr : R.Out) (M : ℝ) (n : ℕ) :
    vacuumMoment P (trial P D s c M) n =
      ∫ x, (M - cost P R D s c x)^n ∂R.μ := by
  have he (x : R.X) :
      R.character x ((trial P D s c M)^n) = ↑((M - cost P R D s c x)^n) := by
    rw [map_pow, trial_value, Complex.ofReal_pow]
  unfold vacuumMoment
  rw [← hr.ground]
  simp_rw [he]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- A finite set of observables admits simultaneous targets in the
closed right half-plane. This test refers only to the original ground
algebra and its distinguished vector. -/
def JointTest : Prop :=
  ∀ s : Finset W, ∃ (c : W → ℂ) (M : ℝ), 0 < M ∧ (∀ w ∈ s, 0 ≤ (c w).re) ∧
    ∀ t : ℝ, 0 < t → t < M → ∃ n : ℕ, Odd n ∧
      t^n < vacuumMoment P (trial P D s c M) n

theorem one_character (hr : R.Out) (ht : JointTest P D) :
    ∃ i : R.X, ∀ w, 0 ≤ (R.character i (D w)).re := by
  letI := hr.normalized
  letI : Nonempty R.X := MeasureTheory.nonempty_of_isProbabilityMeasure R.μ
  let t := fun w => {i | 0 ≤ (R.character i (D w)).re}
  have hc (w) : IsClosed (t w) := isClosed_le continuous_const
    (Complex.continuous_re.comp (hr.weak _))
  suffices (⋂ w, t w).Nonempty by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,Set.mem_iInter.mp hx⟩
  apply CompactSpace.iInter_nonempty hc
  intro a
  obtain ⟨b,M,hm,hb,h⟩ := ht a
  simp_rw [moment_value P R D a b hr] at h
  obtain ⟨x,hx⟩ := reaches_ceiling (μ := R.μ)
    (continuous_const.sub (cost_cont P R D a b hr)) hm
    (fun i => sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h
  have hz : cost P R D a b x = 0 := sub_eq_self.mp hx
  unfold cost at hz
  refine ⟨x,Set.mem_iInter.mpr fun w => Set.mem_iInter.mpr fun hw => ?_⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz w hw
  have h₁ : R.character x (D w) = b w :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  change 0 ≤ (R.character x (D w)).re
  rw [h₁]
  exact hb w hw

theorem joint_iff (hr : R.Out) :
    JointTest P D ↔ ∃ i : R.X, ∀ w, 0 ≤ (R.character i (D w)).re := by
  refine ⟨one_character P R D hr, ?_⟩
  rintro ⟨i,hi⟩ a
  letI := hr.normalized
  letI := hr.support
  let b : W → ℂ := fun w => R.character i (D w)
  have hc := cost_cont P R D a b hr
  obtain ⟨y,-,hy⟩ := isCompact_univ.exists_isMaxOn (Set.nonempty_of_mem (Set.mem_univ i))
    hc.continuousOn
  let M := cost P R D a b y + 1
  have hm (z) : cost P R D a b z < M :=
    (hy (Set.mem_univ z)).trans_lt (lt_add_one _)
  have hz : cost P R D a b i = 0 := by simp [cost,b]
  refine ⟨b,M,hz ▸ hm i, fun w _ => hi w, ?_⟩
  intro t ht h
  simp_rw [moment_value P R D a b hr]
  exact high_moment (μ := R.μ) (continuous_const.sub hc)
    (fun z => sub_nonneg.mpr (hm z).le) i ht (by change t < M - cost P R D a b i; rwa [hz, sub_zero])
end Batch

def capture (w : Future L timeAxis) := square P w (fits w).choose_spec

def margin (q : ℝ) (w : Future L timeAxis) : P.algebra :=
  let a := travel w (1/2)
  let b := travel a (1/2)
  (q : ℂ) • (capture P w - capture P a) - (capture P a - capture P b)

theorem margin_value {T : YM.Table L} (Y : Chamber T timeAxis) (i : R.X)
    (hi : R.receives T i) (q : ℝ) (w : Future L timeAxis) :
    (R.character i (margin P q w)).re =
    q * loss (step Y) (Y.GNS.plant w) - loss (step Y) (step Y (Y.GNS.plant w)) := by
  simp only [margin, capture, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, square_character P R i Y hi,
    Y.atBirth, loss]

/-- In particular we can test existence of a gapped character without
requiring any gap for the whole unselected space. -/
theorem one_phase_iff (T : R.X → YM.Table L) (Y : ∀ i, Chamber (T i) timeAxis)
    (hr : R.Out) (hi : ∀ i, R.receives (T i) i) {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    JointTest P (margin P q) ↔ ∃ i, OffFixed (step (Y i)) q := by
  rw [joint_iff P R _ hr]
  apply exists_congr
  intro i
  constructor
  · intro h
    apply offFixed_of_triples (step (Y i)) (step_symm (Y i)) (step_le (Y i))
      (Y i).GNS.plant (Y i).GNS.dense hq hu
    intro w n
    refine ⟨n,le_rfl,?_⟩
    obtain ⟨v,hv⟩ := shift_vector (Y i) w n
    rw [raw_change, raw_change, pow_succ', mul_apply_eq_comp, hv]
    have ht := h v
    rw [margin_value P R (Y i) i (hi i)] at ht
    exact sub_nonneg.mp ht
  · intro h w
    rw [margin_value P R (Y i) i (hi i)]
    exact sub_nonneg.mpr (step_of_offFixed _ (step_symm (Y i)) hq hu.le h _)

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
