import WilsonFlexibleClock

/-!
The cutoff-dependent rectangle may have any positive even number of ticks
up to the specified physical ceiling. The rate uses just that ceiling.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable (B : Row) (R : Side) (k : ℕ)

def ceilingMass := (2:ℝ)^k * mass B R.val

theorem ceilingMass_pos : 0 < ceilingMass B R k :=
  mul_pos (by positivity) (mass_pos B R.property)

theorem ceiling_absorb {E : ℝ} (h : E < ceilingMass B R k) :
    ∃ j : ℕ, 2 * (B.q ^ (2^k : ℕ)) ^ (2^j : ℕ) <
      B.size * shrink E (R*2^j : Side).val := by
  have hq := q_pos B
  have hs : 0 < shrink E R.val := Real.exp_pos _
  have hr : B.q ^ (2^k : ℕ) < shrink E R.val := by
    unfold ceilingMass mass at h
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0:ℝ) < 2*(R.val:ℝ))] at h
    rw [← Real.log_lt_log_iff (pow_pos hq _) hs, Real.log_pow, shrink, Real.log_exp]
    push_cast
    linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (pow_pos hq _) hs).le ((div_lt_one hs).mpr hr)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show 0 < B.size / 2 from half_pos B.pos)))
  have ha := hj (2^j) (Nat.lt_two_pow_self (n := j)).le
  rw [div_pow, div_lt_div_iff₀ (pow_pos hs _) (by norm_num)] at ha
  refine ⟨j,?_⟩
  rw [shrink_power, mul_comm 2]
  exact ha

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def FlexibleStarts : Prop :=
  ∃ᶠ b : ℕ in atTop, ∃ᶠ i : ℕ in atTop, ∃ m : Side,
    m.val * 2^k ≤ R.val * (C.S.denominator (f.mesh i)).val ∧
    rectLoss G (C.beta (f.mesh i) (f.per b)) 1 m < B.size

theorem flexible_start (h : FlexibleStarts B R k C f)
    {E : ℝ} (he : 0 ≤ E) (hl : E < ceilingMass B R k) :
    ∃ (A : Row) (r : Side), E < mass A r.val ∧ RectStarts A r C f := by
  obtain ⟨j,hj⟩ := ceiling_absorb B R k hl
  let r := R*2^j
  refine ⟨scaled B (shrink E r.val) (Real.exp_pos _) (shrink_le he _), r, ?_, ?_⟩
  · exact lt_of_lt_of_eq (lt_add_of_pos_left _ (mass_pos B r.property))
      (gain B he r.property).symm
  · refine h.mono fun b hb => hb.mono fun i hi => ?_
    obtain ⟨m,hm,h₀⟩ := hi
    exact (haar_before G _ _ R B m h₀ hm j).trans_lt hj

variable {S : YM.Table C.book} (F : Spec.Final C f S)

include F in
theorem flexible_compare (h : FlexibleStarts B R k C f) :
    Compare C f (ceilingMass B R k) := by
  let V := F.α.room
  have hm := ceilingMass_pos B R k
  apply (comparison_iff C f V F.room.ordered F.room.kernel.smooth hm).mpr
  intro x hx
  have hs : Continuous (fun E : ℝ => Real.exp (-E) * ‖x‖^2) := by fun_prop
  have ht : Tendsto (fun E : ℝ => Real.exp (-E) * ‖x‖^2)
      (𝓝[<] (ceilingMass B R k)) (𝓝 (Real.exp (-(ceilingMass B R k)) * ‖x‖^2)) :=
    hs.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hm] with E hE
  obtain ⟨A,r,hr,hh⟩ := flexible_start B R k C f h hE.1.le hE.2
  have ha := pressure_compare C f A r F hh
  have hf := (comparison_iff C f V F.room.ordered F.room.kernel.smooth
    (mass_pos A r.property)).mp ha
  exact (hf x hx).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hr.le)) (sq_nonneg _))

theorem flexible_gap (hs : G.Simple) (h : FlexibleStarts B R k C f) :
    0 < ceilingMass B R k ∧ Gapped F.action (ceilingMass B R k) ∧
      Excited F.action (ceilingMass B R k) := by
  have hp := ceilingMass_pos B R k
  have hg := designated_gap F hp (flexible_compare B R k C f F h)
  exact ⟨hp, hg, excited_of_gapped F hs hg⟩

theorem flexible_phases (L : EveryPhase.Almanac F) (h : FlexibleStarts B R k C f)
    (i : F.α.space.X) : Gapped (L.actors i) (ceilingMass B R k) :=
  every_actor F L i (ceilingMass_pos B R k) (flexible_compare B R k C f F h)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
