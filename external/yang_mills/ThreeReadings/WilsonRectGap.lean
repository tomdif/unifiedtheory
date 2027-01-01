import WilsonCut
import WilsonRectPressure

/-!
From one rectangular pressure test at fixed physical size to the same
mass bound. Taking a limit of rates removes the constant in the estimate
for larger cubes. Every occurrence of the coupling is at the measurement.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.OS YM.Lattice YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology

variable (B : Row) (R : Side)

theorem shrink_power (E : ℝ) (j : ℕ) :
    shrink E (R*2^j : Side).val = shrink E R.val ^ (2^j : ℕ) := by
  unfold shrink
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

theorem shrink_gt {E : ℝ} (h : E < mass B R.val) : B.q < shrink E R.val := by
  rw [mass, lt_div_iff₀ (by positivity : (0:ℝ) < 2*(R.val:ℝ))] at h
  rw [shrink, ← Real.log_lt_log_iff (q_pos B) (Real.exp_pos _), Real.log_exp]
  linarith

theorem absorb {E : ℝ} (h : E < mass B R.val) :
    ∃ j : ℕ, 15 * B.size * B.q ^ (2^(j+1)-1 : ℕ) <
      B.size * shrink E (R*2^(j+1) : Side).val := by
  have hq := q_pos B
  have hs : 0 < shrink E R.val := Real.exp_pos _
  have hr := (div_lt_one hs).mpr (shrink_gt B R h)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hq hs).le hr
  obtain ⟨j,hj⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show 0 < B.q / 15 by positivity)))
  have ha := hj (2^(j+1)) ((Nat.le_succ j).trans (Nat.lt_two_pow_self (n := j+1)).le)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hs _) (by norm_num)] at ha
  refine ⟨j,?_⟩
  rw [shrink_power]
  apply lt_of_mul_lt_mul_right _ hq.le
  have he : B.q ^ (2^(j+1)-1 : ℕ) * B.q = B.q ^ (2^(j+1) : ℕ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
  rw [mul_assoc (15 * B.size), he]
  linarith only [mul_lt_mul_of_pos_left ha B.pos]

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def RectStarts : Prop :=
  ∃ᶠ b : ℕ in atTop, ∃ᶠ i : ℕ in atTop,
    rectLoss G (C.beta (f.mesh i) (f.per b)) (C.S.denominator (f.mesh i)) R < B.size

theorem rect_of_cubes (h : Starts C f R B) : RectStarts B R C f :=
  h.mono fun _ hb => hb.mono fun _ hi => (rectLoss_le _ _ _ _).trans_lt hi

theorem bigger_start (h : RectStarts B R C f) {E : ℝ} (he : 0 ≤ E)
    (hl : E < mass B R.val) : ∃ (D : Row) (r : Side), E < mass D r.val ∧ Starts C f r D := by
  obtain ⟨j,hj⟩ := absorb B R hl
  let r := R*2^(j+1)
  refine ⟨scaled B (shrink E r.val) (Real.exp_pos _) (shrink_le he _), r, ?_, ?_⟩
  · exact lt_of_lt_of_eq (lt_add_of_pos_left _ (mass_pos B r.property))
      (gain B he r.property).symm
  · exact h.mono fun b hb => hb.mono fun i hi =>
      (haar_dyadic G _ _ R B hi j).trans_lt hj

variable {S : YM.Table C.book} (F : Spec.Final C f S)

include F in
theorem rect_compare (hc : Cut C f) (h : RectStarts B R C f) :
    Compare C f (mass B R.val) := by
  let V := F.α.room
  have hm := mass_pos B R.property
  apply (comparison_iff C f V F.room.ordered F.room.kernel.smooth hm).mpr
  intro x hx
  have hs : Continuous (fun E : ℝ => Real.exp (-E) * ‖x‖^2) := by fun_prop
  have ht : Tendsto (fun E : ℝ => Real.exp (-E) * ‖x‖^2)
      (𝓝[<] (mass B R.val)) (𝓝 (Real.exp (-(mass B R.val)) * ‖x‖^2)) :=
    hs.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hm] with E hE
  obtain ⟨D,r,hr,hh⟩ := bigger_start B R C f h hE.1.le hE.2
  have ha := to_compare C f r F D (fits_of_glue C f r F (glue_of_cut C f r hc)) hh
  have hf := (comparison_iff C f V F.room.ordered F.room.kernel.smooth
    (mass_pos D r.property)).mp ha
  exact (hf x hx).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hr.le)) (sq_nonneg _))

theorem rect_gap (hs : G.Simple) (hc : Cut C f) (h : RectStarts B R C f) :
    0 < mass B R.val ∧ Gapped F.action (mass B R.val) ∧ Excited F.action (mass B R.val) := by
  have hp := mass_pos B R.property
  have hg := designated_gap F hp (rect_compare B R C f F hc h)
  exact ⟨hp, hg, excited_of_gapped F hs hg⟩

theorem rect_phases (L : EveryPhase.Almanac F) (hc : Cut C f)
    (h : RectStarts B R C f) (i : F.α.space.X) :
    Gapped (L.actors i) (mass B R.val) :=
  every_actor F L i (mass_pos B R.property) (rect_compare B R C f F hc h)

theorem rect_floor (hc : Cut C f)
    (x : F.action.operators.H) {p : E4} (hp : p ∈ (F.action.momentum.diagonal x).support)
    (hn : p ≠ 0) :
    f.late (fun N b => B.size * shrink (Real.sqrt (Mink.m p)) R.val ≤
      rectLoss G (C.beta N b) (C.S.denominator N) R) := by
  let E := Real.sqrt (Mink.m p)
  have he : 0 ≤ E := Real.sqrt_nonneg _
  let D := scaled B (shrink E R.val) (Real.exp_pos _) (shrink_le he R.val)
  have h : ¬ RectStarts D R C f := by
    intro h
    have ha := mass_pos D R.property
    have hg := designated_gap F ha (rect_compare D R C f F hc h)
    have hb : E < mass D R.val := lt_of_lt_of_eq
      (lt_add_of_pos_left _ (mass_pos B R.property)) (gain B he R.property).symm
    have hm : Mink.m p < mass D R.val^2 := by
      refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hb he (by decide : 2 ≠ 0))
      by_cases hh : 0 ≤ Mink.m p
      · exact (Real.sq_sqrt hh).symm.le
      · exact (le_of_not_ge hh).trans (sq_nonneg _)
    have ho : IsOpen {k : E4 | k ≠ 0 ∧ Mink.m k < mass D R.val^2} :=
      (isClosed_singleton.isOpen_compl).inter (isOpen_lt Mink.cont_m continuous_const)
    exact not_in_open_hole F.action x hp ho hg.2.1 ⟨hn,hm⟩
  simpa only [RectStarts, Filter.Frequently, not_not, not_lt, Order.late] using! h

end UnifiedTheory.Clay.YangMills.WilsonBox
end
