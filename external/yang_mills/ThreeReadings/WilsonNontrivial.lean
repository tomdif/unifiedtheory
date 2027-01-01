import WilsonFinalGap
import YM.Push.STRESS_FLUX.FreeTests
import YM.TraceExtension.WilsonTrace

/-!
The free rank calculation forces a nontrivial centered field. Faithfulness
and the zero-energy projection then give a positive-energy support point
in the designated actor. No mass bound or extra signal assumption is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
noncomputable section

namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.Boundary YM.EveryPhase YM.OS YM.StressFlux
open MeasureTheory
open WilsonThreeReadings
open scoped InnerProductSpace

variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order}
    {S : YM.Table C.book}

theorem free_not_one_generator (hG : G.Simple) (L : YM.Register G)
    (z : (Climb.Bel L).Field 4) :
    ¬ ∀ v : (Climb.Bel L).Field 4, ∃ c : ℂ, v = c • z := by
  let w : Coeff := ![1,0,0,1]
  let M := material (Climb.Bel L) w
  let ℓ : (Climb.Bel L).Field 4 → ℂ :=
    TraceExtension.euclideanVEV (Climb.Bel L) (Climb.Bel L)
  have hℓ : IsLinearMap ℂ ℓ := TraceExtension.vev_linear
  have h₁ : ℓ (M 0 0) = 1 := by
    change oneStress (Climb.Bel L) (material (Climb.Bel L) w) 0 0 0 = 1
    simpa [w] using oneStress_formula (L := L) w 0 0 0
  have h₀ : ℓ (M 0 1) = 0 := by
    change oneStress (Climb.Bel L) (material (Climb.Bel L) w) 0 0 1 = 0
    rw [oneStress_formula, if_neg (by decide : (0 : Axis) ≠ 1)]
  have hv : M 0 1 ≠ 0 := by
    intro hz
    change material (Climb.Bel L) w 0 1 = 0 at hz
    have e := (vacuum_tests (L := L) w).2.2
    rw [signal, hz, quad_test_zero] at e
    have hh := (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp e.symm)).resolve_left
      (factor_ne hG)
    norm_num [w] at hh
    exact one_ne_zero (α := ℝ) hh
  intro h
  obtain ⟨b,hb⟩ := h (M 0 1)
  have hn : b ≠ 0 := fun e => hv (hb.trans (by rw [e, zero_smul]))
  rw [hb, hℓ.map_smul, smul_eq_mul] at h₀
  have hz : ℓ z = 0 := (mul_eq_zero.mp h₀).resolve_left hn
  obtain ⟨a,ha⟩ := h (M 0 0)
  rw [ha, hℓ.map_smul, hz, smul_zero] at h₁
  exact zero_ne_one h₁

theorem nonzero_center_label (F : Spec.Final C f S) (hG : G.Simple) :
    ∃ v : S.Field 4, TraceExtension.centerIn S (TraceExtension.selected F) v ≠ 0 := by
  obtain ⟨_,hr⟩ := F.phase.transport.comparator
  obtain ⟨e,_,_⟩ := hr 4
  by_contra! h
  apply free_not_one_generator hG C.book (e (S.unit 4))
  intro v
  have hz := h (e.symm v)
  unfold TraceExtension.centerIn at hz
  have he := congrArg e (sub_eq_zero.mp hz)
  rw [e.apply_symm_apply, map_smul] at he
  exact ⟨_, he⟩

theorem moving_vector (F : Spec.Final C f S) (hG : G.Simple) :
    ∃ x : F.action.operators.H, F.action.momentum.region zeroE x ≠ x := by
  obtain ⟨v,hv⟩ := nonzero_center_label F hG
  let b := TraceExtension.centerIn S (TraceExtension.selected F) v
  have hb : S.pin 4 b ≠ 0 :=
    fun h => hv ((S.pin_inj 4) (h.trans (map_zero (S.pin 4)).symm))
  obtain ⟨φ,hφ⟩ := F.realization.qt.faithful _ hb
  let D := F.action.operators
  let A := D.field (S.pin 4 b) φ
  have hc : inner ℂ D.vacuum (A D.omega).val = 0 :=
    TraceExtension.vev_boundary F.action
      (TraceExtension.selected_hierarchy F) (TraceExtension.selected_respects F)
      F.realization.chosen F.realization.qt v φ
  obtain ⟨L⟩ := EveryPhase.almanac F
  have hp : ∀ x : F.action.operators.H, F.action.momentum.region zeroE x =
      inner ℂ F.action.operators.vacuum x • F.action.operators.vacuum := by
    rw [← L.baseR]
    exact EveryPhase.all_plant L F.α.atPoint
  by_contra! h
  have line (x : D.domain) : x = inner ℂ D.vacuum x.val • D.omega := by
    apply Subtype.ext
    change x.val = inner ℂ D.vacuum x.val • D.vacuum
    exact (h x.val).symm.trans (hp x.val)
  have hΩ : A D.omega = 0 :=
    (line (A D.omega)).trans (by rw [hc,zero_smul])
  apply hφ
  change A = 0
  apply LinearMap.ext
  intro x
  change A x = 0
  rw [line x, map_smul, hΩ, smul_zero]

theorem physical_positive_support (F : Spec.Final C f S) (hG : G.Simple) :
    ∃ x : F.action.operators.H, ∃ p ∈ (F.action.momentum.diagonal x).support,
      0 < p timeAxis := by
  obtain ⟨y,hy⟩ := moving_vector F hG
  let P := F.action.momentum
  let x := y - P.region zeroE y
  have hx : x ≠ 0 := fun he => hy (sub_eq_zero.mp he).symm
  have h₀ : P.diagonal x zeroE = 0 := by
    apply (P.null_pair zeroE_m x).mpr
    unfold x
    rw [map_sub, P.idempotent zeroE_m, sub_self]
  have hc : P.diagonal x Mink.coneᶜ = 0 := by
    apply (P.null_pair Mink.closed_cone.isOpen_compl.measurableSet x).mpr
    have hf : P.region Mink.coneᶜ = 0 := F.realization.qt.forward
    rw [hf]; rfl
  refine ⟨x,?_⟩
  by_contra! hn
  have hm : P.diagonal x Set.univ = 0 := by
    apply measure_mono_null _ (measure_union_null (measure_union_null h₀ hc)
      (Measure.measure_compl_support (μ := P.diagonal x)))
    intro p _
    by_cases hs : p ∈ (P.diagonal x).support
    · by_cases hcone : p ∈ Mink.cone
      · exact Or.inl (Or.inl (le_antisymm (hn p hs) ((Mink.cone_self p).mp hcone).1))
      · exact Or.inl (Or.inr hcone)
    · exact Or.inr hs
  have hz := (P.null_pair MeasurableSet.univ x).mp hm
  rw [P.all] at hz
  exact hx hz

theorem not_in_open_hole (X : Wightman S)
    (x : X.operators.H) {p : E4} (hp : p ∈ (X.momentum.diagonal x).support)
    {U : Set E4} (ho : IsOpen U) (hz : X.momentum.region U = 0) :
    p ∉ U := by
  intro h
  have hm := (Measure.mem_support_iff_forall p).mp hp _ (ho.mem_nhds h)
  exact hm.ne' ((X.momentum.null_pair ho.measurableSet x).mpr (by rw [hz]; rfl))

theorem avoids_band (X : Wightman S)
    (x : X.operators.H) {p : E4} (hp : p ∈ (X.momentum.diagonal x).support)
    {a : ℝ} (hg : Gapped X a) : p ∉ band a := by
  have ht : Continuous (fun p : E4 => p timeAxis) := by fun_prop
  have ho : IsOpen (band a) :=
    (isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)
  exact not_in_open_hole X x hp ho hg.1

theorem excited_of_gapped (F : Spec.Final C f S) (hG : G.Simple)
    {a : ℝ} (hg : Gapped F.action a) : Excited F.action a := by
  obtain ⟨x,p,hp,ht⟩ := physical_positive_support F hG
  have hn : p ≠ 0 := fun he => ht.ne' (by rw [he]; rfl)
  have ho : IsOpen {q : E4 | q ≠ 0 ∧ Mink.m q < a^2} :=
    (show IsOpen {q : E4 | q ≠ 0} from isClosed_singleton.isOpen_compl).inter
      (isOpen_lt Mink.cont_m continuous_const)
  exact ⟨x,p,hp,
    le_of_not_gt (fun h => avoids_band F.action x hp hg ⟨ht,h⟩),
    le_of_not_gt (fun h => not_in_open_hole F.action x hp ho hg.2.1 ⟨hn,h⟩)⟩

theorem one_phase_excited (F : Spec.Final C f S) (hG : G.Simple)
    {a : ℝ} (ha : 0 < a) (ht : OnePhase F a) :
    ∃ F' : Spec.Final C f S, F'.sector = F.sector ∧
      Gapped F'.action a ∧ Excited F'.action a := by
  obtain ⟨F',hs,hg⟩ := one_phase_gap F ha ht
  exact ⟨F',hs,hg,excited_of_gapped F' hG hg⟩

theorem strict_unselected_drop (F : Spec.Final C f S) (hG : G.Simple) :
    ∃ w : Future C.book timeAxis,
      0 < loss (step F.α.room) (F.α.room.GNS.plant w) := by
  obtain ⟨x,p,hp,ht⟩ := physical_positive_support F hG
  let a := p timeAxis + 1
  have ha : 0 < a := add_pos ht zero_lt_one
  by_contra! h
  let V := F.α.room
  have hc : Compare C f a := by
    apply (comparison_iff C f V F.room.ordered F.room.kernel.smooth ha).mpr
    apply offFixed_of_triples (step V) (step_symm V) (step_le V)
      V.GNS.plant V.GNS.dense (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
    intro w n
    refine ⟨n,le_rfl,?_⟩
    obtain ⟨v,hv⟩ := shift_vector V w (n+1)
    rw [raw_change, raw_change, hv]
    exact (h v).trans (mul_nonneg (Real.exp_pos _).le
      (loss_nonneg (step V) (step_le V) _))
  exact avoids_band F.action x hp (designated_gap F ha hc)
    ⟨ht,lt_add_of_pos_right _ zero_lt_one⟩

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
