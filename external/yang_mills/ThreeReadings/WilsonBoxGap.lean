import WilsonBoxPass
import WilsonFinalGap

/-!
Two ordinary Haar partitions at the beta of the measurement, at fixed
physical sides 2R and 4R. The approximation property has no smallness
condition on either partition. The strict inequality need not have any
fixed slack. All upper bounds on marked data may depend on the probe
and the requested precision.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order) (R : Side)

/-- This calls the upstream partition at a new side, keeping the original beta. -/
def logCube (N p : ℕ) :=
  Real.log (YM.Wilson.partition G (2 * R * C.S.denominator N) (C.beta N p))

def difference (N p : ℕ) :=
  16 * logCube C R N p - logCube C (2*R) N p

/-- A fixed pair of cube sizes, common to all probes. Arbitrarily late
retained periods with arbitrarily late retained meshes at each. -/
def Starts (B : Row) : Prop :=
  ∃ᶠ b : ℕ in atTop, ∃ᶠ i : ℕ in atTop,
    difference C R (f.mesh i) (f.per b) < B.size

def halfPeriod (b : ℕ) := (C.S.period (f.per b)).val / 2

theorem period_eq (b : ℕ) : 2 * halfPeriod C f b = (C.S.period (f.per b)).val := by
  have h := C.S.period_four (f.per b)
  unfold halfPeriod
  omega

theorem large (P : ℕ) : ∀ᶠ u in orderedTail, P ≤ halfPeriod C f u.2.1 := by
  have ht := (C.S.period_strict.tendsto_atTop.comp f.per.cofinal).eventually
    (eventually_ge_atTop (2*P))
  rw [orderedTail, eventually_curry_iff]
  refine Eventually.of_forall fun _ => eventually_curry_iff.mpr ?_
  filter_upwards [ht] with b hb
  refine Eventually.of_forall fun _ => ?_
  change 2*P ≤ (C.S.period (f.per b)).val at hb
  unfold halfPeriod
  omega

/-- Finite approximation only. Arbitrary accuracy in the fixed cube
difference is requested separately at each retained regulator. -/
def Fits : Prop :=
  ∀ (w : Future C.book timeAxis) (ε : ℝ), 0 < ε →
    ∃ M : ℝ, ∀ᶠ u in orderedTail, ∀ η : ℝ, 0 < η →
      ∃ (X : Boxes) (A : Marked X (halfPeriod C f u.2.1)),
        |(16*cube X R.val - cube X (2*R.val)) -
          difference C R (f.mesh u.2.2) (f.per u.2.1)| ≤ η ∧
        repeatNorm A ≤ M ∧ ∀ n, n ≤ 2 → |reading C f w u n - read A n| ≤ ε

theorem frequent {B : Row} (h : Starts C f R B) :
    ∃ᶠ u in orderedTail, difference C R (f.mesh u.2.2) (f.per u.2.1) < B.size := by
  intro hn
  obtain ⟨_,hj⟩ := (eventually_curry_iff.mp hn).exists
  apply h
  exact (eventually_curry_iff.mp hj).mono fun b hb hi => hi hb

theorem comparison (B : Row) (hf : Fits C f R) (h : Starts C f R B)
    (w : Future C.book timeAxis) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ u in orderedTail, changeAt (reading C f w u) 1 ≤
      Real.exp (-mass B R.val) * changeAt (reading C f w u) 0 + ε := by
  have he' : 0 < ε / 5 := by positivity
  obtain ⟨M,hM⟩ := hf w _ he'
  obtain ⟨P,hP⟩ := finite_bound B R.property (M := M) he'
  refine ((frequent C f R h).and_eventually (hM.and (large C f P))).mono ?_
  rintro u ⟨hu,hm,hp⟩
  obtain ⟨X,A,hX,hs,hr⟩ := hm _ (sub_pos.mpr hu)
  have hx : 16*cube X R.val - cube X (2*R.val) ≤ B.size :=
    by linarith only [(abs_le.mp hX).2]
  have hg := hP X _ A (reading C f w u) hp hx hs hr
  rw [show (5:ℝ)*(ε/5) = ε by ring] at hg
  exact hg

variable {S : YM.Table C.book}

theorem to_compare (F : Spec.Final C f S) (B : Row) (hf : Fits C f R) (h : Starts C f R B) :
    Compare C f (mass B R.val) := by
  have ha := mass_pos B R.property
  let V := F.α.room
  let q := Real.exp (-mass B R.val)
  apply (comparison_iff C f V F.room.ordered F.room.kernel.smooth ha).mpr
  apply offFixed_of_triples (step V) (step_symm V) (step_le V) V.GNS.plant V.GNS.dense
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  intro w n
  refine ⟨n,le_rfl,?_⟩
  obtain ⟨v,hv⟩ := shift_vector V w n
  rw [raw_change, raw_change, pow_succ', mul_apply_eq_comp, hv]
  have hc := actual_limit C f V F.room.ordered F.room.kernel.smooth v
  have hh : changeAt (raw (step V) (V.GNS.plant v)) 1 ≤
      q * changeAt (raw (step V) (V.GNS.plant v)) 0 := by
    apply le_of_forall_pos_le_add
    intro ε he
    exact le_of_tendsto_of_tendsto_of_frequently ((hc 1).sub (hc 2))
      ((((hc 0).sub (hc 1)).const_mul q).add_const ε) (comparison C f R B hf h v he)
  rw [raw_change, raw_change, pow_one, pow_zero, one_apply_eq_self] at hh
  exact hh

/-- Conditional theorem for the original physical actor. -/
theorem fixed_pair_gap (F : Spec.Final C f S) (B : Row) (hf : Fits C f R)
    (h : Starts C f R B) : Gapped F.action (mass B R.val) :=
  designated_gap F (mass_pos B R.property) (to_compare C f R F B hf h)

theorem all_phases (F : Spec.Final C f S) (L : EveryPhase.Almanac F) (B : Row)
    (hf : Fits C f R) (h : Starts C f R B) (i : F.α.space.X) :
    Gapped (L.actors i) (mass B R.val) :=
  every_actor F L i (mass_pos B R.property) (to_compare C f R F B hf h)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
