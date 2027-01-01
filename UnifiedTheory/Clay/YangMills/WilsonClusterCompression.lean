/- Two-sided operator control when all sufficiently large high-defect
clusters are removed. The cutoff covers every spatial root, retains the
actual Wilson ground law, and is one on each excluded configuration.
The retained operator still has no proved uniform excited contraction. -/
import UnifiedTheory.Clay.YangMills.WilsonConnectedWeakCoupling
import UnifiedTheory.Clay.YangMills.WilsonVacuumCompression

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonClusterCompression
noncomputable section
open MeasureTheory WilsonTimeSlab WilsonSlabOperator WilsonGroundHeatBath
open WilsonPhysicalVariance WilsonHighFieldDecay WilsonHighFieldReduction
open WilsonLowFieldCompression WilsonCoverContraction CompactDensityEntropy
open SpatialPlaquetteCutGeometry WilsonGroundSlabEnergy WilsonClusterSourceDecay
open WilsonConnectedActivity

variable (n : ℕ) [NeZero n]

/-- Output suppression also controls input suppression, without requiring
that the cutoff equal one on the input. -/
theorem input_of_output (β : ℝ) (hβ : 0 ≤ β) (χ : C(Slice n, ℝ))
    (q : ℝ) (hq : 0 ≤ q)
    (hout : ∀ g, mass n β hβ (χ * step n β hβ g) ≤ q * mass n β hβ g)
    (f : C(Slice n, ℝ)) :
    mass n β hβ (step n β hβ (χ * f)) ≤ q * mass n β hβ f := by
  let k := step n β hβ (χ * f)
  have hid : pairing n β hβ f (χ * step n β hβ k) = mass n β hβ k := by
    calc
      _ = pairing n β hβ (χ * f) (step n β hβ k) := by
        unfold pairing
        apply integral_congr_ae
        filter_upwards with u
        simp only [ContinuousMap.mul_apply]
        ring
      _ = _ := by rw [pairing_step]; exact pairing_self n β hβ k
  have hc := pairing_sq n β hβ f (χ * step n β hβ k)
  rw [hid] at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_left (hout k) (mass_nonneg n β hβ f))
  by_cases hz : mass n β hβ k = 0
  · change mass n β hβ k ≤ _
    rw [hz]
    exact mul_nonneg hq (mass_nonneg n β hβ f)
  · have hp := lt_of_le_of_ne (mass_nonneg n β hβ k) (Ne.symm hz)
    change mass n β hβ k ≤ _
    nlinarith

/-- A bound for the actual localized output gives a bound for the difference
between the original step P and (1-chi) P (1-chi), on every input. -/
theorem compression_of_output (β : ℝ) (hβ : 0 ≤ β) (χ : C(Slice n, ℝ))
    (hχ : ∀ u, χ u ∈ Set.Icc 0 1) (q : ℝ) (hq : 0 ≤ q)
    (hout : ∀ g, mass n β hβ (χ * step n β hβ g) ≤ q * mass n β hβ g)
    (f : C(Slice n, ℝ)) :
    mass n β hβ (step n β hβ f - (1 - χ) * step n β hβ ((1 - χ) * f)) ≤
      4 * q * mass n β hβ f := by
  have hL : ∀ u, (1 - χ) u ∈ Set.Icc 0 1 := by
    intro u
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Set.mem_Icc]
    have hh := hχ u
    constructor <;> linarith [hh.1,hh.2]
  have he : step n β hβ f - (1 - χ) * step n β hβ ((1 - χ) * f) =
      χ * step n β hβ f + (1 - χ) * step n β hβ (χ * f) := by
    rw [show (1 - χ) * f = f - χ * f by ring, step_sub]
    ring
  rw [he]
  have ha := mass_add_le n β hβ (χ * step n β hβ f) ((1 - χ) * step n β hβ (χ * f))
  have hb := hout f
  have hc := (cutoff_mass_le n β hβ (1 - χ) (step n β hβ (χ * f)) hL).trans
    (input_of_output n β hβ χ q hq hout f)
  nlinarith

abbrev PatternIndex (m : ℕ) :=
  (p : Plaquette (2 * n)) × WilsonConnectedSource.PatternIndex n p m

def patterns (m : ℕ) (i : PatternIndex n m) : Finset (Plaquette (2 * n)) :=
  WilsonConnectedSource.patterns n i.1 m i.2

/-- One continuous cutoff for large clusters anywhere in the spatial box. -/
def cutoff (m : ℕ) (R : ℝ) : C(Slice (2 * (2 * n)), ℝ) :=
  total (2 * (2 * n)) (WilsonPatchCover.cover (2 * n) (patterns n m) (fun _ => R))

theorem cutoff_range (m : ℕ) (R : ℝ) (u : Slice (2 * (2 * n))) :
    cutoff n m R u ∈ Set.Icc 0 1 :=
  total_range _ _ (CompactCutoffCover.sum_square_le _) u

/-- Every rooted cluster event is removed; the root is not fixed in advance. -/
theorem cutoff_one (m : ℕ) (R : ℝ) (hR : 0 < R) (u : Slice (2 * (2 * n)))
    (h : ∃ p, u ∈ WilsonConnectedSource.event n p m R) : cutoff n m R u = 1 := by
  obtain ⟨p, i, hi⟩ := h
  rw [cutoff, total_apply]
  exact WilsonPatchCover.cover_one (2 * n) (patterns n m) (fun _ => R) (fun _ => hR) u
    ⟨⟨p,i⟩,hi⟩

/-- The cluster removal respects the physical gauge-invariant sector. -/
theorem cutoff_gauge (m : ℕ) (R : ℝ) (h : SliceGauge (2 * (2 * n)) Q)
    (u : Slice (2 * (2 * n))) : cutoff n m R (gaugeSlice h u) = cutoff n m R u := by
  rw [cutoff, total_apply, total_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply CompactCutoffCover.weight_eq_of_values
  intro j
  simp only [WilsonPatchSourceTail.cutoff, ContinuousMap.prod_apply]
  apply Finset.prod_congr rfl
  intro p _
  simp only [WilsonPlaquetteColumnTail.cutoff, ContinuousMap.coe_mk,
    SpatialWilsonPlaquetteKernels.defect, WilsonSlabGauge.spatialHolonomy_gauge]
  rw [WilsonSingleLinkStaples.character_classFunction (h p.1) _]

def activity (m : ℕ) (β R : ℝ) : ℝ :=
  (Fintype.card (Plaquette (2 * n)) : ℝ) * budget (rate β R) m

theorem all_activity_bound (m : ℕ) (hm : 0 < m) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsmall : 256 * ρ < 1) :
    (∑ i : PatternIndex n m, ρ ^ (patterns n m i).card) ≤
      (Fintype.card (Plaquette (2 * n)) : ℝ) * budget ρ m := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ p : Plaquette (2 * n), budget ρ m :=
      Finset.sum_le_sum (fun p _ => WilsonConnectedSource.activity_bound n p m hm ρ hρ hsmall)
    _ = _ := by simp

theorem cutoff_output (m : ℕ) (hm : 0 < m) (β : ℝ) (hβ : 0 < β)
    (R : ℝ) (hmargin : 96 * envelope β ≤ R) (hR : 0 < R) (hsmall : 256 * rate β R < 1)
    (f : C(Slice (2 * (2 * n)), ℝ)) :
    mass (2 * (2 * n)) β hβ.le (cutoff n m R * step (2 * (2 * n)) β hβ.le f) ≤
      activity n m β R * mass (2 * (2 * n)) β hβ.le f := by
  apply (total_mass_le _ β hβ.le _ (CompactCutoffCover.sum_square_le _)
    (step (2 * (2 * n)) β hβ.le f)).trans
  exact (WilsonClusterCover.joint_output n β hβ (patterns n m) (fun _ => R)
    (fun _ => hmargin) (fun _ => hR) f).trans
      (mul_le_mul_of_nonneg_right (all_activity_bound n m hm _ (rate_pos β R).le hsmall)
        (mass_nonneg _ β hβ.le f))

/-- Explicit all-root operator error, with volume entering only through the
root count and cluster size supplying exponential suppression. -/
theorem weak_coupling_compression (m : ℕ) (hm : 0 < m) (β : ℝ) (hβ : 256 ≤ β)
    (f : C(Slice (2 * (2 * n)), ℝ)) :
    let χ := cutoff n m (WilsonClusterActivity.threshold β)
    mass (2 * (2 * n)) β (by linarith) (step (2 * (2 * n)) β (by linarith) f -
      (1 - χ) * step (2 * (2 * n)) β (by linarith) ((1 - χ) * f)) ≤
        (8 * (Fintype.card (Plaquette (2 * n)) : ℝ) / (2 * β + 5)) *
          (1 / 2 : ℝ) ^ (m - 1) * mass (2 * (2 * n)) β (by linarith) f := by
  have hb : 0 < β := by linarith
  let R := WilsonClusterActivity.threshold β
  have hmarg := WilsonClusterActivity.threshold_margin β hb
  have hR := WilsonClusterActivity.threshold_pos β hb
  have hsmall : 256 * rate β R < 1 := by linarith [WilsonConnectedWeakCoupling.rate_half β hβ]
  have hnonneg : 0 ≤ activity n m β R := by
    unfold activity budget
    have hd : 0 < 1 - 256 * rate β R := by linarith
    have hp := rate_pos β R
    positivity
  have hh := compression_of_output (2 * (2 * n)) β hb.le (cutoff n m R)
    (cutoff_range n m R) (activity n m β R) hnonneg
    (cutoff_output n m hm β hb R hmarg hR hsmall) f
  have ha := mul_le_mul_of_nonneg_left (WilsonConnectedWeakCoupling.budget_bound β hβ m)
    (show 0 ≤ (Fintype.card (Plaquette (2 * n)) : ℝ) by positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4))
    (mass_nonneg (2 * (2 * n)) β hb.le f)
  apply hh.trans
  convert hc using 1
  dsimp [activity,R]
  ring

/-- The same cluster error after exact vacuum removal on both sides.
Its input size is variance, so unbounded means are harmless. -/
theorem weak_coupling_excited_compression (m : ℕ) (hm : 0 < m) (β : ℝ) (hβ : 256 ≤ β)
    (f : C(Slice (2 * (2 * n)), ℝ)) :
    let χ := cutoff n m (WilsonClusterActivity.threshold β)
    let cf := WilsonVacuumCompression.center (2 * (2 * n)) β (by linarith) f
    mass (2 * (2 * n)) β (by linarith) (step (2 * (2 * n)) β (by linarith) cf -
      WilsonVacuumCompression.center (2 * (2 * n)) β (by linarith)
        ((1 - χ) * step (2 * (2 * n)) β (by linarith) ((1 - χ) * cf))) ≤
      (8 * (Fintype.card (Plaquette (2 * n)) : ℝ) / (2 * β + 5)) *
        (1 / 2 : ℝ) ^ (m - 1) * mass (2 * (2 * n)) β (by linarith) cf := by
  intro χ cf
  have hz : WilsonVacuumCompression.mean (2 * (2 * n)) β (by linarith)
      (step (2 * (2 * n)) β (by linarith) cf) = 0 := by
    exact (WilsonPhysicalVariance.stationary_mean (2 * (2 * n)) β (by linarith) cf).trans
      (WilsonVacuumCompression.center_mean (2 * (2 * n)) β (by linarith) f)
  have he : step (2 * (2 * n)) β (by linarith) cf -
      WilsonVacuumCompression.center (2 * (2 * n)) β (by linarith)
        ((1 - χ) * step (2 * (2 * n)) β (by linarith) ((1 - χ) * cf)) =
      WilsonVacuumCompression.center (2 * (2 * n)) β (by linarith)
        (step (2 * (2 * n)) β (by linarith) cf -
          (1 - χ) * step (2 * (2 * n)) β (by linarith) ((1 - χ) * cf)) := by
    rw [WilsonVacuumCompression.center_sub,
      WilsonVacuumCompression.center_of_mean_zero _ _ _ _ hz]
  rw [he, WilsonVacuumCompression.center_mass]
  exact (sub_le_self _ (sq_nonneg _)).trans (weak_coupling_compression n m hm β hβ cf)

end
end UnifiedTheory.Clay.YangMills.WilsonClusterCompression
