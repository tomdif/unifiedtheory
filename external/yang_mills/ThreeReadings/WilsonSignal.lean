import WilsonInitial

/-!
A strict drop of one unselected raw reading gives a nonzero positive-energy
point in some physical phase under the common comparison. This guard
keeps the existence of excited states separate from band exclusion.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Extraction YM.Boundary MeasureTheory Filter
open WilsonThreeReadings
open scoped InnerProductSpace
variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order} {S : YM.Table C.book}

theorem average_square (F : Spec.Final C f S)
    (Y : ∀ i, Chamber (F.α.ensemble i) timeAxis) (w : Future C.book timeAxis) :
    Integrable (fun i => ‖(Y i).GNS.plant w‖^2) F.α.space.μ ∧
    (∫ i, ‖(Y i).GNS.plant w‖^2 ∂F.α.space.μ) = ‖F.α.room.GNS.plant w‖^2 := by
  let P := F.α.unselected
  let R := F.α.space
  have hr := F.phase.phase.decomposition
  letI := hr.normalized
  have hc : Continuous (fun i => (F.α.ensemble i).expect (pairWord w 0)) := by
    obtain ⟨t,d,hd⟩ := Spread.Resolution.place_exists (separated w 0)
    exact (hr.weak (P.slot _ _ hd)).congr
      (fun i => (F.phase.phase.chosen i _ (separated w 0) t d hd).symm)
  have he (i) : ‖(Y i).GNS.plant w‖^2 =
      RCLike.re ((F.α.ensemble i).expect (pairWord w 0)) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), (Y i).GNS.measure]
    rfl
  simp_rw [he]
  have hi := hc.integrable_of_hasCompactSupport (μ := F.α.space.μ)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hi.re, ?_⟩
  rw [integral_re hi, F.α.space.barycenter F.α.ensemble hr F.phase.phase.chosen
    F.room.kernel.translations _ (separated w 0),
    norm_sq_eq_re_inner (𝕜 := ℂ), F.α.room.GNS.measure]
  rfl

theorem some_drop (F : Spec.Final C f S) (Y : ∀ i, Chamber (F.α.ensemble i) timeAxis)
    (w : Future C.book timeAxis) (h : 0 < loss (step F.α.room) (F.α.room.GNS.plant w)) :
    ∃ i, 0 < loss (step (Y i)) ((Y i).GNS.plant w) := by
  obtain ⟨ha,ea⟩ := average_square F Y w
  obtain ⟨hb,eb⟩ := average_square F Y (travel w (1/2))
  by_contra! hn
  have hle : ‖F.α.room.GNS.plant w‖^2 ≤ ‖F.α.room.GNS.plant (travel w (1/2))‖^2 := by
    rw [← ea, ← eb]
    apply integral_mono ha hb
    intro i
    change ‖(Y i).GNS.plant w‖^2 ≤ ‖(Y i).GNS.plant (travel w (1/2))‖^2
    rw [(Y i).atBirth]
    exact sub_nonpos.mp (hn i)
  rw [F.α.room.atBirth] at hle
  exact h.not_ge (sub_nonpos.mpr hle)

theorem excitation {T : YM.Table C.book}
    (Y : Chamber T timeAxis) (X : Wightman S) (J : X.operators.H →L[ℂ] Y.H)
    (hJ : X.action.Intervenes (C := Y) J X.operators.vacuum)
    (hX : X.action.orbit.Spectrum X.momentum)
    {a : ℝ} (ha : 0 < a) (hg : Y.flow.ℚmeasure.region (band a) = 0)
    (x : X.operators.H) (hd : 0 < loss (step Y) (J x)) :
    ∃ p ∈ (X.momentum.diagonal x).support, a ≤ p timeAxis ∧ a^2 ≤ Mink.m p := by
  have h : ∃ p ∈ (X.momentum.diagonal x).support, p ≠ 0 := by
    by_contra! hn
    rw [field_measure X hX, carried_measure Y X J hJ] at hn
    have h₀ := laplace Y (J x) 0
    rw [Y.flow.eZero, ContinuousLinearMap.id_apply, ← norm_sq_eq_re_inner] at h₀
    have h₁ := laplace Y (J x) 1
    rw [← full_step Y, ← step_symm, ← norm_sq_eq_re_inner] at h₁
    apply hd.ne'
    unfold loss
    rw [h₀, h₁, sub_eq_zero]
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae] with p hp
    rw [hn p hp]
    simp
  obtain ⟨p,hp,hne⟩ := h
  obtain ⟨hc,hm⟩ := mass_support Y X J hJ hX ha hg x hp
  have hb := hm.resolve_left hne
  refine ⟨p,hp,?_,hb⟩
  have ht := ((Mink.cone_self p).mp hc).1
  unfold Mink.m at hb
  change a ≤ time p
  nlinarith [sq_nonneg ‖spatial p‖]

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
