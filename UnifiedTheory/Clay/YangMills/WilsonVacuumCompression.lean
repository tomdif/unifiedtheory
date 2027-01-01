/-
Remove the actual Wilson vacuum before and after low-field evolution.
The resulting finite-time operator has exactly zero mean and retains the
volume-improved approximation error. No strict contraction is assumed in
these approximation results. The final transfer criterion has an explicit,
still unproved, low-field contraction premise.
-/
import UnifiedTheory.Clay.YangMills.WilsonLowFieldIteration

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonVacuumCompression
noncomputable section
open MeasureTheory WilsonTimeSlab WilsonSlabOperator WilsonGroundHeatBath
open WilsonPhysicalVariance WilsonHighFieldNormalization WilsonHighFieldDecay
open WilsonHighFieldReduction WilsonLowFieldCompression WilsonLowFieldIteration
open CompactDensityEntropy WilsonTemporalInfluence ContinuousBoundaryMoments
open Filter
open scoped Topology

variable (n : ℕ) [NeZero n]

def mean (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) : ℝ :=
  ∫ u, f u ∂groundLaw n β hβ

def center (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) : C(Slice n, ℝ) :=
  f - ContinuousMap.const _ (mean n β hβ f)

theorem center_mean (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    mean n β hβ (center n β hβ f) = 0 := by
  letI := groundLaw_probability n β hβ
  unfold mean center
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
  rw [integral_sub (continuous_integrable _ _ f.continuous) (integrable_const _)]
  simp [mean]

theorem center_of_mean_zero (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ))
    (hf : mean n β hβ f = 0) : center n β hβ f = f := by
  ext u
  simp [center, hf]

theorem center_sub (β : ℝ) (hβ : 0 ≤ β) (f g : C(Slice n, ℝ)) :
    center n β hβ (f-g) = center n β hβ f - center n β hβ g := by
  letI := groundLaw_probability n β hβ
  have hm : mean n β hβ (f-g) = mean n β hβ f - mean n β hβ g :=
    integral_sub (continuous_integrable _ _ f.continuous)
      (continuous_integrable _ _ g.continuous)
  ext u
  simp only [center, hm, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-- The projection uses the actual stationary law, not the reference Haar law. -/
theorem center_mass (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    mass n β hβ (center n β hβ f) = mass n β hβ f - mean n β hβ f ^ 2 := by
  have hv := ProbabilityTheory.variance_eq_integral f.continuous.measurable.aemeasurable
    (μ := groundLaw n β hβ)
  have he : mass n β hβ (center n β hβ f) = variance n β hβ f := hv.symm
  rw [he, variance_formula]
  rfl

private theorem center_mass_variance (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    mass n β hβ (center n β hβ f) = variance n β hβ f := by
  rw [center_mass, variance_formula]
  rfl

theorem center_norm_le (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ (center n β hβ f) ≤ modeNorm n β hβ f := by
  apply (sq_le_sq₀
    (show 0 ≤ modeNorm n β hβ (center n β hβ f) from norm_nonneg _)
    (show 0 ≤ modeNorm n β hβ f from norm_nonneg _)).mp
  rw [modeNorm_sq, modeNorm_sq, center_mass]
  exact sub_le_self _ (sq_nonneg _)

theorem vacuum_pairing (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    inner ℂ (WilsonVacuumConvergence.vacuum n β hβ) (weighted n β hβ f) =
      (mean n β hβ f : ℂ) := by
  rw [WilsonVacuumConvergence.vacuum, weighted, ContinuousBoundaryMoments.embed,
    ContinuousMap.inner_toLp]
  change (∫ u, ((f u*WilsonGroundLocalComparison.ground n β hβ u : ℝ) : ℂ)*
    starRingEnd ℂ (WilsonGroundLocalComparison.ground n β hβ u : ℂ) ∂measure n) = _
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [mean, groundLaw, GroundStateDirichlet.stationary_integral _ _
    (WilsonGroundLocalComparison.ground n β hβ).continuous]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  ring

theorem center_orthogonal (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    inner ℂ (WilsonVacuumConvergence.vacuum n β hβ)
      (weighted n β hβ (center n β hβ f)) = 0 := by
  rw [vacuum_pairing, center_mean, Complex.ofReal_zero]

theorem center_physical (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ))
    (hf : ∀ h u, f (gaugeSlice h u) = f u) :
    ∀ h u, center n β hβ f (gaugeSlice h u) = center n β hβ f u := by
  intro h u
  simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply, hf]

theorem step_iter_mean (β : ℝ) (hβ : 0 ≤ β) (k : ℕ) (f : C(Slice n, ℝ)) :
    mean n β hβ ((step n β hβ)^[k] f) = mean n β hβ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (stationary_mean n β hβ _).trans ih

/-- A finite-time compression on the exact vacuum-orthogonal sector.
This is Pi Q^k Pi; it is not silently identified with (Pi Q Pi)^k. -/
def excited (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (k : ℕ)
    (f : C(Slice n, ℝ)) : C(Slice n, ℝ) :=
  center n β hβ ((compressed n β hβ r)^[k] (center n β hβ f))

theorem excited_mean (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (k : ℕ)
    (f : C(Slice n, ℝ)) : mean n β hβ (excited n β hβ r k f) = 0 :=
  center_mean n β hβ _

theorem excited_norm_le (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (k : ℕ)
    (f : C(Slice n, ℝ)) :
    modeNorm n β hβ (excited n β hβ r k f) ≤ modeNorm n β hβ (center n β hβ f) :=
  (center_norm_le n β hβ _).trans (compressed_iter_norm_le n β hβ r k _)

private theorem error_identity (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (k : ℕ)
    (f : C(Slice n, ℝ)) :
    (step n β hβ)^[k] (center n β hβ f) - excited n β hβ r k f =
      center n β hβ ((step n β hβ)^[k] (center n β hβ f) -
        (compressed n β hβ r)^[k] (center n β hβ f)) := by
  have hm : mean n β hβ ((step n β hβ)^[k] (center n β hβ f)) = 0 := by
    rw [step_iter_mean, center_mean]
  rw [center_sub, center_of_mean_zero n β hβ _ hm]
  rfl

/-- Exact vacuum removal does not enlarge the established transfer error. -/
theorem excited_norm_error (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ.le ((step n β hβ.le)^[k] (center n β hβ.le f) -
      excited n β hβ.le r k f) ≤
        2*(k : ℝ)*Real.sqrt (rate n β r)*modeNorm n β hβ.le (center n β hβ.le f) := by
  rw [error_identity]
  exact (center_norm_le n β hβ.le _).trans (iterate_norm_error n β hβ r hr k _)

theorem excited_mass_error (β : ℝ) (hβ : 1 ≤ β) (k : ℕ)
    (f : C(Slice n, ℝ)) :
    mass n β (by linarith : 0 ≤ β)
      ((step n β (by linarith : 0 ≤ β))^[k] (center n β (by linarith : 0 ≤ β) f) -
        excited n β (by linarith : 0 ≤ β) (shrinkingThreshold β) k f) ≤
      4*(k : ℝ)^2*(1/β)^Fintype.card (SpatialVertex n × Fin 3)*
        mass n β (by linarith : 0 ≤ β) (center n β (by linarith : 0 ≤ β) f) := by
  have hb : 0 < β := by linarith
  have h := pow_le_pow_left₀ (show 0 ≤ modeNorm n β hb.le _ from norm_nonneg _)
    (excited_norm_error n β hb (shrinkingThreshold β) (shrinkingThreshold_pos β hb) k f) 2
  rw [modeNorm_sq, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (show 0 ≤ rate n β (shrinkingThreshold β) from (Real.exp_pos _).le),
    modeNorm_sq] at h
  have hr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rate_shrinking_power n β hβ)
      (show 0 ≤ 4*(k : ℝ)^2 by positivity))
        (mass_nonneg n β hb.le (center n β hb.le f))
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num] at h
  exact h.trans hr

/-- The raw observable iteration is the original physical Hilbert-space
transfer on gauge-invariant inputs. The clock is not a heat-bath clock. -/
theorem physical_iterate_embedding (β : ℝ) (hβ : 0 ≤ β) (k : ℕ)
    (f : C(Slice n, ℝ)) (hf : ∀ h u, f (gaugeSlice h u) = f u) :
    weighted n β hβ ((step n β hβ)^[k] f) =
      TransferEnergySurvival.iterate (WilsonSlabContraction.normalized n β) k
        (weighted n β hβ f) := by
  have he : (step n β hβ)^[k] f = WilsonDissipationIteration.flow n β hβ f k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [he]
  exact WilsonDissipationIteration.flow_embedding n β hβ f hf k

/-- Squared error for the actual vacuum-orthogonal physical state, with the
same volume power as before vacuum subtraction. -/
theorem physical_excited_error (β : ℝ) (hβ : 1 ≤ β) (k : ℕ)
    (f : C(Slice n, ℝ)) (hf : ∀ h u, f (gaugeSlice h u) = f u) :
    ‖TransferEnergySurvival.iterate (WilsonSlabContraction.normalized n β) k
        (weighted n β (by linarith : 0 ≤ β) (center n β (by linarith : 0 ≤ β) f)) -
      weighted n β (by linarith : 0 ≤ β)
        (excited n β (by linarith : 0 ≤ β) (shrinkingThreshold β) k f)‖^2 ≤
      4*(k : ℝ)^2*(1/β)^Fintype.card (SpatialVertex n × Fin 3)*
        variance n β (by linarith : 0 ≤ β) f := by
  have hb : 0 ≤ β := by linarith
  rw [← physical_iterate_embedding n β hb k _ (center_physical n β hb f hf)]
  have he : ∀ a b : C(Slice n, ℝ), weighted n β hb a - weighted n β hb b =
      weighted n β hb (a-b) := by
    intro a b
    unfold weighted
    rw [sub_mul, embed_sub]
  rw [he]
  change modeNorm n β hb _ ^ 2 ≤ _
  rw [modeNorm_sq, variance_formula]
  have h := excited_mass_error n β hβ k f
  rw [center_mass] at h
  exact h

/-- Tested connected correlations require only variances, not bounded means.
The difference is paired before its absolute value is estimated. -/
theorem connected_error_bound (β : ℝ) (hβ : 1 ≤ β) (k : ℕ)
    (f g : C(Slice n, ℝ)) :
    (pairing n β (by linarith : 0 ≤ β) (center n β (by linarith : 0 ≤ β) g)
      ((step n β (by linarith : 0 ≤ β))^[k] (center n β (by linarith : 0 ≤ β) f) -
        excited n β (by linarith : 0 ≤ β) (shrinkingThreshold β) k f))^2 ≤
      4*(k : ℝ)^2*(1/β)^Fintype.card (SpatialVertex n × Fin 3)*
        variance n β (by linarith : 0 ≤ β) f * variance n β (by linarith : 0 ≤ β) g := by
  have hb : 0 ≤ β := by linarith
  have hc := pairing_sq n β hb (center n β hb g)
    ((step n β hb)^[k] (center n β hb f) - excited n β hb (shrinkingThreshold β) k f)
  have he := mul_le_mul_of_nonneg_left (excited_mass_error n β hβ k f)
    (mass_nonneg n β hb (center n β hb g))
  have hh := hc.trans he
  rw [center_mass_variance, center_mass_variance] at hh
  exact hh.trans_eq (mul_comm _ _)

/-- Vacuum subtraction only improves the error at every fixed cutoff. -/
theorem excited_mass_error_le_raw (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (k : ℕ)
    (f : C(Slice n, ℝ)) :
    mass n β hβ ((step n β hβ)^[k] (center n β hβ f) - excited n β hβ r k f) ≤
      mass n β hβ ((step n β hβ)^[k] (center n β hβ f) -
        (compressed n β hβ r)^[k] (center n β hβ f)) := by
  rw [error_identity, center_mass]
  exact sub_le_self _ (sq_nonneg _)

omit n [NeZero n] in
/-- One physical time, growing spatial boxes, and only a variance bound.
The means of these observables may be unbounded. This is an approximation
theorem, not existence of a limiting dynamics or its strict contraction. -/
theorem volume_uniform_excited_approximation
    (side : ℕ → ℕ) (hside : ∀ j, j ≤ side j)
    (beta : ℕ → ℝ) (hbeta : ∀ j, 2 ≤ beta j)
    (f : ∀ j, C(Slice (side j + 1), ℝ))
    (hf : ∀ j, variance (side j + 1) (beta j) (by linarith [hbeta j]) (f j) ≤ 1) :
    Tendsto (fun j => mass (side j + 1) (beta j) (by linarith [hbeta j])
      ((step (side j + 1) (beta j) (by linarith [hbeta j]))^[j+1]
        (center (side j + 1) (beta j) (by linarith [hbeta j]) (f j)) -
          excited (side j + 1) (beta j) (by linarith [hbeta j])
            (shrinkingThreshold (beta j)) (j+1) (f j))) atTop (𝓝 0) := by
  let g := fun j => center (side j + 1) (beta j) (by linarith [hbeta j]) (f j)
  have hg : ∀ j, mass (side j + 1) (beta j) (by linarith [hbeta j]) (g j) ≤ 1 := by
    intro j
    dsimp only [g]
    rw [center_mass_variance]
    exact hf j
  apply squeeze_zero' (Eventually.of_forall fun j => mass_nonneg _ _ _ _)
    (Eventually.of_forall fun j => excited_mass_error_le_raw _ _ _ _ _ _)
    (volume_uniform_physical_dynamics_approximated side hside beta hbeta g hg)

/-- The remaining analytic target is a strict bound for this explicit operator.
The error must fit inside its margin below one. No such uniform bound is supplied here. -/
theorem transfer_of_excited_bound (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (f : C(Slice n, ℝ)) (q : ℝ)
    (hq : modeNorm n β hβ.le (excited n β hβ.le r k f) ≤
      q * modeNorm n β hβ.le (center n β hβ.le f)) :
    modeNorm n β hβ.le ((step n β hβ.le)^[k] (center n β hβ.le f)) ≤
      (q+2*(k : ℝ)*Real.sqrt (rate n β r))*modeNorm n β hβ.le (center n β hβ.le f) := by
  have ht := norm_le_norm_sub_add
    (weighted n β hβ.le ((step n β hβ.le)^[k] (center n β hβ.le f)))
    (weighted n β hβ.le (excited n β hβ.le r k f))
  have he : weighted n β hβ.le ((step n β hβ.le)^[k] (center n β hβ.le f)) -
      weighted n β hβ.le (excited n β hβ.le r k f) =
      weighted n β hβ.le ((step n β hβ.le)^[k] (center n β hβ.le f) -
        excited n β hβ.le r k f) := by
    unfold weighted
    rw [sub_mul, embed_sub]
  rw [he] at ht
  have hb := excited_norm_error n β hβ r hr k f
  change modeNorm n β hβ.le _ ≤ modeNorm n β hβ.le _ + modeNorm n β hβ.le _ at ht
  nlinarith

end
end UnifiedTheory.Clay.YangMills.WilsonVacuumCompression
