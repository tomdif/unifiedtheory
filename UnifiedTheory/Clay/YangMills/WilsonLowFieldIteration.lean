/-
The actual low-density compression error remains controlled over many
transfer steps. Both evolutions act on the same continuous real observables and
use the same Wilson ground-law L2 norm. This supplies an approximation of
the dynamics, not decay of the compressed dynamics or a mass gap.
On gauge-invariant data, the gauge-invariant cutoff and the existing step_full
and step_gauge identities identify these iterates with full physical dynamics.
-/
import UnifiedTheory.Clay.YangMills.WilsonLowFieldCompression
import UnifiedTheory.Clay.YangMills.WilsonPhysicalEnergyLoss
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonLowFieldIteration
noncomputable section
open MeasureTheory WilsonTimeSlab WilsonSlabOperator WilsonGroundLocalComparison
open WilsonPhysicalVariance WilsonHighFieldNormalization WilsonHighFieldDecay
open WilsonHighFieldReduction WilsonLowFieldCompression ContinuousBoundaryMoments
open Filter
open scoped Topology

variable (n : ℕ) [NeZero n]

def weighted (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) : Hilbert n :=
  embed (measure n) (f*ground n β hβ)

def modeNorm (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) : ℝ :=
  ‖weighted n β hβ f‖

private theorem modeNorm_nonneg (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    0 ≤ modeNorm n β hβ f := norm_nonneg _

theorem modeNorm_sq (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ f ^ 2 = mass n β hβ f :=
  WilsonPhysicalEnergyLoss.weighted_embedding_mass n β hβ f

private theorem weighted_sub (β : ℝ) (hβ : 0 ≤ β) (f g : C(Slice n, ℝ)) :
    weighted n β hβ (f-g) = weighted n β hβ f - weighted n β hβ g := by
  unfold weighted
  rw [sub_mul, embed_sub]

private theorem mode_triangle (β : ℝ) (hβ : 0 ≤ β) (f g h : C(Slice n, ℝ)) :
    modeNorm n β hβ (f-h) ≤ modeNorm n β hβ (f-g) + modeNorm n β hβ (g-h) := by
  unfold modeNorm
  simp only [weighted_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem step_norm_le (β : ℝ) (hβ : 0 ≤ β) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ (step n β hβ f) ≤ modeNorm n β hβ f := by
  apply (sq_le_sq₀ (modeNorm_nonneg n β hβ _) (modeNorm_nonneg n β hβ _)).mp
  rw [modeNorm_sq, modeNorm_sq]
  exact mass_step_le n β hβ f

def compressed (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (f : C(Slice n, ℝ)) : C(Slice n, ℝ) :=
  (1-energyCutoff n r)*step n β hβ ((1-energyCutoff n r)*f)

theorem compressed_norm_le (β : ℝ) (hβ : 0 ≤ β) (r : ℝ) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ (compressed n β hβ r f) ≤ modeNorm n β hβ f := by
  have hL : ∀ u, (1-energyCutoff n r) u ∈ Set.Icc 0 1 := by
    intro u
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Set.mem_Icc]
    have h := energyCutoff_range n r u
    constructor <;> linarith [h.1,h.2]
  apply (sq_le_sq₀ (modeNorm_nonneg n β hβ _) (modeNorm_nonneg n β hβ _)).mp
  rw [modeNorm_sq, modeNorm_sq]
  exact (cutoff_mass_le n β hβ _ _ hL).trans
    ((mass_step_le n β hβ _).trans (cutoff_mass_le n β hβ _ _ hL))

theorem one_step_norm_error (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r)
    (f : C(Slice n, ℝ)) :
    modeNorm n β hβ.le (step n β hβ.le f - compressed n β hβ.le r f) ≤
      2*Real.sqrt (rate n β r)*modeNorm n β hβ.le f := by
  have h := energy_compression n β hβ r hr f
  have he : 0 ≤ rate n β r := (Real.exp_pos _).le
  apply (sq_le_sq₀ (modeNorm_nonneg n β hβ.le _)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (modeNorm_nonneg n β hβ.le _))).mp
  rw [modeNorm_sq, mul_pow, mul_pow, Real.sq_sqrt he, modeNorm_sq]
  simpa only [compressed, rate, show (2 : ℝ)^2 = 4 by norm_num] using h

theorem compressed_iter_norm_le (β : ℝ) (hβ : 0 ≤ β) (r : ℝ)
    (k : ℕ) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ ((compressed n β hβ r)^[k] f) ≤ modeNorm n β hβ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (compressed_norm_le n β hβ r _).trans ih

/-- The error grows at most linearly in the actual number of transfer steps. -/
theorem iterate_norm_error (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (f : C(Slice n, ℝ)) :
    modeNorm n β hβ.le ((step n β hβ.le)^[k] f -
      (compressed n β hβ.le r)^[k] f) ≤
        2*(k : ℝ)*Real.sqrt (rate n β r)*modeNorm n β hβ.le f := by
  induction k with
  | zero =>
    have hz : weighted n β hβ.le 0 = 0 := by
      simpa only [sub_self] using weighted_sub n β hβ.le f f
    simp [modeNorm, hz]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ht := mode_triangle n β hβ.le
      (step n β hβ.le ((step n β hβ.le)^[k] f))
      (step n β hβ.le ((compressed n β hβ.le r)^[k] f))
      (compressed n β hβ.le r ((compressed n β hβ.le r)^[k] f))
    have hp := step_norm_le n β hβ.le
      ((step n β hβ.le)^[k] f - (compressed n β hβ.le r)^[k] f)
    rw [step_sub] at hp
    have hq := one_step_norm_error n β hβ r hr ((compressed n β hβ.le r)^[k] f)
    have hc := mul_le_mul_of_nonneg_left (compressed_iter_norm_le n β hβ.le r k f)
      (show 0 ≤ 2*Real.sqrt (rate n β r) by positivity)
    push_cast
    nlinarith

/-- Squared-error form, suitable for finite correlation and OS form limits. -/
theorem iterate_mass_error (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (f : C(Slice n, ℝ)) :
    mass n β hβ.le ((step n β hβ.le)^[k] f -
      (compressed n β hβ.le r)^[k] f) ≤
        4*(k : ℝ)^2*rate n β r*mass n β hβ.le f := by
  have h := pow_le_pow_left₀ (modeNorm_nonneg n β hβ.le _)
    (iterate_norm_error n β hβ r hr k f) 2
  rw [modeNorm_sq, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (show 0 ≤ rate n β r from (Real.exp_pos _).le), modeNorm_sq] at h
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using h

theorem shrinking_iterate_mass_error (β : ℝ) (hβ : 1 ≤ β) (k : ℕ)
    (f : C(Slice n, ℝ)) :
    mass n β (by linarith : 0 ≤ β) ((step n β (by linarith : 0 ≤ β))^[k] f -
      (compressed n β (by linarith : 0 ≤ β) (shrinkingThreshold β))^[k] f) ≤
        4*(k : ℝ)^2*(1/β)^Fintype.card (SpatialVertex n × Fin 3)*
          mass n β (by linarith : 0 ≤ β) f := by
  have hb : 0 < β := by linarith
  have h := iterate_mass_error n β hb (shrinkingThreshold β)
    (shrinkingThreshold_pos β hb) k f
  have hr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rate_shrinking_power n β hβ)
      (show 0 ≤ 4*(k : ℝ)^2 by positivity)) (mass_nonneg n β hb.le f)
  exact h.trans hr

omit n [NeZero n] in
/-- Error cap at spacing 1/(j+1), unit spatial side and one physical unit of
time. It applies to the preceding actual iterates with k=j+1. -/
def physicalErrorCap (beta : ℕ → ℝ) (j : ℕ) : ℝ :=
  4*((j : ℝ)+1)^2*(1/beta j)^Fintype.card (SpatialVertex (j+1) × Fin 3)

omit n [NeZero n] in
theorem physical_error_tendsto_zero (beta : ℕ → ℝ)
    (hbeta : ∀ᶠ j in atTop, 2 ≤ beta j) :
    Tendsto (physicalErrorCap beta) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => 4*((j : ℝ)+1)^2*(1/2 : ℝ)^(j+1))
      atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 2
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).comp
        (tendsto_add_atTop_nat 1)).const_mul 4
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero, mul_assoc] using h
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [hbeta] with j hj
    unfold physicalErrorCap
    positivity
  · filter_upwards [hbeta] with j hj
    have hb : 0 < beta j := by linarith
    have hi : 1/beta j ≤ (1/2 : ℝ) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hj
    have hc : j+1 ≤ Fintype.card (SpatialVertex (j+1) × Fin 3) := by
      simp only [SpatialVertex, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      nlinarith [Nat.zero_le (j^3), Nat.zero_le (j^2)]
    have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1/beta j) hi
      (Fintype.card (SpatialVertex (j+1) × Fin 3))).trans
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hc)
    exact mul_le_mul_of_nonneg_left hp (by positivity)

omit n [NeZero n] in
def physicalError (beta : ℕ → ℝ) (hbeta : ∀ j, 2 ≤ beta j)
    (f : ∀ j, C(Slice (j + 1), ℝ)) (j : ℕ) : ℝ :=
  mass (j+1) (beta j) (by linarith [hbeta j])
    ((step (j+1) (beta j) (by linarith [hbeta j]))^[j+1] (f j) -
      (compressed (j+1) (beta j) (by linarith [hbeta j])
        (shrinkingThreshold (beta j)))^[j+1] (f j))

omit n [NeZero n] in
/-- The original and compressed dynamics agree in the limit of vanishing
spacing at one physical time, for every sequence bounded in the same ground
norm. This does not claim either sequence has a continuum limit or a gap. -/
theorem physical_dynamics_approximated (beta : ℕ → ℝ) (hbeta : ∀ j, 2 ≤ beta j)
    (f : ∀ j, C(Slice (j + 1), ℝ))
    (hf : ∀ j, mass (j + 1) (beta j) (by linarith [hbeta j]) (f j) ≤ 1) :
    Tendsto (physicalError beta hbeta f) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall fun j => mass_nonneg _ _ _ _)
    (Filter.Eventually.of_forall fun j => ?_)
    (physical_error_tendsto_zero beta (Filter.Eventually.of_forall hbeta))
  have h := shrinking_iterate_mass_error (j+1) (beta j) (by linarith [hbeta j])
    (j+1) (f j)
  have hh : physicalError beta hbeta f j ≤ physicalErrorCap beta j *
      mass (j+1) (beta j) (by linarith [hbeta j]) (f j) := by
    simpa only [physicalError, physicalErrorCap, Nat.cast_add, Nat.cast_one, mul_assoc] using h
  have hp : 0 ≤ physicalErrorCap beta j := by
    unfold physicalErrorCap
    have hb : 0 < beta j := by linarith [hbeta j]
    positivity
  exact hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf j) hp)

omit n [NeZero n] in
private theorem clock_cap_le (m k : ℕ) (hk : k ≤ m + 1) (β : ℝ) (hβ : 2 ≤ β) :
    4*(k : ℝ)^2*(1/β)^Fintype.card (SpatialVertex (m+1) × Fin 3) ≤
      4*(k : ℝ)^2*(1/2 : ℝ)^k := by
  have hb : 0 < β := by linarith
  have hi : 1/β ≤ (1/2 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ
  have hc : m+1 ≤ Fintype.card (SpatialVertex (m+1) × Fin 3) := by
    simp only [SpatialVertex, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    nlinarith [Nat.zero_le (m^3), Nat.zero_le (m^2)]
  have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1/β) hi
    (Fintype.card (SpatialVertex (m+1) × Fin 3))).trans
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (hk.trans hc))
  exact mul_le_mul_of_nonneg_left hp (by positivity)

omit n [NeZero n] in
def volumeError (side : ℕ → ℕ) (beta : ℕ → ℝ) (hbeta : ∀ j, 2 ≤ beta j)
    (f : ∀ j, C(Slice (side j + 1), ℝ)) (j : ℕ) : ℝ :=
  mass (side j + 1) (beta j) (by linarith [hbeta j])
    ((step (side j + 1) (beta j) (by linarith [hbeta j]))^[j+1] (f j) -
      (compressed (side j + 1) (beta j) (by linarith [hbeta j])
        (shrinkingThreshold (beta j)))^[j+1] (f j))

omit n [NeZero n] in
/-- The same approximation is uniform over spatial boxes of physical side
at least one: spacing is 1/(j+1), and the spatial side is (side j+1)/(j+1).
The spatial side may tend to infinity. This controls the error, without
asserting existence or a gap for either limiting dynamics. -/
theorem volume_uniform_physical_dynamics_approximated
    (side : ℕ → ℕ) (hside : ∀ j, j ≤ side j)
    (beta : ℕ → ℝ) (hbeta : ∀ j, 2 ≤ beta j)
    (f : ∀ j, C(Slice (side j + 1), ℝ))
    (hf : ∀ j, mass (side j + 1) (beta j) (by linarith [hbeta j]) (f j) ≤ 1) :
    Tendsto (volumeError side beta hbeta f) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => 4*((j : ℝ)+1)^2*(1/2 : ℝ)^(j+1))
      atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 2
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).comp
        (tendsto_add_atTop_nat 1)).const_mul 4
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero, mul_assoc] using h
  apply squeeze_zero' (Filter.Eventually.of_forall fun j => mass_nonneg _ _ _ _)
    (Filter.Eventually.of_forall fun j => ?_) ht
  have h := shrinking_iterate_mass_error (side j + 1) (beta j)
    (by linarith [hbeta j]) (j+1) (f j)
  have hc := clock_cap_le (side j) (j+1) (by have hs := hside j; omega) (beta j) (hbeta j)
  have hm := mul_le_mul_of_nonneg_right hc
    (mass_nonneg (side j + 1) (beta j) (by linarith [hbeta j]) (f j))
  have hb := mul_le_mul_of_nonneg_left (hf j)
    (show 0 ≤ 4*((j+1 : ℕ) : ℝ)^2*(1/2 : ℝ)^(j+1) by positivity)
  have he := h.trans (hm.trans hb)
  simpa only [volumeError, Nat.cast_add, Nat.cast_one, mul_one] using he

end
end UnifiedTheory.Clay.YangMills.WilsonLowFieldIteration
