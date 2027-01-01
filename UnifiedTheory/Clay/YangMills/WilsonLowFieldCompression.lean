/-
Two-sided low-field compression of the actual ground-state transfer step.
Keep the volume in the proved high-density decay rate instead of weakening
it to a volume-independent tail. This gives an operator approximation on
every continuous observable, including observables concentrated in rare sets.

For physical observables the energy cutoff is gauge invariant and the raw
step agrees with the full Wilson transfer. No gap for the compressed operator
is assumed or proved. The cutoff controls total density, not every plaquette.
-/
import UnifiedTheory.Clay.YangMills.WilsonHighFieldReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonLowFieldCompression
noncomputable section
open MeasureTheory WilsonTimeSlab WilsonSlabOperator WilsonGroundHeatBath
open WilsonPhysicalVariance WilsonHighFieldNormalization WilsonHighFieldDecay
open WilsonHighFieldReduction CompactDensityEntropy WilsonTemporalInfluence
open WilsonPhysicalResponse WilsonSingleLinkStaples

variable (n : ℕ) [NeZero n]

theorem step_sub (β : ℝ) (hβ : 0 ≤ β) (f g : C(Slice n, ℝ)) :
    step n β hβ (f-g) = step n β hβ f - step n β hβ g := by
  ext u
  letI := rowLaw_probability n β hβ u
  exact integral_sub (continuous_integrable (rowLaw n β hβ u) _ f.continuous)
    (continuous_integrable (rowLaw n β hβ u) _ g.continuous)

theorem mass_add_le (β : ℝ) (hβ : 0 ≤ β) (f g : C(Slice n, ℝ)) :
    mass n β hβ (f+g) ≤ 2*mass n β hβ f + 2*mass n β hβ g := by
  letI := groundLaw_probability n β hβ
  have hi := integral_mono
    (continuous_integrable (groundLaw n β hβ) _ ((f+g).continuous.pow 2))
    (((continuous_integrable (groundLaw n β hβ) _ (f.continuous.pow 2)).const_mul 2).add
      ((continuous_integrable (groundLaw n β hβ) _ (g.continuous.pow 2)).const_mul 2))
    (fun u => show (f u+g u)^2 ≤ 2*(f u)^2+2*(g u)^2 by
      nlinarith [sq_nonneg (f u-g u)])
  simp only [Pi.add_apply] at hi
  rw [integral_add, integral_const_mul, integral_const_mul] at hi
  · exact hi
  · exact (continuous_integrable (groundLaw n β hβ) _ (f.continuous.pow 2)).const_mul 2
  · exact (continuous_integrable (groundLaw n β hβ) _ (g.continuous.pow 2)).const_mul 2

/-- High-density input suppression, retaining the exponential in volume. -/
theorem cutoff_input_rate (β : ℝ) (hβ : 0 < β) (r : ℝ) (χ f : C(Slice n, ℝ))
    (hχ : ∀ u, χ u ∈ Set.Icc 0 1)
    (hs : ∀ u, potential character 2 u < r * links n → χ u = 0) :
    mass n β hβ.le (step n β hβ.le (χ*f)) ≤ rate n β r*mass n β hβ.le f := by
  have hd := highfield_decay n β hβ r (χ*f) (by
    intro u hu
    simp only [ContinuousMap.mul_apply, hs u hu, zero_mul])
  exact hd.trans (mul_le_mul_of_nonneg_left (cutoff_mass_le n β hβ.le χ f hχ)
    (Real.exp_pos _).le)

/-- Detailed balance supplies the matching output suppression. -/
theorem cutoff_output_rate (β : ℝ) (hβ : 0 < β) (r : ℝ) (χ f : C(Slice n, ℝ))
    (hχ : ∀ u, χ u ∈ Set.Icc 0 1)
    (hs : ∀ u, potential character 2 u < r * links n → χ u = 0) :
    mass n β hβ.le (χ*step n β hβ.le f) ≤ rate n β r*mass n β hβ.le f := by
  let k := χ*step n β hβ.le f
  let h := χ*k
  have hid : pairing n β hβ.le h (step n β hβ.le f) = mass n β hβ.le k := by
    unfold pairing mass
    apply integral_congr_ae
    filter_upwards with u
    simp only [h, k, ContinuousMap.mul_apply]
    ring
  have hc := pairing_sq n β hβ.le (step n β hβ.le h) f
  rw [← pairing_step, hid] at hc
  have hd := cutoff_input_rate n β hβ r χ k hχ hs
  have hb := hc.trans (mul_le_mul_of_nonneg_right hd (mass_nonneg n β hβ.le f))
  have hk := mass_nonneg n β hβ.le k
  have he : 0 ≤ rate n β r := (Real.exp_pos _).le
  by_cases hz : mass n β hβ.le k = 0
  · change mass n β hβ.le k ≤ _
    rw [hz]
    exact mul_nonneg he (mass_nonneg n β hβ.le f)
  · have hp : 0 < mass n β hβ.le k := lt_of_le_of_ne hk (Ne.symm hz)
    change mass n β hβ.le k ≤ _
    nlinarith

/-- The squared L2 error of P - L P L is at most 4*rate, where L=1-chi.
This is an unconditional transfer estimate, not a premise of a gap theorem. -/
theorem lowfield_compression (β : ℝ) (hβ : 0 < β) (r : ℝ)
    (χ f : C(Slice n, ℝ)) (hχ : ∀ u, χ u ∈ Set.Icc 0 1)
    (hs : ∀ u, potential character 2 u < r * links n → χ u = 0) :
    mass n β hβ.le (step n β hβ.le f -
      (1-χ)*step n β hβ.le ((1-χ)*f)) ≤ 4*rate n β r*mass n β hβ.le f := by
  have hL : ∀ u, (1-χ) u ∈ Set.Icc 0 1 := by
    intro u
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Set.mem_Icc]
    have hh := hχ u
    constructor <;> linarith [hh.1, hh.2]
  have he : step n β hβ.le f - (1-χ)*step n β hβ.le ((1-χ)*f) =
      χ*step n β hβ.le f + (1-χ)*step n β hβ.le (χ*f) := by
    rw [show (1-χ)*f = f-χ*f by ring, step_sub]
    ring
  rw [he]
  have ha := mass_add_le n β hβ.le (χ*step n β hβ.le f)
    ((1-χ)*step n β hβ.le (χ*f))
  have hb := cutoff_output_rate n β hβ r χ f hχ hs
  have hc := (cutoff_mass_le n β hβ.le (1-χ) (step n β hβ.le (χ*f)) hL).trans
    (cutoff_input_rate n β hβ r χ f hχ hs)
  nlinarith

/-- Fully instantiated with the physical spatial-energy cutoff. -/
theorem energy_compression (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r)
    (f : C(Slice n, ℝ)) :
    mass n β hβ.le (step n β hβ.le f -
      (1-energyCutoff n r)*step n β hβ.le ((1-energyCutoff n r)*f)) ≤
        4*Real.exp (-β*links n*(r-4*WilsonGroundSlabEnergy.envelope β))*
          mass n β hβ.le f :=
  lowfield_compression n β hβ r (energyCutoff n r) f
    (energyCutoff_range n r) (energyCutoff_supported n r hr)

/-- At the shrinking density threshold, the retained volume turns the old
1/beta tail into a power with one exponent per spatial link. -/
theorem rate_shrinking_power (β : ℝ) (hβ : 1 ≤ β) :
    rate n β (shrinkingThreshold β) ≤
      (1/β) ^ Fintype.card (SpatialVertex n × Fin 3) := by
  have he : rate n β (shrinkingThreshold β) =
      (Real.exp (-β*shrinkingThreshold β/2)) ^
        Fintype.card (SpatialVertex n × Fin 3) := by
    rw [← Real.exp_nat_mul]
    unfold rate shrinkingThreshold links
    congr 1
    ring
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (shrinking_rate β hβ) _

/-- A vanishing density threshold and a volume-improved operator error hold
simultaneously. This is per step; low-field decay on centered inputs is open. -/
theorem shrinking_compression (β : ℝ) (hβ : 1 ≤ β) (f : C(Slice n, ℝ)) :
    mass n β (by linarith : 0 ≤ β) (step n β (by linarith : 0 ≤ β) f -
      (1-energyCutoff n (shrinkingThreshold β))*step n β (by linarith : 0 ≤ β)
        ((1-energyCutoff n (shrinkingThreshold β))*f)) ≤
      4*(1/β) ^ Fintype.card (SpatialVertex n × Fin 3)*
        mass n β (by linarith : 0 ≤ β) f := by
  have hb : 0 < β := by linarith
  have h := energy_compression n β hb (shrinkingThreshold β)
    (shrinkingThreshold_pos β hb) f
  have hr := mul_le_mul_of_nonneg_right (rate_shrinking_power n β hβ)
    (mass_nonneg n β hb.le f)
  change rate n β (shrinkingThreshold β)*_ ≤ _ at hr
  change _ ≤ 4*rate n β (shrinkingThreshold β)*_ at h
  nlinarith

end
end UnifiedTheory.Clay.YangMills.WilsonLowFieldCompression
