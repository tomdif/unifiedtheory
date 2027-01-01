/- A strict normalized bound for a spectral projection forces it to vanish.
The scalar example at the end shows why observable-dependent inverse-square
constants cannot supply this uniform bound. No Yang--Mills estimate is assumed
to have been proved here. -/
import UnifiedTheory.Clay.YangMills.SpectralGap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.LowEnergyProjection
noncomputable section
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a spectral projection onto (0,ε], this conclusion excludes every
positive-energy state in that band, including continuous spectrum. -/
theorem eq_zero_of_strict_quadratic_bound
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (q : ℝ) (hq : q < 1)
    (h : ∀ x, (inner ℂ x (P x)).re ≤ q * ‖x‖ ^ 2) : P = 0 := by
  ext x
  have hb := h (P x)
  rw [hP] at hb
  have hi : (inner ℂ (P x) (P x)).re = ‖P x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (P x))
  rw [hi] at hb
  have hz : ‖P x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖P x‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- The bound need only be established on a dense set, provided that q is
independent of the chosen dense vector. -/
theorem eq_zero_of_dense_strict_quadratic_bound
    {ι : Type*} (v : ι → H) (hv : DenseRange v)
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (q : ℝ) (hq : q < 1)
    (h : ∀ i, (inner ℂ (v i) (P (v i))).re ≤ q * ‖v i‖ ^ 2) : P = 0 := by
  apply eq_zero_of_strict_quadratic_bound P hP q hq
  have hc : IsClosed {x : H | (inner ℂ x (P x)).re ≤ q * ‖x‖ ^ 2} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.inner P.continuous))
      (continuous_const.mul (continuous_id.norm.pow 2))
  intro x
  apply hc.closure_subset_iff.mpr ?_ (hv x)
  rintro _ ⟨i, rfl⟩
  exact h i

/-- This is the missing normalized form of the upstream low-energy estimate,
at just one energy cutoff. Existence of K for each vector separately does not
meet this hypothesis. -/
theorem eq_zero_of_uniform_low_energy_bound
    {ι : Type*} (v : ι → H) (hv : DenseRange v)
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (K ε : ℝ) (hsmall : K * ε ^ 2 < 1)
    (h : ∀ i, (inner ℂ (v i) (P (v i))).re ≤ K * ε ^ 2 * ‖v i‖ ^ 2) : P = 0 :=
  eq_zero_of_dense_strict_quadratic_bound v hv P hP _ hsmall h

/-- It is enough to approximate vectors in the suspected low-energy band.
No uniform estimate on every observable, or on the whole Hilbert unit sphere,
is required. The constants leave a strict margin: 1/4 + sqrt(1/4) < 1. -/
theorem eq_zero_of_localized_approximants
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x)
    (hcontract : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hlocal : ∀ x, P x = x → ∃ v : H,
      ‖x - v‖ ≤ (1 / 4 : ℝ) * ‖x‖ ∧
      ‖P v‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2) : P = 0 := by
  ext y
  obtain ⟨v, hv, hb⟩ := hlocal (P y) (hP y)
  have he : P y = P (P y - v) + P v := by rw [map_sub, hP, sub_add_cancel]
  have ht : ‖P y‖ ≤ (1 / 4 : ℝ) * ‖P y‖ + ‖P v‖ := by
    calc
      _ = ‖P (P y - v) + P v‖ := congrArg norm he
      _ ≤ ‖P (P y - v)‖ + ‖P v‖ := norm_add_le _ _
      _ ≤ ‖P y - v‖ + ‖P v‖ := add_le_add (hcontract _) le_rfl
      _ ≤ _ := add_le_add hv le_rfl
  have hn : ‖P v‖ ≤ (1 / 2 : ℝ) * ‖P y‖ := by
    nlinarith [norm_nonneg (P v), norm_nonneg (P y)]
  have hz : ‖P y‖ = 0 := by nlinarith [norm_nonneg (P y)]
  exact norm_eq_zero.mp hz

/-- Low-energy mass of a unit point mass at energy 1/(n+1). These modes can
occur as the basis vectors of a diagonal positive Hamiltonian with no gap. -/
def modeMass (n : ℕ) (u : ℝ) : ℝ :=
  if 1 / ((n : ℝ) + 1) ≤ u then 1 else 0

/-- Every fixed mode satisfies a quadratic low-energy bound. The constants
grow with the mode, exactly the quantifier issue relevant to light_bound. -/
theorem modeMass_quadratic (n : ℕ) (u : ℝ) :
    modeMass n u ≤ ((n : ℝ) + 1) ^ 2 * u ^ 2 := by
  unfold modeMass
  split_ifs with h
  · have hp : 0 < (n : ℝ) + 1 := by positivity
    have hh : 1 ≤ u * ((n : ℝ) + 1) := (div_le_iff₀ hp).mp h
    have hs : 1 ≤ (u * ((n : ℝ) + 1)) ^ 2 := by nlinarith
    nlinarith [hs]
  · positivity

/-- Nevertheless every positive cutoff contains one of these modes. Thus
the per-mode bounds cannot establish an empty low-energy interval. -/
theorem modeMass_no_empty_band (u : ℝ) (hu : 0 < u) :
    ∃ n : ℕ, modeMass n u = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / u)
  refine ⟨n, ?_⟩
  have hn' : 1 < (n : ℝ) * u := (div_lt_iff₀ hu).mp hn
  have he : 1 / ((n : ℝ) + 1) ≤ u := by
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mpr
    nlinarith
  simp only [modeMass, if_pos he]

end
end UnifiedTheory.Clay.YangMills.LowEnergyProjection
