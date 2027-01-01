import Mathlib

/-! Scalar estimates used to extract a late heat rate from a Wilson
bridge comparison. The Gibbs comparison and the Wilson operator are
treated in the companion mathematical note. -/

namespace WilsonBridgeHeatRate

/-- An arbitrary finite covariance prefactor disappears when all time
separations can be tested. No uniformity of M in spatial volume is needed. -/
theorem spectral_rate_of_coarse_heat (q r M : ℝ) (L : ℕ) (hr : 0 < r)
    (heat : ∀ d : ℕ, q ^ (L * d) ≤ M * r ^ d) : q ^ L ≤ r := by
  by_contra! h
  have hratio : 1 < q ^ L / r := (one_lt_div hr).2 h
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt M hratio
  rw [div_pow, lt_div_iff₀ (pow_pos hr d), ← pow_mul] at hd
  exact (not_lt_of_ge (heat d)) hd

/-- Centering and late heat preparation leave the spectral contraction
factor intact on a finite sum of excited spectral weights. -/
theorem prepared_heat_bound {ι : Type*} (I : Finset ι) (w q : ι → ℝ)
    (r : ℝ) (L j d : ℕ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hq : ∀ i ∈ I, 0 ≤ q i) (hedge : ∀ i ∈ I, q i ^ L ≤ r) :
    ∑ i ∈ I, w i * q i ^ (2*j+L*d) ≤
      (∑ i ∈ I, w i * q i ^ (2*j)) * r ^ d := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_add, pow_mul (q i) L d, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (hq i hi) L) (hedge i hi) d)
    (mul_nonneg (hw i hi) (pow_nonneg (hq i hi) _))

/-- Once the number of spatial ticks in a fixed physical separation
diverges, uniform contraction per tick kills any bounded calibration. -/
theorem refined_spatial_heat_vanishes (G : ℕ → ℝ) (d : ℕ → ℕ) (M r : ℝ)
    (hr : 0 ≤ r) (hsmall : r < 1)
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hG : ∀ n, 0 ≤ G n) (hbound : ∀ n, G n ≤ M * r ^ d n) :
    Filter.Tendsto G Filter.atTop (nhds 0) := by
  apply squeeze_zero hG hbound
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hsmall).comp hd).const_mul M

/-- The finite weighted Bayes numerator for a centered, arbitrarily
small surviving signal. The estimate scales with its actual variance. -/
theorem centered_density_test {ι : Type*} (s : Finset ι) (w f p : ι → ℝ)
    (ε : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (hc : ∑ i ∈ s, w i * f i = 0)
    (hp : ∀ i ∈ s, (p i - 1)^2 ≤ ε^2) :
    (∑ i ∈ s, w i * f i * p i)^2 ≤ (∑ i ∈ s, w i * f i^2) * ε^2 := by
  have hcenter : ∑ i ∈ s, w i * f i * (p i - 1) =
      ∑ i ∈ s, w i * f i * p i := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hc, sub_zero]
  have hsecond : ∑ i ∈ s, w i * (p i - 1)^2 ≤ ε^2 := by
    calc
      _ ≤ ∑ i ∈ s, w i * ε^2 :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hp i hi) (hw i hi))
      _ = ε^2 := by rw [← Finset.sum_mul, hn, one_mul]
  rw [← hcenter]
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (f := fun i => w i * f i^2) (g := fun i => w i * (p i - 1)^2)
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => by ring)).trans ?_
  exact mul_le_mul_of_nonneg_left hsecond
    (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))

/-- If an endpoint gauge flip reverses a unit-bounded plaquette test,
the total variation between the two conditionals pays its full mean. -/
theorem opposite_plaquette_means {ι : Type*} (s : Finset ι)
    (p q f : ι → ℝ) (m : ℝ) (hf : ∀ i ∈ s, |f i| ≤ 1)
    (hp : ∑ i ∈ s, p i * f i = m) (hq : ∑ i ∈ s, q i * f i = -m) :
    |m| ≤ (∑ i ∈ s, |p i - q i|) / 2 := by
  have hid : ∑ i ∈ s, (p i - q i) * f i = 2*m := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hp, hq]
    ring
  have h : |2*m| ≤ ∑ i ∈ s, |p i - q i| := by
    rw [← hid]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg (p i - q i))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

#print axioms opposite_plaquette_means
#print axioms centered_density_test
#print axioms spectral_rate_of_coarse_heat
#print axioms prepared_heat_bound
#print axioms refined_spatial_heat_vanishes

end WilsonBridgeHeatRate
