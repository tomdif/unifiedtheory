import Mathlib

/-! The thermal estimates and four directional steps in the Wilson cube
pressure criterion.  The partition inputs are derived from positive
transfer in OnePhysicalCubePairAndTheWilsonMassGap.txt. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonCubePressureDoubling

/-- For a normalized thermal vector with ground probability `p`, the
purity is bounded both by `p` and by the purity of its two-state
coarse graining. Repeated eigenvalues are allowed. -/
theorem finite_thermal_purity {ι : Type*} (I : Finset ι) (p : ℝ)
    (q : ι → ℝ) (hn : p + ∑ i ∈ I, q i = 1)
    (h0 : ∀ i ∈ I, 0 ≤ q i) (hmax : ∀ i ∈ I, q i ≤ p) :
    p ^ 2 + (∑ i ∈ I, (q i) ^ 2) ≤ p ∧
    p ^ 2 + (∑ i ∈ I, (q i) ^ 2) ≤ p ^ 2 + (1 - p) ^ 2 := by
  have squeeze (c : ℝ) (hc : ∀ i ∈ I, q i ≤ c) :
      (∑ i ∈ I, (q i) ^ 2) ≤ (∑ i ∈ I, q i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      simpa only [sq] using mul_le_mul_of_nonneg_left (hc i hi) (h0 i hi)
  have total : (∑ i ∈ I, q i) = 1 - p := by linarith
  have hp := squeeze p hmax
  have hq := squeeze (∑ i ∈ I, q i) (fun i hi => Finset.single_le_sum h0 hi)
  rw [total] at hp hq
  constructor <;> nlinarith only [hp, hq]

/-- A bound on collision entropy controls the excited-to-ground ratio.
The hypotheses on `p` follow from bounding the purity by the largest
probability and by the sum of the squared ground and excited masses. -/
theorem excited_ratio (h p : ℝ) (hh : h ≤ 1 / 11)
    (hp : 1 - h ≤ p) (hp1 : p ≤ 1) (hpur : 2 * p * (1 - p) ≤ h) :
    (1 - p) / p ≤ (5 / 9) * h := by
  have hp0 : 10 / 11 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hprod := mul_le_mul_of_nonneg_right hp0 (sub_nonneg.mpr hp1)
  have hp95 : 19 / 20 ≤ p := by nlinarith only [hprod, hpur, hh]
  have hsq : (19 / 20 : ℝ) ^ 2 ≤ p ^ 2 := by gcongr
  have hh0 : 0 ≤ h := le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hp1)) hpur
  have hweighted := mul_le_mul_of_nonneg_right hsq hh0
  apply (div_le_iff₀ hp_pos).mpr
  apply (mul_le_mul_iff_right₀ hp_pos).mp
  nlinarith only [hpur, hweighted, hh0]

/-- Doubling an inverse temperature squares every relative eigenvalue.
Here `r` is their sum away from the Perron state at the shorter time. -/
theorem squared_entropy (h p r s : ℝ) (hh : h ≤ 1 / 11)
    (hp : 1 - h ≤ p) (hp1 : p ≤ 1) (hpur : 2 * p * (1 - p) ≤ h)
    (hr : r = (1 - p) / p) (hs : s ≤ 2 * Real.log (1 + r ^ 2)) :
    s ≤ (50 / 81) * h ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hr0 : 0 ≤ r := hr ▸ div_nonneg (sub_nonneg.mpr hp1) hp_pos.le
  have hratio : r ≤ (5 / 9) * h := hr ▸ excited_ratio h p hh hp hp1 hpur
  have hsq := pow_le_pow_left₀ hr0 hratio 2
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + r ^ 2 by positivity)
  nlinarith only [hs, hsq, hlog]

/-- Summing the four increments for the successive coordinate doublings.
`s i` denotes the pressure increment with its volume weight included. -/
theorem four_direction_doubling (w : ℝ) (s : ℕ → ℝ)
    (hw : 0 ≤ w) (hsmall : w ≤ 1 / 1500) (hs : ∀ i < 4, 0 ≤ s i)
    (step : ∀ i < 4, (2 : ℝ) ^ i * (16 * w + ∑ j ∈ Finset.range i, s j) ≤ 1 / 11 →
      s i ≤ (25 / 81) * 2 ^ i * (16 * w + ∑ j ∈ Finset.range i, s j) ^ 2) :
    ∑ i ∈ Finset.range 4, s i ≤ 1339 * w ^ 2 := by
  have all (i : ℕ) (hi : i ≤ 4) :
      ∑ j ∈ Finset.range i, s j ≤ (25 / 81 : ℝ) * 17 ^ 2 * (2 ^ i - 1) * w ^ 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi4 : i < 4 := by omega
      have ih' := ih (by omega)
      have hpow : (2 : ℝ) ^ i ≤ 8 := by interval_cases i <;> norm_num
      have accumulated : ∑ j ∈ Finset.range i, s j ≤ w := by
        have hcoeff : (25 / 81 : ℝ) * 17 ^ 2 * (2 ^ i - 1) ≤ 1339 := by linarith
        have hbound := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg w)
        have hscaled := mul_le_mul_of_nonneg_right hsmall hw
        nlinarith only [ih', hbound, hscaled, hw]
      have hnn : 0 ≤ 16 * w + ∑ j ∈ Finset.range i, s j :=
        add_nonneg (by positivity) (Finset.sum_nonneg fun j hj =>
          hs j (lt_trans (Finset.mem_range.mp hj) hi4))
      have hupper : 16 * w + ∑ j ∈ Finset.range i, s j ≤ 17 * w := by linarith
      have hclock := mul_le_mul hpow hupper hnn (by norm_num : (0 : ℝ) ≤ 8)
      have hstep := step i hi4 (by linarith only [hclock, hsmall])
      have hsq := pow_le_pow_left₀ hnn hupper 2
      have hscaled := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ (25 / 81 : ℝ) * 2 ^ i by positivity)
      rw [Finset.sum_range_succ, pow_succ (2 : ℝ) i]
      linarith only [ih', hstep, hscaled]
  have h := all 4 (by decide)
  norm_num at h
  nlinarith only [h, sq_nonneg w]

/-- The four actual mixed transverse geometries can use different half-
clock pressures, purities and largest probabilities. The increasing
spatial sides enter only through componentwise pressure monotonicity.
`V` is the four-volume of the doubled cube. -/
theorem doubling_of_transfer_pressures (V small w : ℝ) (P half p : ℕ → ℝ)
    (hV : 0 < V) (hw : 0 ≤ w) (hsmall : w ≤ 1 / 1500)
    (hseed : V * (small - P 0) = 16 * w)
    (hmono : ∀ i < 4, half i ≤ small ∧ P (i + 1) ≤ P i)
    (hthermal : ∀ i < 4,
      let h := (2 : ℝ) ^ i * V * (half i - P i)
      1 - h ≤ p i ∧ p i ≤ 1 ∧ 2 * p i * (1 - p i) ≤ h ∧
      2 * (2 : ℝ) ^ i * (V * (P i - P (i + 1))) ≤
        2 * Real.log (1 + ((1 - p i) / p i) ^ 2)) :
    V * (P 0 - P 4) ≤ 1339 * w ^ 2 := by
  let s := fun i : ℕ => V * (P i - P (i + 1))
  have telescope (i : ℕ) : ∑ j ∈ Finset.range i, s j = V * (P 0 - P i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [s]
      ring
  rw [← telescope 4]
  apply four_direction_doubling w s hw hsmall
  · exact fun i hi => mul_nonneg hV.le (sub_nonneg.mpr (hmono i hi).2)
  intro i hi hclock
  let h := (2 : ℝ) ^ i * V * (half i - P i)
  let t := 16 * w + ∑ j ∈ Finset.range i, s j
  have ht : t = V * (small - P i) := by
    dsimp [t]
    rw [telescope, ← hseed]
    ring
  have hht : h ≤ 2 ^ i * t := by
    rw [ht]
    dsimp [h]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono i hi).1 _)
      (mul_nonneg (by positivity) hV.le)
  obtain ⟨hp, hp1, hpur, hlog⟩ := hthermal i hi
  have hh0 : 0 ≤ h := by change 1 - h ≤ p i at hp; linarith only [hp, hp1]
  have hh : h ≤ 1 / 11 := hht.trans hclock
  have hs := squared_entropy h (p i) ((1 - p i) / p i)
    (2 * (2 : ℝ) ^ i * s i) hh hp hp1 hpur rfl hlog
  have hsq := pow_le_pow_left₀ hh0 hht 2
  apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ) ^ i by positivity)).mp
  change 2 ^ i * s i ≤ 2 ^ i * (25 / 81 * 2 ^ i * t ^ 2)
  nlinarith only [hs, hsq]

/-- A common bound at one finite box forces exponential decay in its
dyadic multiples when the excess satisfies the quadratic recursion. -/
theorem iterate_doubling (v : ℕ → ℝ) (hnn : ∀ i, 0 ≤ v i)
    (hstart : v 0 ≤ 1 / 1500)
    (step : ∀ i, v i ≤ 1 / 1500 → v (i + 1) ≤ 1339 * (v i) ^ 2) (j : ℕ) :
    v j ≤ 1 / 1500 ∧ 1339 * v j ≤ (1339 * v 0) ^ (2 ^ j) := by
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    have hstep := step j ih.1
    have hshrink := mul_le_mul_of_nonneg_right ih.1 (hnn j)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1339) (hnn j)) ih.2 2
    constructor
    · nlinarith only [hstep, hshrink, ih.1, hnn j]
    · rw [pow_succ (2 : ℕ), pow_mul]
      nlinarith only [hstep, hsq]

end UnifiedTheory.Clay.YangMills.WilsonCubePressureDoubling
