import Mathlib

/-! Three values of a reflected two-point function around the midpoint of
a finite time circle determine a comparison for its later heat ratios. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonMidpointHeatRatio

/-- For x = cosh(z), the excess in the two midpoint differences has a
nonnegative integrand, including for transitions of zero energy. -/
theorem midpoint_excess {ι : Type*} [Fintype ι] (w x : ι → ℝ) :
    (∑ i, w i * ((2 * (x i) ^ 2 - 1) - 1)) -
        4 * (∑ i, w i * (x i - 1)) = 2 * ∑ i, w i * (x i - 1) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Reweighting a positive sum by a function ordered with the energy
cannot reduce the weighted mean energy. Unnormalized weights suffice. -/
theorem ordered_weight_covariance {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (horder : ∀ i j, 0 ≤ (x i - x j) * (y i - y j)) :
    (∑ i, w i * x i) * (∑ i, w i * y i) ≤
      (∑ i, w i) * ∑ i, w i * (x i * y i) := by
  classical
  have hpos : 0 ≤ ∑ i, ∑ j, w i * w j * ((x i - x j) * (y i - y j)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (horder i j)))
  have hterm (i j : ι) :
      w i * w j * ((x i - x j) * (y i - y j)) =
        (w i * (x i * y i)) * w j - (w i * x i) * (w j * y j) -
        (w i * y i) * (w j * x j) + w i * (w j * (x j * y j)) := by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hpos
  linarith only [hpos]

/-- A positive comparison sequence propagates the ratio bound from the
midpoint to every later index. No division by a heat norm is needed. -/
theorem midpoint_ratio_propagation (G B : ℕ → ℝ) (x : ℝ)
    (hB : ∀ j, 0 ≤ B j)
    (hstart : G 0 * B 1 ≤ G 1 * B 0)
    (hcomparison : ∀ j, B (j + 2) + B j = 2 * x * B (j + 1))
    (hheat : ∀ j, 2 * x * G (j + 1) ≤ G (j + 2) + G j) :
    ∀ j, G j * B (j + 1) ≤ G (j + 1) * B j := by
  intro j
  induction j with
  | zero => exact hstart
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right (hheat j) (hB (j + 1))
    have he := congrArg (fun z : ℝ => G (j + 1) * z) (hcomparison j)
    dsimp at he
    change G (j + 1) * B (j + 2) ≤ G (j + 2) * B (j + 1)
    nlinarith only [h, he, ih]

/-- Set u = exp(-δz), v = exp(-(j-δ)z). The later/reference
ratio of a single transition exceeds its one-sided heat by this
explicit correction, with a denominator bounded below by one. -/
theorem single_transition_reflection_correction (u v : ℝ) :
    u * (1 + v ^ 2) / (1 + (u * v) ^ 2) - u =
      u * v ^ 2 * (1 - u ^ 2) / (1 + (u * v) ^ 2) := by
  have hd : 1 + (u * v) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- A fraction c of the reference heat with one-sided survival at
most q gives a contraction, up to the finite-circle correction ε. -/
theorem contraction_from_visible_frequency {ι : Type*} [Fintype ι]
    [DecidableEq ι] (band : Finset ι) (w d s : ι → ℝ) (q c ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hq : q ≤ 1) (hmass : c ≤ ∑ i ∈ band, w i)
    (hd : ∀ i, d i ≤ 1) (hband : ∀ i ∈ band, d i ≤ q)
    (hreflect : ∀ i, s i ≤ d i + ε) :
    ∑ i, w i * s i ≤ 1 - c * (1 - q) + ε := by
  classical
  have hpoint (i : ι) :
      w i * s i ≤ w i * (1 + ε) - (if i ∈ band then w i * (1 - q) else 0) := by
    by_cases hi : i ∈ band
    · simp only [if_pos hi]
      have h := (hreflect i).trans (add_le_add_left (hband i hi) ε)
      nlinarith only [mul_le_mul_of_nonneg_left h (hw i)]
    · simp only [if_neg hi, sub_zero]
      exact mul_le_mul_of_nonneg_left
        ((hreflect i).trans (add_le_add_left (hd i) ε)) (hw i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
    Finset.sum_ite_mem, Finset.univ_inter] at hsum
  nlinarith only [hsum, mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr hq)]

end UnifiedTheory.Clay.YangMills.WilsonMidpointHeatRatio
