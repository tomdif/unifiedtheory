import Mathlib

/-! Two estimates for comparing bounded path tests on different Wilson boxes. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.LocalWilsonSlabTilt

/-- In the Perron direction a centered slab perturbation has zero linear
term. On the perpendicular directions its unperturbed norm is at most
`1 - d`. This bound on the resulting bilinear form allows different
unit left and right vectors, as required for a time-asymmetric test. -/
theorem centered_slab_pairing (a b p s d u : ℝ)
    (hx : a ^ 2 + b ^ 2 = 1) (hy : p ^ 2 + s ^ 2 = 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) (hsmall : 4 * u ≤ d) :
    a * p + 2 * u * (a * s + b * p) + (1 - d + 2 * u) * b * s ≤
      1 + 8 * u ^ 2 / d := by
  let L := a * p + 2 * u * (a * s + b * p) + (1 - d + 2 * u) * b * s
  have identity : 8 * u ^ 2 + d * (1 - L) =
      d / 2 * (a - p) ^ 2 + d * (1 - d + 2 * u) / 2 * (b - s) ^ 2 +
      (2 * u * a - d * s / 2) ^ 2 + (2 * u * p - d * b / 2) ^ 2 +
      4 * u ^ 2 * (b ^ 2 + s ^ 2) + d * (d - 4 * u) / 4 * (b ^ 2 + s ^ 2) := by
    dsimp [L]
    linear_combination -(4 * u ^ 2 + d / 2) * hx - (4 * u ^ 2 + d / 2) * hy
  have hdiag : 0 ≤ 1 - d + 2 * u := by linarith
  have hrem : 0 ≤ d - 4 * u := sub_nonneg.mpr hsmall
  have total : 0 ≤ 8 * u ^ 2 + d * (1 - L) := by rw [identity]; positivity
  change L ≤ 1 + 8 * u ^ 2 / d
  calc
    L ≤ (d + 8 * u ^ 2) / d := (le_div_iff₀ hd).mpr (by linarith only [total])
    _ = 1 + 8 * u ^ 2 / d := by rw [add_div, div_self hd.ne']

/-- The finite-alphabet entropy inequality for the actual expectation
of a local test against the log moment-generating function of a
comparison law. No bound on the cardinality of the alphabet occurs. -/
theorem local_entropy_comparison {ι : Type*} [Fintype ι] [Nonempty ι]
    (p q f : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i, p i = 1) :
    ∑ i, p i * f i ≤
      (∑ i, p i * Real.log (p i / q i)) + Real.log (∑ i, q i * Real.exp (f i)) := by
  let Z := ∑ i, q i * Real.exp (f i)
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos _))
    Finset.univ_nonempty
  have point (i : ι) : p i * (f i - Real.log (p i / q i) - Real.log Z) ≤
      q i * Real.exp (f i) / Z - p i := by
    let t := q i * Real.exp (f i) / (p i * Z)
    have ht : 0 < t := div_pos (mul_pos (hq i) (Real.exp_pos _)) (mul_pos (hp i) hZ)
    have hlog : Real.log t = f i - Real.log (p i / q i) - Real.log Z := by
      dsimp [t]
      rw [Real.log_div (mul_ne_zero (hq i).ne' (Real.exp_pos _).ne')
        (mul_ne_zero (hp i).ne' hZ.ne'), Real.log_mul (hq i).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_mul (hp i).ne' hZ.ne', Real.log_div (hp i).ne' (hq i).ne']
      ring
    rw [← hlog]
    calc
      p i * Real.log t ≤ p i * (t - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) (hp i).le
      _ = q i * Real.exp (f i) / Z - p i := by
        dsimp [t]
        field_simp [(hp i).ne', hZ.ne']
  have total := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => point i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    hp_sum, one_mul] at total
  change _ ≤ Z / Z - 1 at total
  rw [div_self hZ.ne'] at total
  change _ ≤ _ + Real.log Z
  linarith

end UnifiedTheory.Clay.YangMills.LocalWilsonSlabTilt
