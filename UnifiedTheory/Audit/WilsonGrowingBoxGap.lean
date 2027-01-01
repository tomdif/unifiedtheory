/-
Finite comparisons for WILSON_GROWING_BOX_GAP.md. The Wilson estimates, charts
and identification of the spectral and Dirichlet quantities are analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonGrowingBoxGap

/-- Discrete cancellation against a constant temporal face on one segment. -/
theorem segment_sum (v : ℕ → ℝ) (w : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, w * (v (i + 1) - v i)) = w * (v n - v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Pointwise term of the first color trace in the Jacobian expansion. -/
theorem skew_color (a b c x y z : ℝ) :
    x * (b * z - c * y) + y * (c * x - a * z) + z * (a * y - b * x) = 0 := by
  ring

/-- Strict chart error relative to the vertical gradient forces uniqueness. -/
theorem pinned_unique (d r : ℝ) (hd : 0 ≤ d) (hr : r ≤ d / 2)
    (hproj : d ≤ r) : d = 0 := by
  linarith

theorem cubic_balance (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- Here a is the exponent of N, m scales as b^(1/5), k as b^(2/5).
    Keep the affine price AFTER the global rather than layerwise estimate. -/
theorem costs (a : ℝ) (ha : 3 / 10 ≤ a) (hb : a ≤ 2 / 5) :
    let goal := a + 3 / 5
    3 * a - 1 / 5 ≤ goal ∧
    2 * a + 1 / 5 ≤ goal ∧
    5 * a / 2 ≤ goal ∧
    6 / 5 - a ≤ goal ∧
    3 * a + 2 / 5 - 2 / 3 ≤ goal ∧
    3 * a + 2 / 5 - a - 1 / 3 ≤ goal ∧
    3 * a + 1 / 5 - 1 / 2 ≤ goal ∧
    3 * a + 1 / 2 - a - 2 / 5 ≤ goal ∧
    1 + a - 2 / 5 = goal ∧
    a + (1 / 5 + 1) / 2 = goal ∧
    2 * (2 / 5) ≤ 3 * a := by
  dsimp
  repeat' first | constructor | linarith

/-- Within this comparison the bridge duration and the seam term collide. -/
theorem clock_limit (a s : ℝ) (h₁ : 3 * a - s ≤ 1) (h₂ : 2 * a + s ≤ 1) :
    a ≤ 2 / 5 := by
  linarith

/-- Log normalization of the longer lower kernel from the shorter one. -/
theorem two_clocks (short long pressure vacuum m k error : ℝ)
    (hkm : m ≤ k) (hp : vacuum ≤ pressure + error)
    (hl : short + (k - m) * pressure - error ≤ long) :
    short - m * vacuum - (1 + k - m) * error ≤ long - k * vacuum := by
  linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hkm)]

theorem good_mass (p q cross : ℝ) (hp : 99 / 100 ≤ p) (hq : 99 / 100 ≤ q)
    (h : cross ^ 2 ≤ (1 - p) * (1 - q)) :
    98 / 100 ≤ p * q - cross ^ 2 := by
  linarith

/-- Combine the restricted Dirichlet estimate with the k-step upper loss. -/
theorem spectral_extract (p q cross k loss w : ℝ)
    (hp : 99 / 100 ≤ p) (hq : 99 / 100 ≤ q)
    (h : cross ^ 2 ≤ (1 - p) * (1 - q)) (hw : 0 ≤ w)
    (hdir : w / 4 * (p * q - cross ^ 2) ≤ k * loss) :
    49 / 200 * w ≤ k * loss := by
  linarith [mul_le_mul_of_nonneg_left (good_mass p q cross hp hq h) hw]

/-- Unnormalized numerator of the longitudinal trial on 0,...,j. -/
def pulse (j t : ℝ) := (j - t) * (j - 1 - 3 * t)

def primitive (j t : ℝ) := t * (j + 1 - t) * (j - t)

theorem pulse_sum (j : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, pulse j i) = primitive j n := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    unfold pulse primitive
    ring

theorem pulse_zero (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), pulse j i) = 0 := by
  rw [pulse_sum, Nat.cast_add, Nat.cast_one]
  unfold primitive
  ring

/-- Power balance in the periodic slab. All the polynomial inequalities
    are non-strict. Logarithmic factors require a strict final margin. -/
theorem periodic_costs (a : ℝ) (ha : 2 / 5 ≤ a) (hb : a ≤ 5 / 12) :
    let goal := a + 7 / 12
    3 * a - 1 / 4 ≤ goal ∧
    2 * a + 1 / 8 ≤ goal ∧
    a + 1 / 2 ≤ goal ∧
    3 * a + 5 / 12 - 2 / 3 ≤ goal ∧
    3 * a + 5 / 12 - a - 1 / 3 ≤ goal ∧
    3 * a + 1 / 4 - 1 / 2 ≤ goal ∧
    3 * a + 1 / 2 - a - 5 / 12 ≤ goal ∧
    1 + a - 5 / 12 = goal ∧
    2 * (5 / 12) ≤ 3 * a ∧
    a + 5 / 12 ≤ goal := by
  dsimp
  repeat' first | constructor | linarith

/-- Balancing V/m and m V/sqrt b forces a ≤ 5/12 in this proof. -/
theorem periodic_limit (a s : ℝ) (h₁ : 3 * a - s ≤ 1)
    (h₂ : 3 * a + s - 1 / 2 ≤ 1) : a ≤ 5 / 12 := by
  linarith

/-- The clipped shell has an independent sign symmetry in each color.
    Averaging over its eight sign changes removes every nonconstant term
    in a shifted alternating monomial. Setting c = 0, z = 1 gives a pair. -/
theorem shell_signs (x y z a b c : ℝ) :
    (x + a) * (y + b) * (z + c) + (x + a) * (y + b) * (z - c) +
    (x + a) * (y - b) * (z + c) + (x + a) * (y - b) * (z - c) +
    (x - a) * (y + b) * (z + c) + (x - a) * (y + b) * (z - c) +
    (x - a) * (y - b) * (z + c) + (x - a) * (y - b) * (z - c) = 8 * x * y * z := by
  ring

/-- A spatially low field may oscillate arbitrarily fast in time.
    Retain its free quadratic term before absorbing its interaction. -/
theorem shell_low (x r : ℝ) : -(r ^ 2) / 2 ≤ x ^ 2 / 2 + x * r := by
  nlinarith [sq_nonneg (x + r)]

/-- Exact decoupling in one longitudinal spatial frequency. The first
    inner product is on time edges and the second on all site layers.
    Here da and adjB are paired by the stated adjoint identity. -/
theorem shell_divergence {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a adjB : ι → ℝ) (B da : κ → ℝ) (s : ℝ)
    (h : ∑ j ∈ J, da j * B j = ∑ i ∈ I, a i * adjB i) :
    (∑ j ∈ J, (da j - s * B j) ^ 2) + (∑ i ∈ I, (s * a i + adjB i) ^ 2) =
    (∑ j ∈ J, ((da j) ^ 2 + s ^ 2 * (B j) ^ 2)) +
    (∑ i ∈ I, (s ^ 2 * (a i) ^ 2 + (adjB i) ^ 2)) := by
  have h₁ : (∑ j ∈ J, (da j - s * B j) ^ 2) =
      (∑ j ∈ J, ((da j) ^ 2 + s ^ 2 * (B j) ^ 2)) - 2 * s * (∑ j ∈ J, da j * B j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h₂ : (∑ i ∈ I, (s * a i + adjB i) ^ 2) =
      (∑ i ∈ I, (s ^ 2 * (a i) ^ 2 + (adjB i) ^ 2)) + 2 * s * (∑ i ∈ I, a i * adjB i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₁, h₂, h]
  ring

/-- In the scalar Gaussian integral r is the square root of det A det B.
    The two endpoint densities contribute 1/s^2 after the orbit factor. -/
theorem shell_determinant (s A B r : ℝ) (hs : 0 < s) (hB : 0 < B) (hr : 0 < r)
    (h : A = s ^ 2 * B) (hdet : r ^ 2 = A * B) :
    A / (r * s ^ 2) = 1 / s := by
  have e : (r - s * B) * (r + s * B) = 0 := by
    rw [h] at hdet
    nlinarith
  have hzero := (mul_eq_zero.mp e).resolve_right (ne_of_gt (by positivity))
  rw [sub_eq_zero.mp hzero, h, div_eq_div_iff (by positivity) hs.ne']
  ring

/-- Power expenditure for m = N, k of order sqrt b. No estimate here
    discards the logarithms at equality in the upper side exponent. -/
theorem shell_costs (a : ℝ) (lo : 1 / 6 ≤ a) (hi : a ≤ 1 / 2) :
    let goal := a + 1 / 2
    4 * a - 1 ≤ 2 * a ∧
    3 * a / 2 ≤ 2 * a ∧
    2 * a ≤ goal ∧
    3 * a - 1 / 2 ≤ goal ∧
    3 * a + 1 / 2 - 2 * a = goal ∧
    1 + 3 * a - 2 * a - 1 / 2 = goal ∧
    1 / 2 ≤ 3 * a ∧ goal ≤ 1 := by
  dsimp
  repeat' first | constructor | linarith

/-- No other bridge exponent t can improve both remaining costs. -/
theorem shell_clock (a t c : ℝ) (hp : a + t ≤ c) (hw : 1 + a - t ≤ c) :
    a + 1 / 2 ≤ c := by
  linarith

end UnifiedTheory.Audit.WilsonGrowingBoxGap
