/-
Finite algebra for WILSON_RECTANGLE_DEFICIT.md. Chords, exponential moment
upper bounds, and transport of the limiting levels are inputs.
The bounds below do not construct the limiting rectangles or the fields.
-/
import UnifiedTheory.Audit.WilsonScaleEndpoint
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonRectangleDeficit

/-- Corner weights preserve the central volume in four dimensions. -/
theorem volume_cancellation (b : ℝ) :
    b ^ 4 + 4 * b ^ 3 * b ^ 2 + 6 * b ^ 2 * (b ^ 2) ^ 2 + 4 * b * (b ^ 2) ^ 3 + (b ^ 2) ^ 4 =
      (b + 1) ^ 4 * b ^ 4 := by ring

theorem dyadic_weights (a b c d e w : ℝ) :
    81 * (((2 : ℝ) ^ 4 * a + 4 * 2 ^ 3 * b + 6 * 2 ^ 2 * c + 4 * 2 * d + e) / (2 + 1) ^ 4 - w) =
      16 * a + 32 * b + 24 * c + 8 * d + e - 81 * w := by ring

/-- Successively replace each coordinate by its center in (3). -/
theorem four_chords {b x u v w J : ℝ} (hb : 2 ≤ b)
    (h₁ : x ≤ (b + 1) * u) (h₂ : u ≤ (b + 1) * v)
    (h₃ : v ≤ (b + 1) * w) (h₄ : w ≤ (b + 1) * J) :
    x ≤ (b + 1) ^ 4 * J := by
  have hp : 0 ≤ b + 1 := by linarith
  calc
    _ ≤ (b + 1) * ((b + 1) * ((b + 1) * ((b + 1) * J))) :=
      h₁.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left
          (h₃.trans (mul_le_mul_of_nonneg_left h₄ hp)) hp)) hp)
    _ = _ := by ring

/-- The extrapolation numerator on a symmetric four-dimensional grid. -/
def ext4 (b a u v w d : ℝ) : ℝ :=
  b ^ 4 * a - 4 * b ^ 3 * u + 6 * b ^ 2 * v - 4 * b * w + d

/-- The four weights annihilate the nonconstant diagonal coefficients.
The five inputs are values at zero through four long coordinates. -/
theorem ext4_affine (b a u v w d : ℝ) :
    ext4 b (a + 4 * u + 6 * v + 4 * w + d)
      (a + (3 + b) * u + (3 + 3 * b) * v + (1 + 3 * b) * w + b * d)
      (a + (2 + 2 * b) * u + (1 + 4 * b + b ^ 2) * v + (2 * b + 2 * b ^ 2) * w + b ^ 2 * d)
      (a + (1 + 3 * b) * u + (3 * b + 3 * b ^ 2) * v + (3 * b ^ 2 + b ^ 3) * w + b ^ 3 * d)
      (a + 4 * b * u + 6 * b ^ 2 * v + 4 * b ^ 3 * w + b ^ 4 * d) =
      (b - 1) ^ 4 * a := by
  unfold ext4
  ring

def shift (b J x y z u v w : ℝ) : ℝ :=
  -4 * b ^ 3 * x + 6 * b ^ 2 * y - 4 * b * z + (1 - b ^ 4) * J +
    4 * b ^ 3 * u - 6 * b ^ 2 * v + 4 * b * w

/-- In order, x,y,z,u,v,w are r310,r220,r130,r031,r022,r013.
Both extrapolations have the same polynomial intercept P. -/
theorem shift_identity {b J x y z u v w Q Q' P : ℝ}
    (h : (b - 1) ^ 4 * Q = P - ext4 b 0 x y z J)
    (h' : (b - 1) ^ 4 * Q' = P - ext4 b J u v w 0) :
    (b - 1) ^ 4 * (Q' - Q) = shift b J x y z u v w := by
  rw [mul_sub, h', h]
  unfold shift ext4
  ring

theorem coefficient_signs {b : ℝ} (hb : 2 ≤ b) :
    6 * b * (b + 1) - 4 * b - 4 * b ^ 4 ≤ 0 ∧ 4 * b * (b + 1) - 6 * b ^ 2 ≤ 0 := by
  have hp : 0 ≤ b := by linarith
  have h₂ : 0 ≤ b ^ 2 - 4 := by nlinarith
  constructor
  · linarith only [mul_nonneg (sq_nonneg b) h₂,
      mul_nonneg hp (show 0 ≤ 5 * b - 1 by linarith)]
  · linarith only [mul_nonneg hp (sub_nonneg.mpr hb)]

/-- The three grid chords are sufficient for the sharp numerator in (4). -/
theorem shift_bound {b J x y z u v w : ℝ} (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hy : b * y ≤ (b + 1) * z) (hw : w ≤ (b + 1) * v) (hu : u ≤ (b + 1) * J - b * z) :
    shift b J x y z u v w ≤ (1 + 3 * b ^ 4 + 4 * b ^ 3) * J := by
  have hp : 0 < b := by linarith
  obtain ⟨h₁, h₂⟩ := coefficient_signs hb
  unfold shift
  linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ 6 * b by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 4 * b by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * b ^ 3 by positivity),
    mul_nonneg (show 0 ≤ b ^ 3 by positivity) hx,
    mul_nonpos_of_nonpos_of_nonneg h₁ hz, mul_nonpos_of_nonpos_of_nonneg h₂ hv]

def cost (b : ℝ) : ℝ := (1 + 3 * b ^ 4 + 4 * b ^ 3) / (b - 1) ^ 4

theorem extrapolation {b J x y z u v w Q Q' P : ℝ} (hb : 2 ≤ b)
    (h : (b - 1) ^ 4 * Q = P - ext4 b 0 x y z J)
    (h' : (b - 1) ^ 4 * Q' = P - ext4 b J u v w 0)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hy : b * y ≤ (b + 1) * z) (hw : w ≤ (b + 1) * v) (hu : u ≤ (b + 1) * J - b * z) :
    Q' - Q ≤ cost b * J := by
  have hp : 0 < b - 1 := by linarith
  unfold cost
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < (b - 1) ^ 4 by positivity),
    mul_comm (Q' - Q), shift_identity h h']
  exact shift_bound hb hx hz hv hy hw hu

theorem sharp_grid (b : ℝ) :
    shift b 1 0 0 0 (b + 1) 0 0 = 1 + 3 * b ^ 4 + 4 * b ^ 3 := by
  unfold shift
  ring

theorem costs : cost 2 = 81 ∧ cost 3 = 22 ∧ cost 4 = 1025 / 81 := by
  norm_num [cost]

theorem dyadic_threshold {j J B : ℝ} (h : B = 81 * J) :
    cost 2 * (j * J) < 1 ↔ j * B < 1 := by
  rw [costs.1, h]
  constructor <;> intro h' <;> linarith

theorem other_thresholds {x : ℝ} :
    (cost 3 * x < 1 ↔ x < 1 / 22) ∧
    (cost 4 * x < 1 ↔ x < 81 / 1025) := by
  rw [costs.2.1, costs.2.2]
  constructor <;> constructor <;> intro h <;> linarith


/-- The symmetric temporal difference cancels the affine interpolant. -/
theorem symmetric_residual {a b c l m r E : ℝ}
    (h : l + r = 2 * m) (ha : a ≤ l) (hb : m - b ≤ E) (hc : c ≤ r) :
    a + c - 2 * b ≤ 2 * E := by
  linarith

/-- The independent-copy identity for the variance with a finite level list. -/
theorem pair_variance {ι : Type*} (s : Finset ι) (p D : ι → ℝ)
    (h : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * (D i - D j) ^ 2) =
      2 * ((∑ i ∈ s, p i * D i ^ 2) - (∑ i ∈ s, p i * D i) ^ 2) := by
  calc
    _ = (∑ i ∈ s, p i * D i ^ 2) * (∑ i ∈ s, p i) +
        (∑ i ∈ s, p i) * (∑ i ∈ s, p i * D i ^ 2) -
        2 * ((∑ i ∈ s, p i * D i) * (∑ i ∈ s, p i * D i)) := by
      simp only [sum_mul_sum]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [h]; ring

/-- The finite-level form of (7). Inputs A,B are the two exponential tilts,
with the pointwise bound obtained by adding the opposite exponentials. -/
theorem variance_bound {ι : Type*} (s : Finset ι) (p D A B : ι → ℝ)
    {δ U : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (h : ∑ i ∈ s, p i = 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s,
       2 + δ ^ 2 * (D i - D j) ^ 2 ≤ A i * B j + B i * A j)
    (htilt : (∑ i ∈ s, p i * A i) * (∑ i ∈ s, p i * B i) ≤ U) :
    δ ^ 2 * ((∑ i ∈ s, p i * D i ^ 2) - (∑ i ∈ s, p i * D i) ^ 2) ≤ U - 1 := by
  have H : 2 * ((∑ i ∈ s, p i) * (∑ i ∈ s, p i)) +
      δ ^ 2 * (∑ i ∈ s, ∑ j ∈ s, p i * p j * (D i - D j) ^ 2) ≤
      (∑ i ∈ s, p i * A i) * (∑ i ∈ s, p i * B i) +
      (∑ i ∈ s, p i * B i) * (∑ i ∈ s, p i * A i) := by
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    linarith only [mul_le_mul_of_nonneg_left (hpair i hi j hj) (mul_nonneg (hp i hi) (hp j hj))]
  rw [pair_variance s p D h, h] at H
  linarith only [H, htilt]

/-- Four Taylor terms on the positive half-line suffice for both signs. -/
theorem exp_pair_nonneg {x : ℝ} (hx : 0 ≤ x) :
    2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  let P := 1 + x + x ^ 2 / 2 + x ^ 3 / 6
  have h : P ≤ Real.exp x := by
    have ht := Real.sum_le_exp_of_nonneg hx 4
    norm_num [sum_range_succ, Nat.factorial] at ht
    unfold P
    linarith only [ht]
  have h₁ : 0 ≤ Real.exp x + P - (2 + x ^ 2) := by
    have h₂ : 2 + x ^ 2 ≤ P + P := by
      unfold P
      linarith only [hx, show 0 ≤ x ^ 3 by positivity]
    linarith
  have h₂ : 0 ≤ P ^ 2 + 1 - (2 + x ^ 2) * P := by
    unfold P
    linarith only [show 0 ≤ x ^ 4 by positivity, show 0 ≤ x ^ 6 by positivity]
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply le_of_mul_le_mul_left _ (Real.exp_pos x)
  linarith only [h₂, he, mul_nonneg (sub_nonneg.mpr h) h₁]

theorem exp_pair (x : ℝ) :
    2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · exact exp_pair_nonneg hx
  · simpa only [neg_sq, neg_neg, add_comm (Real.exp (-x))] using
      exp_pair_nonneg (neg_nonneg.mpr hx)

/-- The finite version of (7) with actual real exponentials. -/
theorem exponential_variance {ι : Type*} (s : Finset ι) (p D : ι → ℝ)
    {δ U : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (h : ∑ i ∈ s, p i = 1)
    (htilt : (∑ i ∈ s, p i * Real.exp (δ * D i)) *
      (∑ i ∈ s, p i * Real.exp (-δ * D i)) ≤ U) :
    δ ^ 2 * ((∑ i ∈ s, p i * D i ^ 2) - (∑ i ∈ s, p i * D i) ^ 2) ≤ U - 1 := by
  apply variance_bound s p D (fun i => Real.exp (δ * D i))
    (fun i => Real.exp (-δ * D i)) hp h _ htilt
  intro i _ j _
  rw [← Real.exp_add, ← Real.exp_add, show δ * D i + -δ * D j = δ * (D i - D j) by ring,
    show - δ * D i + δ * D j = -(δ * (D i - D j)) by ring, ← mul_pow]
  exact exp_pair _

/-- The scalar entropy derivative identity in (9), with the differentiated
probabilities and normalizing exponent as hypotheses. -/
theorem entropy_derivative {ι : Type*} (s : Finset ι) (p D p' D' : ι → ℝ)
    {X' S' μ ν : ℝ} (hμ : ∑ i ∈ s, p i * D i = μ)
    (hν : ∑ i ∈ s, p i * D' i = ν)
    (hx : X' = -ν)
    (hp : ∀ i ∈ s, p' i = p i * (ν - D' i))
    (hs : S' = X' + ∑ i ∈ s, (p' i * D i + p i * D' i)) :
    S' = -(∑ i ∈ s, p i * (D i - μ) * D' i) := by
  have heq : (∑ i ∈ s, (p' i * D i + p i * D' i)) +
      (∑ i ∈ s, p i * (D i - μ) * D' i) =
      ν * (∑ i ∈ s, p i * D i) + (1 - μ) * (∑ i ∈ s, p i * D' i) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hp i hi]
    ring
  rw [hμ, hν] at heq
  linarith only [hs, hx, heq]

/-- Weighted Cauchy-Schwarz, in the squared form of (10). -/
theorem entropy_gradient {ι : Type*} (s : Finset ι) (p D D' : ι → ℝ)
    {μ S' : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : S' = -(∑ i ∈ s, p i * (D i - μ) * D' i)) :
    S' ^ 2 ≤ (∑ i ∈ s, p i * (D i - μ) ^ 2) * ∑ i ∈ s, p i * (D' i) ^ 2 := by
  rw [hs, neg_sq]
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) ?_
  intro i _
  ring

/-- A positive degree below the bulk degree has nonzero entropy coefficient. -/
theorem entropy_coefficient {p A : ℝ} (hp : p ≤ 3) (ha : 0 < A) :
    0 < (1 - p / 4) * A := mul_pos (by linarith) ha

open UnifiedTheory.Audit.WilsonScaleEndpoint

theorem defect_identity {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    (∑ i ∈ s, z i) - 2 * (∑ i ∈ s, z i ^ 2) + (∑ i ∈ s, z i ^ 3) =
      ∑ i ∈ s, z i * (1 - z i) ^ 2 := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- A top term z ≥ 1 controls its squared excess over one. -/
theorem top_clock {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) {k : ι} (hk : k ∈ s) (ht : 1 ≤ z k) :
    (z k - 1) ^ 2 ≤ (∑ i ∈ s, z i) - 2 * (∑ i ∈ s, z i ^ 2) + (∑ i ∈ s, z i ^ 3) := by
  rw [defect_identity]
  calc
    _ = 1 * (1 - z k) ^ 2 := by ring
    _ ≤ z k * (1 - z k) ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ ≤ _ := single_le_sum (f := fun i => z i * (1 - z i) ^ 2)
      (fun i hi => mul_nonneg (hz i hi) (sq_nonneg _)) hk

theorem count_marks {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    (∑ i ∈ s, mark (z i)) = ((s.filter fun i => 1 / 2 ≤ z i).card : ℝ) := by
  classical
  simp [mark]

/-- Simultaneously bound the clock defect and the rounded count error
from an absolute error e on each of the three traces. -/
theorem rounding_errors {a b c W N e : ℝ}
    (ha : |a - W| ≤ e) (hb : |b - W| ≤ e) (hc : |c - W| ≤ e)
    (hN : |N - (3 * b - 2 * c)| ≤ 6 * (a - 2 * b + c)) :
    a - 2 * b + c ≤ 4 * e ∧ |N - W| ≤ 29 * e := by
  rw [abs_le] at ha hb hc hN
  rw [abs_le]
  constructor
  · linarith
  · constructor <;> linarith

theorem three_clock_rounding {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    {W e : ℝ} (hz : ∀ i ∈ s, 0 ≤ z i)
    (h₁ : |(∑ i ∈ s, z i) - W| ≤ e)
    (h₂ : |(∑ i ∈ s, z i ^ 2) - W| ≤ e)
    (h₃ : |(∑ i ∈ s, z i ^ 3) - W| ≤ e) :
    |((s.filter fun i => 1 / 2 ≤ z i).card : ℝ) - W| ≤ 29 * e := by
  rw [← count_marks]
  exact (rounding_errors h₁ h₂ h₃ (three_traces s z hz)).2

/-- The signed combination at the two overlapping scales. -/
def potential (a b c d : ℝ) : ℝ := -14 * a + 12 * b - 11 * c + d

theorem potential_affine (a b c d e : ℝ) :
    potential (a + 4 * b + 6 * c + 4 * d + e)
      (a + 5 * b + 9 * c + 7 * d + 2 * e)
      (a + 6 * b + 13 * c + 12 * d + 4 * e)
      (a + 8 * b + 24 * c + 32 * d + 16 * e) =
    -12 * a - 54 * b - 95 * c - 72 * d - 18 * e := by
  unfold potential
  ring

theorem area_cancellation (a b c d e : ℝ) :
    a + 13 * b + 60 * c + 112 * d + 64 * e -
      10 * (a + 4 * b + 6 * c + 4 * d + e) =
    (-12 * a - 54 * b - 95 * c - 72 * d - 18 * e) -
    (-12 * a - 54 * (2 * b) - 95 * (4 * c) - 72 * (8 * d) - 18 * (16 * e)) / 4 := by
  ring

/-- Four separate concavity bounds, dropping nonnegative terms. -/
theorem area_residual {a b c d e J : ℝ}
    (ha : 2 * a ≤ 3 * b) (hb : 2 * b ≤ 3 * c)
    (hc : 2 * c + d ≤ 3 * J) (hd : e ≤ 3 * d) :
    12 * a - 11 * b + 9 / 2 * J - 3 * d + 11 / 4 * e ≤ 81 / 4 * J := by
  linarith

theorem area_step {F X T T' J : ℝ} (D : ℝ) (hf : 64 * D ≤ F)
    (hc : F - 10 * X ≤ T - T' / 4 + 81 / 4 * J) :
    16 * D ≤ 81 * J + 4 * T - T' + 40 * (X - 6 * D) := by
  linarith

theorem three_clock_score {a b d e : ℝ} :
    (2 * a * d + 4 * b * e) ^ 2 ≤
    (2 * a ^ 2 + 16 * b ^ 2) * (2 * d ^ 2 + e ^ 2) := by
  linarith only [sq_nonneg (a * e - 4 * b * d)]

end UnifiedTheory.Audit.WilsonRectangleDeficit
