/-
Finite inequalities for WILSON_FINITE_WALL.md. The Wilson disintegration,
kernel bounds and spectral identities remain analytic inputs.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonFiniteWall

/-- Combine bounds on the projected and discarded pieces of a vector. -/
theorem projection_bound {E : Type*} [SeminormedAddCommGroup E] (g e : E)
    {Q H V ε : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ V)
    (hq : Q ≤ ‖g + e‖ ^ 2) (hg : ‖g‖ ^ 2 ≤ H) (he : ‖e‖ ^ 2 ≤ ε ^ 2 * V) :
    Real.sqrt Q ≤ Real.sqrt H + ε * Real.sqrt V := by
  have h₁ := (Real.le_sqrt (norm_nonneg g) ((sq_nonneg _).trans hg)).mpr hg
  have h₂ : ‖e‖ ≤ ε * Real.sqrt V := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hv]
    exact he
  exact ((Real.sqrt_le_left (norm_nonneg _)).mpr hq).trans
    ((norm_add_le g e).trans (add_le_add h₁ h₂))

/-- The positive measure on a signed energy band costs r² at r = exp θ. -/
theorem signed_band {B Q H V ε r : ℝ}
    (hb : B ≤ r ^ 2 * Q) (h : Real.sqrt Q ≤ Real.sqrt H + ε * Real.sqrt V) :
    B ≤ r ^ 2 * (Real.sqrt H + ε * Real.sqrt V) ^ 2 :=
  hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp h).2 (sq_nonneg _))

/-- Separate a single Poisson-labelled coordinate at a fixed cell pair. -/
theorem poisson_split (i j u v : ℝ) (R : ℕ) :
    Real.exp ((i + u) * (j + v)) * Real.exp (-(u * v)) * (u * v) ^ R / R.factorial =
      (Real.exp (i * j) / R.factorial) *
        (Real.exp (j * u) * u ^ R) * (Real.exp (i * v) * v ^ R) := by
  rw [← Real.exp_add, show (i + u) * (j + v) + -(u * v) =
    i * j + j * u + i * v by ring, Real.exp_add, Real.exp_add, mul_pow]
  ring

/-- Elementary bounds for the inverse length of a perturbed unit vector. -/
theorem inverse_length {u : ℝ} (hu : 0 ≤ u) :
    1 - u / 2 ≤ 1 / Real.sqrt (1 + u) ∧ 1 / Real.sqrt (1 + u) ≤ 1 := by
  have h₁ : 1 ≤ Real.sqrt (1 + u) := Real.one_le_sqrt.mpr (by linarith)
  have h₂ : Real.sqrt (1 + u) ≤ 1 + u / 2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg u])
  constructor
  · have ha : 1 - u / 2 ≤ 1 / (1 + u / 2) :=
      (le_div_iff₀ (by positivity : 0 < 1 + u / 2)).mpr (by nlinarith [sq_nonneg u])
    exact ha.trans (one_div_le_one_div_of_le (by linarith) h₂)
  · exact (div_le_iff₀ (by linarith : 0 < Real.sqrt (1 + u))).mpr (by linarith)

/-- Trial coefficient and temporal defect in the tilt. -/
def a : ℝ := 1 / 128
def defect (t : ℝ) : ℝ := 1 - t ^ 2
def scale (t : ℝ) : ℝ := 1 / Real.sqrt (1 + a ^ 2 * defect t)

theorem defect_bounds {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) :
    0 ≤ defect t ∧ defect t ≤ 1 := by
  unfold defect
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  · linarith [sq_nonneg t]

/-- Squared chord paid by each spatially displaced link. -/
theorem spatial_shift {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) :
    2 * (1 - scale t) ≤ a ^ 2 * defect t ∧ scale t ≤ 1 := by
  have h : 1 - a ^ 2 * defect t / 2 ≤ scale t ∧ scale t ≤ 1 :=
    inverse_length (mul_nonneg (sq_nonneg a) (defect_bounds hl hu).1)
  exact ⟨by linarith only [h.1], h.2⟩

/-- The net price after allowing the full quadratic error of the tilt. -/
theorem temporal_gain {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) :
    (1 + t) * (1 - scale t) - a * scale t * defect t + 16 * a ^ 2 * defect t ≤
      -(defect t) / 512 := by
  obtain ⟨hd, hd'⟩ := defect_bounds hl hu
  have hm := spatial_shift hl hu
  have h₁ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hm.2)
  have h₂ : 1 - a ^ 2 ≤ scale t := by
    linarith only [hm.1, sq_nonneg a, mul_le_mul_of_nonneg_left hd' (sq_nonneg a)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ hd
  have h₄ := hm.1
  unfold a at h₃ h₄ ⊢
  linarith only [h₁, h₃, h₄, hd]

/-- Four scalar cell errors of magnitude at most one have length at most two. -/
theorem quaternion_rounding (u : Fin 4 → ℝ)
    (hu : ∀ k, |u k| ≤ 1) : Real.sqrt (∑ k, (u k) ^ 2) ≤ 2 := by
  apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr
  calc
    _ ≤ ∑ _k : Fin 4, (1 : ℝ) := by
      apply sum_le_sum
      intro k _
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hu k)
    _ = 2 ^ 2 := by norm_num

/-- Two roundings, allowing a sign of modulus one. -/
theorem rounded_chord {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y i j : E) {b σ : ℝ} (hb : 0 ≤ b) (hs : |σ| = 1)
    (hi : ‖i - Real.sqrt b • x‖ ≤ 2) (hj : ‖j - Real.sqrt b • y‖ ≤ 2) :
    ‖i - σ • j‖ ^ 2 ≤ 2 * b * ‖x - σ • y‖ ^ 2 + 32 := by
  have he : ‖(i - Real.sqrt b • x) - σ • (j - Real.sqrt b • y)‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hs]
    linarith
  have h : ‖i - σ • j‖ ≤ Real.sqrt b * ‖x - σ • y‖ + 4 := by
    rw [show i - σ • j = Real.sqrt b • (x - σ • y) +
         ((i - Real.sqrt b • x) - σ • (j - Real.sqrt b • y)) by
          rw [smul_sub, smul_sub, smul_comm σ (Real.sqrt b)]
          abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ he)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hsq.trans ?_
  have hp := sq_nonneg (Real.sqrt b * ‖x - σ • y‖ - 4)
  have heq : (Real.sqrt b * ‖x - σ • y‖) ^ 2 = b * ‖x - σ • y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb]
  linarith only [hp, heq]

/-- On unit quaternions use the better of the two signs. The chosen sign
for the discrete cells can differ from the sign of the continuous dot. -/
theorem cell_shift {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y i j : E) {b t σ τ : ℝ} (hb : 0 ≤ b)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : inner ℝ x y = t)
    (hl : -1 ≤ t) (hu : t ≤ 1) (hs : |σ| = 1) (hm : σ * t = |t|)
    (hi : ‖i - Real.sqrt b • x‖ ≤ 2) (hj : ‖j - Real.sqrt b • y‖ ≤ 2)
    (hpick : ‖i - τ • j‖ ≤ ‖i - σ • j‖) :
    ‖i - τ • j‖ ^ 2 ≤ 4 * b * defect t + 32 := by
  have hxy : ‖x - σ • y‖ ^ 2 = 2 * (1 - |t|) := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      hx, hy, ht, hs, hm]
    ring
  have h₁ : |t| ≤ 1 := abs_le.mpr ⟨hl, hu⟩
  have h₂ : 1 - |t| ≤ defect t := by
    unfold defect
    have h₃ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg t)
    rw [← sq, sq_abs] at h₃
    linarith
  have h := rounded_chord x y i j hb hs hi hj
  rw [hxy] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) hpick 2).trans (h.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h₂ hb]

/-- Three spatial links per vertex produce the additive term in (9). -/
theorem total_shift {ι : Type*} (s : Finset ι) (c t : ι → ℝ) {b V : ℝ}
    (hsize : (s.card : ℝ) = 3 * V)
    (h : ∀ i ∈ s, c i ^ 2 ≤ 4 * b * defect (t i) + 32) :
    ∑ i ∈ s, c i ^ 2 ≤ 4 * b * (∑ i ∈ s, defect (t i)) + 96 * V := by
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hsize]
  linarith

/-- The rejection threshold in (5) covers the extra step cost of (10). -/
theorem rejection_exponent {A B D V b S d : ℝ} (hv : 0 ≤ V)
    (hD : D = 96 + 2048 * (2 * B + 2 * A + 32))
    (hS : b * S ≤ B * V) (hd : D * V < 4 * b * d + 96 * V) :
    22 * V + 2 * b * S - b * d / 512 ≤ -(2 * A + 9) * V := by
  rw [hD] at hd
  linarith only [hS, hd, hv]

/-- A scalar power loss, valid also for an unnormalized transfer. -/
theorem power_drop {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) (h : ℕ) :
    p ^ (h + 1) - q ^ (h + 1) ≤ ((h : ℝ) + 1) * p ^ h * (p - q) := by
  have hp₀ := hq.trans hp
  induction h with
  | zero => simp
  | succ h ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hp₀
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hp (h + 1))
      (sub_nonneg.mpr hp)
    rw [Nat.cast_succ, pow_succ p (h + 1), pow_succ q (h + 1)]
    rw [pow_succ p h] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

/-- Finite ordered eigenvalue lists. The input loss is the sum of gaps
of the individual eigenvalues, and M bounds the original top eigenvalue. -/
theorem finite_trace_drop {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    {M ε : ℝ} (hM : 0 ≤ M) (hq : ∀ i ∈ s, 0 ≤ q i) (hp : ∀ i ∈ s, q i ≤ p i)
    (htop : ∀ i ∈ s, p i ≤ M) (hloss : ∑ i ∈ s, (p i - q i) ≤ ε)
    (h : ℕ) :
    (∑ i ∈ s, p i ^ (h + 1)) - ∑ i ∈ s, q i ^ (h + 1) ≤
      ((h : ℝ) + 1) * M ^ h * ε := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hloss
    (by positivity : 0 ≤ ((h : ℝ) + 1) * M ^ h))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  refine (power_drop (hq i hi) (hp i hi) h).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((hq i hi).trans (hp i hi)) (htop i hi) h) (by positivity))
    (sub_nonneg.mpr (hp i hi))

end UnifiedTheory.Audit.WilsonFiniteWall
