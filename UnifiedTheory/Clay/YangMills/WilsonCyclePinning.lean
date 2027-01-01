/-
The exact six-spin forcing identity in
external/yang_mills/UniformConditionalPriceOfEitherWilsonCubeSign.txt, section 2.
This is finite-dimensional conditional score coercivity, not a mass-gap claim.
The algebra works in any real inner product space and for any finite permutation.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonCyclePinning

open scoped BigOperators InnerProductSpace

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Neighbor-canceling forcing fields for a finite cyclic/permutation graph. -/
def forcingField (σ : Equiv.Perm ι) (x : ι → E) (i : ι) : E :=
  (4 : ℝ) • x i - x (σ.symm i) - x (σ i)

/-- The original nearest-neighbor score with its prescribed linear fields. -/
def score (σ : Equiv.Perm ι) (k g : ι → E) : ℝ :=
  ∑ i, (⟪g i, g (σ i)⟫_ℝ + ⟪k i, g i⟫_ℝ)

/-- Exact score loss: no small-displacement or approximate-stationarity assumption. -/
theorem score_loss_identity (σ : Equiv.Perm ι) (x g : ι → E)
    (hx : ∀ i, ‖x i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    score σ (forcingField σ x) x - score σ (forcingField σ x) g =
      2 * ∑ i, ‖g i - x i‖ ^ 2 -
        ∑ i, ⟪g i - x i, g (σ i) - x (σ i)⟫_ℝ := by
  classical
  have hshift :
      (∑ i, ⟪x (σ.symm i), g i - x i⟫_ℝ) =
        ∑ i, ⟪x i, g (σ i) - x (σ i)⟫_ℝ := by
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.sum_comp σ (fun i => ⟪x (σ.symm i), g i - x i⟫_ℝ)).symm
  unfold score
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, (2 * ‖g i - x i‖ ^ 2 -
        ⟪g i - x i, g (σ i) - x (σ i)⟫_ℝ +
        (⟪x (σ.symm i), g i - x i⟫_ℝ -
          ⟪x i, g (σ i) - x (σ i)⟫_ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [forcingField, norm_sub_sq_real, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, hg]
      rw [real_inner_comm (g i) (x i), real_inner_comm (x (σ i)) (x i),
        real_inner_comm (x (σ i)) (g i)]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hshift]
      ring

/-- A finite permutation cannot make the neighbor inner product exceed the
total squared norm. This is the precise cyclic estimate used for the margin. -/
theorem neighbor_sum_le (σ : Equiv.Perm ι) (d : ι → E) :
    (∑ i, ⟪d i, d (σ i)⟫_ℝ) ≤ ∑ i, ‖d i‖ ^ 2 := by
  classical
  have hpoint (i : ι) :
      2 * ⟪d i, d (σ i)⟫_ℝ ≤ ‖d i‖ ^ 2 + ‖d (σ i)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖d i - d (σ i)‖, norm_sub_sq_real (d i) (d (σ i))]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i => ‖d i‖ ^ 2)] at hsum
  linarith

/-- The forcing score has a global quadratic margin, with coefficient one. -/
theorem score_loss_lower_bound (σ : Equiv.Perm ι) (x g : ι → E)
    (hx : ∀ i, ‖x i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    (∑ i, ‖g i - x i‖ ^ 2) ≤
      score σ (forcingField σ x) x - score σ (forcingField σ x) g := by
  rw [score_loss_identity σ x g hx hg]
  have h := neighbor_sum_le σ (fun i => g i - x i)
  linarith

/-- Literal six-spin field, with arithmetic in `Fin 6` giving the cyclic indices. -/
def sixCycleField (x : Fin 6 → E) (i : Fin 6) : E :=
  (4 : ℝ) • x i - x (i - 1) - x (i + 1)

/-- The six-spin conditional score from the Wilson-cube note. -/
def sixCycleScore (x g : Fin 6 → E) : ℝ :=
  ∑ i, (⟪g i, g (i + 1)⟫_ℝ + ⟪sixCycleField x i, g i⟫_ℝ)

/-- The requested exact six-spin identity, in its explicit cyclic notation. -/
theorem six_cycle_identity (x g : Fin 6 → E)
    (hx : ∀ i, ‖x i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    sixCycleScore x x - sixCycleScore x g =
      2 * ∑ i, ‖g i - x i‖ ^ 2 -
        ∑ i, ⟪g i - x i, g (i + 1) - x (i + 1)⟫_ℝ := by
  simpa only [score, forcingField, sixCycleScore, sixCycleField,
    finRotate_succ_apply, finRotate_succ_symm_apply] using
    score_loss_identity (finRotate 6) x g hx hg

/-- The global six-spin score gap is at least the squared product chord distance. -/
theorem six_cycle_margin (x g : Fin 6 → E)
    (hx : ∀ i, ‖x i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    (∑ i, ‖g i - x i‖ ^ 2) ≤ sixCycleScore x x - sixCycleScore x g := by
  simpa only [score, forcingField, sixCycleScore, sixCycleField,
    finRotate_succ_apply, finRotate_succ_symm_apply] using
    score_loss_lower_bound (finRotate 6) x g hx hg

/-- Any set separated by squared chord distance `δ²` pays that exact score margin. -/
theorem six_cycle_separated_margin (x g : Fin 6 → E) (δ : ℝ)
    (hx : ∀ i, ‖x i‖ = 1) (hg : ∀ i, ‖g i‖ = 1)
    (hsep : δ ^ 2 ≤ ∑ i, ‖g i - x i‖ ^ 2) :
    δ ^ 2 ≤ sixCycleScore x x - sixCycleScore x g :=
  hsep.trans (six_cycle_margin x g hx hg)

end UnifiedTheory.Clay.YangMills.WilsonCyclePinning
