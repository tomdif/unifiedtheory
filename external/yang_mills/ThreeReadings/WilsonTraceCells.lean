import WilsonMarkedTrace
import WilsonBoxScale
import WilsonFive

/-!
Normalized moments from the finite strip. The unused part of the circle
has positive length, so that zero modes also give the correct answer.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open WilsonClock

variable (A : Strip)

def asCell : Cell :=
  ⟨modes A, mode A, mode_one A, mode_bound A, Real.log (radius A^2)⟩

theorem partition_even (p : ℕ) :
    partitionTrace A.Q (2*p) = (radius A^2)^p * z (asCell A) p := by
  rw [free_scale, pow_mul, z_sum]
  rfl

theorem partition_pos (p : ℕ) : 0 < partitionTrace A.Q (2*p) := by
  rw [partition_even]
  exact mul_pos (pow_pos (sq_pos_of_ne_zero (radius_ne A)) _) (zero_lt_one.trans_le (z_ge _ _))

theorem trace_value (p : ℕ) :
    value (asCell A) p = Real.log (partitionTrace A.Q (2*p)) := by
  rw [partition_even, Real.log_mul (pow_ne_zero _ (pow_ne_zero _ (radius_ne A)))
    (zero_lt_one.trans_le (z_ge _ _)).ne', Real.log_pow]
  rfl

theorem padded_term (u v c Z : ℝ) {p W n : ℕ} (hn : 2*W+n < 2*p) (hz : 0 < Z) :
    u^n * v^(2*p-2*W-n) * c / Z =
      (Real.sqrt (v^(2*p)/Z) * (Real.sqrt (v^(2*p)/Z) / v^(2*W) * c)) * (u/v)^n := by
  have hm : 2*p-2*W-n ≠ 0 := by omega
  have hp : 2*p ≠ 0 := by omega
  by_cases hv : v = 0
  · simp [hv,zero_pow hp,zero_pow hm]
  have hs := Real.sq_sqrt (div_nonneg
    (show 0 ≤ v^(2*p) by rw [pow_mul]; positivity) hz.le)
  rw [div_pow, show ∀ t : ℝ, t * (t / v^(2*W) * c) = t^2 / v^(2*W) * c from
    fun t => by ring, hs]
  have he : v^(2*p) = v^(2*W) * v^n * v^(2*p-2*W-n) := by
    rw [← pow_add, ← pow_add, show 2*W+n+(2*p-2*W-n) = 2*p by omega]
  rw [he]
  field_simp

def twoRead (F : Op A) (p W n : ℕ) :=
  paired A.Q F n (2*p-2*W-n) / partitionTrace A.Q (2*p)

theorem two_formula (F : Op A) {p W n : ℕ} (hn : 2*W+n < 2*p) :
    twoRead A F p W n = measured (mode A) (rotated A F W) (2*p) W n := by
  have hz : 0 < Z (mode A) (2*p) := by
    change 0 < Z (asCell A).x (2*p)
    rw [← z_sum]
    exact zero_lt_one.trans_le (z_ge _ _)
  rw [twoRead, pair_scale A F W, free_scale A, show 2*W+n+(2*p-2*W-n) = 2*p by omega,
    mul_div_mul_left _ _ (pow_ne_zero _ (radius_ne A)), diag_pair, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => padded_term _ _ _ _ hn hz

theorem gram_flip {I : Type} [Fintype I] (F : Matrix I I ℂ) (i j : I) :
    ‖(Fᴴ * F) i j‖ = ‖(Fᴴ * F) j i‖ := by
  calc
    _ = ‖(Fᴴ * F)ᴴ j i‖ := by rw [conjTranspose_apply, norm_star]
    _ = _ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]

theorem gram_measure {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (F : Matrix I I ℂ) (P W : ℕ) :
    measured x (Fᴴ * F) P (2*W) 0 = fourth F (padding x P W) := by
  rw [measured, Fintype.sum_prod_type, Finset.sum_comm, fourth, energy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mark, padding, scale, diagonal_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, pow_zero, mul_one]
  rw [gram_flip F j i, show 2 * (2*W) = 2*W * 2 by omega, pow_mul, div_pow]
  ring

def fourRead (F : Op A) (p W : ℕ) :=
  (trace ((Fᴴ * F)^2 * A.Q^(2*p-4*W))).re / partitionTrace A.Q (2*p)

theorem four_formula (F : Op A) {p W : ℕ} (hn : 4*W < 2*p) :
    fourRead A F p W = fourth (rotated A F W) (padding (mode A) (2*p) W) := by
  rw [← gram_measure, ← gram_rotated, ← two_formula A (Fᴴ * F) (by omega)]
  simp only [fourRead, sq, twoRead, paired, conjTranspose_mul, conjTranspose_conjTranspose,
    pow_zero, mul_one, Nat.sub_zero, show 2*(2*W) = 4*W by omega]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
