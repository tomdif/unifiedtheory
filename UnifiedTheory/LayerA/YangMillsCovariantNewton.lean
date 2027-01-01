/-
Supporting algebra for YANG_MILLS_COVARIANT_NEWTON.md.
The ring identities apply to covariant differential operators. The scalar
inequalities support the Bernstein estimate and curvature bootstrap. The
analytic semigroup construction and adaptive search termination are not
formalized here.
-/
import UnifiedTheory.LayerA.YangMillsIteratedCorrection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.YangMillsCovariantNewton

open NonabelianYangMillsLocal

section OperatorRing
variable {R : Type*} [Ring R]

theorem rough_heat_commutator_one (dt dx dy : R) :
    comm (dt - dx * dx - dy * dy) dx =
      (comm dt dx + comm dy (comm dx dy)) + (comm dx dy) * dy + (comm dx dy) * dy := by
  dsimp [NonabelianYangMillsLocal.comm]
  noncomm_ring

theorem rough_heat_commutator_two (dt dx dy : R) :
    comm (dt - dx * dx - dy * dy) dy =
      (comm dt dy - comm dx (comm dx dy)) - (comm dx dy) * dx - (comm dx dy) * dx := by
  dsimp [NonabelianYangMillsLocal.comm]
  noncomm_ring

end OperatorRing

theorem bernstein_square_identity (M R b t p q : ℝ) :
    b * ((8 * M + 2 * R * b) * (t * p ^ 2 + q ^ 2) -
      ((-1 + 8 * M * t) * p ^ 2 + 4 * R * t * p * q)) =
    b * p ^ 2 + 2 * R * t * (b * p - q) ^ 2 + 8 * M * b * q ^ 2 + 2 * R * (b ^ 2 - t) * q ^ 2 := by
  ring

theorem bernstein_absorption (M R b t p q : ℝ)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hb : 0 < b) (ht : 0 ≤ t) (htb : t ≤ b ^ 2) :
    (-1 + 8 * M * t) * p ^ 2 + 4 * R * t * p * q ≤ (8 * M + 2 * R * b) * (t * p ^ 2 + q ^ 2) := by
  have h1 : 0 ≤ b * p ^ 2 := by positivity
  have h2 : 0 ≤ 2 * R * t * (b * p - q) ^ 2 := by positivity
  have h3 : 0 ≤ 8 * M * b * q ^ 2 := by positivity
  have h4 : 0 ≤ 2 * R * (b ^ 2 - t) * q ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr htb)) (sq_nonneg q)
  have hid := bernstein_square_identity M R b t p q
  nlinarith

theorem correction_remainder_bound (R Z D S : ℝ)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 / 800)
    (hZ0 : 0 ≤ Z) (hD0 : 0 ≤ D)
    (hZ : Z ≤ (11 / 100) * R) (hD : D ≤ (7 / 10) * R) (hS : S ≤ 16 * R ^ 2) :
    S + 6 * Z * D + 4 * Z ^ 3 ≤ 17 * R ^ 2 := by
  have hp : Z * D ≤ ((11 / 100 : ℝ) * R) * ((7 / 10 : ℝ) * R) :=
    mul_le_mul hZ hD hD0 (by positivity)
  have hc : Z ^ 3 ≤ ((11 / 100 : ℝ) * R) ^ 3 := by gcongr
  have hr := mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hR)
  nlinarith

theorem residual_contraction (R next : ℝ)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 / 800) (hn : next ≤ 17 * R ^ 2) :
    next ≤ R / 40 := by
  have hr := mul_nonneg hR0 (sub_nonneg.mpr hR)
  nlinarith

theorem quadratic_sequence_bound (x : ℕ → ℝ) (q : ℝ)
    (hx : ∀ n, 0 ≤ x n) (h0 : x 0 ≤ q)
    (hstep : ∀ n, x (n + 1) ≤ (x n) ^ 2) :
    ∀ n, x n ≤ q ^ (2 ^ n) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    calc
      x (n + 1) ≤ (x n) ^ 2 := hstep n
      _ ≤ (q ^ (2 ^ n)) ^ 2 := by gcongr; exact hx n
      _ = q ^ (2 ^ (n + 1)) := by rw [← pow_mul, Nat.pow_succ]

theorem numerical_curvature_budget :
    (49 / 500 : ℝ) + (3 / 2) * (7 / 10) * (1 / 800) / (1 - 1 / 40) +
      (11 / 100) ^ 2 * (1 / 800) ^ 2 / (1 - (1 / 40) ^ 2) < 1 / 10 := by
  norm_num

theorem tube_radius_works (R : ℝ) (hR0 : 0 < R) (hR : R ≤ 1 / 800) :
    (1 / 10) * R + 4 * (1 / 10) * (1 / 10) * (R / 5) +
      (5 / 2) * (1 / 10) * (R / 5) ^ 3 < R / 5 := by
  have hs : R ^ 2 ≤ (1 / 800 : ℝ) ^ 2 := by gcongr
  have hc := mul_le_mul_of_nonneg_left hs (le_of_lt hR0)
  nlinarith

end UnifiedTheory.LayerA.YangMillsCovariantNewton
