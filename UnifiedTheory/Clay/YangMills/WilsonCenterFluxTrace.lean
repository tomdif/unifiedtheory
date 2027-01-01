import Mathlib

/-! Finite Fourier identities for the six center twists on a four-torus.
The last identity certifies a positive combination of electric sectors
for the lower bound on the mean discrete theta sign. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonCenterFluxTrace

abbrev Flux := Bool × Bool × Bool

private def overlap (x y : Flux) : Nat :=
  (x.1 && y.1).toNat + (x.2.1 && y.2.1).toNat + (x.2.2 && y.2.2).toNat

private def weight (x : Flux) : Nat := overlap x x

def character (x y : Flux) : ℤ := if overlap x y % 2 = 0 then 1 else -1

/-- The Fourier weight selects electric flux equal to the magnetic flux. -/
theorem sector_choice : ∀ m e : Flux,
    (∑ g : Flux, character m g * character e g) = if m = e then (8 : ℤ) else 0 := by
  decide

/-- A single complementary pair in the Taylor expansion is self-dual. -/
theorem opposite_pair_transform : ∀ u v : Bool,
    (∑ x : Bool, ∑ y : Bool,
      (if ((x && y) ^^ (x && u) ^^ (y && v)) then (-1 : ℤ) else 1))
    = 2 * (if u && v then (-1 : ℤ) else 1) := by
  decide

private def coefficient (m e : Flux) : Nat :=
  match weight m, weight e, overlap m e with
  | 0, 1, 0 => 7
  | 1, 1, 1 => 27
  | 1, 1, 0 => 2
  | 1, 2, 1 => 2
  | 2, 1, 1 => 4
  | 2, 2, 2 => 28
  | 2, 1, 0 => 1
  | 3, 1, 1 => 1
  | 3, 3, 3 => 24
  | _, _, _ => 0

private def axisContribution (m g : Flux) : ℤ :=
  ∑ e : Flux, (coefficient m e : ℤ) * character e g

/-- Sum over the four choices of temporal axis. Multiplication by the raw
positive twisted partition and summation over backgrounds turns the right
side into a sum of nonnegative multiplicities times positive sector traces. -/
theorem sign_certificate : ∀ a b c d e f : Bool,
    12 * (8 * character (a,b,c) (d,e,f) - 1) =
      axisContribution (d,e,f) (a,b,c) + axisContribution (d,c,b) (a,f,e) +
      axisContribution (e,c,a) (b,f,d) + axisContribution (f,b,a) (c,e,d) := by
  decide

/-- Magnetic and temporal flux triples after choosing one coordinate as time. -/
def axisBits (i : Fin 4) (B : Flux × Flux) : Flux × Flux :=
  let ((a,b,c),(d,e,f)) := B
  match i with
  | 0 => ((d,e,f),(a,b,c))
  | 1 => ((d,c,b),(a,f,e))
  | 2 => ((e,c,a),(b,f,d))
  | 3 => ((f,b,a),(c,e,d))

/-- Positivity of the electric-sector traces in each direction gives the
sharp lower bound on the signed sum for any real array of partition data. -/
theorem mean_sign_lower_bound (Z : Flux × Flux → ℝ)
    (sector : ∀ (i : Fin 4) (m e : Flux), 0 ≤ ∑ B : Flux × Flux,
      (if (axisBits i B).1 = m then (character e (axisBits i B).2 : ℝ) else 0) * Z B) :
    (∑ B, Z B) ≤ 8 * ∑ B, (character B.1 B.2 : ℝ) * Z B := by
  let term (i : Fin 4) (m e : Flux) (B : Flux × Flux) : ℝ :=
    (coefficient m e : ℝ) *
      (if (axisBits i B).1 = m then (character e (axisBits i B).2 : ℝ) else 0)
  have hpos (i : Fin 4) (m e : Flux) : 0 ≤ ∑ B, term i m e B * Z B := by
    simp only [term, mul_assoc, ← Finset.mul_sum]
    exact mul_nonneg (Nat.cast_nonneg _) (sector i m e)
  have ht (B : Flux × Flux) : (∑ i : Fin 4, ∑ m : Flux, ∑ e : Flux, term i m e B) =
      12 * (8 * (character B.1 B.2 : ℝ) - 1) := by
    have hi (i : Fin 4) : (∑ m : Flux, ∑ e : Flux, term i m e B) =
        (axisContribution (axisBits i B).1 (axisBits i B).2 : ℝ) := by
      rw [Finset.sum_comm]
      simp [term, axisContribution, eq_comm]
    rcases B with ⟨⟨a,b,c⟩,d,e,f⟩
    simp_rw [hi]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have cert := (sign_certificate a b c d e f).symm
    push_cast
    simpa [axisBits, add_assoc] using congrArg (fun z : ℤ => (z : ℝ)) cert
  have hall : 0 ≤ ∑ i : Fin 4, ∑ m : Flux, ∑ e : Flux, ∑ B, term i m e B * Z B :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun e _ => hpos i m e
  have hswap : (∑ B, (∑ i : Fin 4, ∑ m : Flux, ∑ e : Flux, term i m e B) * Z B) =
      ∑ i : Fin 4, ∑ m : Flux, ∑ e : Flux, ∑ B, term i m e B * Z B := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
  rw [← hswap] at hall
  simp_rw [ht, mul_assoc, sub_mul, one_mul, mul_assoc] at hall
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hall
  linarith

end UnifiedTheory.Clay.YangMills.WilsonCenterFluxTrace
