import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Open Gram matrices across the (13)|(24) cut of the four-qubit seed.
The integer wavefunction is 2√3 times the normalized vacuum. -/
namespace CrossedSpinVacuum

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def crossed : Mat :=
  !![0,0,0,-1; 0,2,-1,0; 0,-1,2,0; -1,0,0,0]

def twiceSinglet : Mat :=
  !![0,0,0,0; 0,1,-1,0; 0,-1,1,0; 0,0,0,0]

def twoTriplets : Mat :=
  !![0,0,0,2; 0,-1,-1,0; 0,-1,-1,0; 2,0,0,0]

def gram : Mat := crossed * crossed.transpose

theorem crossed_gram : gram = 1 + 4 • twiceSinglet := by decide

theorem singlet_projector : twiceSinglet * twiceSinglet = 2 • twiceSinglet := by decide

/-- Two normalized preparations have probability ratio 1/81, since the same
unnormalized two-cell density acts on their rays with eigenvalues 1 and 81. -/
theorem two_port_gram :
    gram * twiceSinglet * gram.transpose = 81 • twiceSinglet ∧
    gram * twoTriplets * gram.transpose = twoTriplets := by decide

/-- Sector probabilities after local excitation parity has removed the
off-diagonal element between the two microscopic four-spin singlets. -/
theorem crossed_population_bound (pVac pOther pQuint : ℝ)
    (hOther : 0 ≤ pOther) (hQuint : 0 ≤ pQuint)
    (hSum : pVac + pOther + pQuint = 1) :
    3/4*pVac + 1/4*pOther ≤ 3/4 := by linarith

/-- Arbitrary visible operations cannot connect active states tagged by distinct
complementary spin patterns, even if the operation leaks on other inputs.
The bra coefficients may already include complex conjugation. -/
theorem complementary_pattern_selection {A B S : Type*} [Fintype A] [Fintype B]
    (tag : B → S) (u v : S) (hne : u ≠ v)
    (ket bra : A → B → ℂ) (op : A → A → ℂ)
    (hk : ∀ a b, tag b ≠ u → ket a b = 0)
    (hb : ∀ a b, tag b ≠ v → bra a b = 0) :
    (∑ b, ∑ a, ∑ i, bra a b * op a i * ket i b) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : tag b = u
  · have h' : tag b ≠ v := fun h₂ => hne (h.symm.trans h₂)
    simp [hb a b h']
  · simp [hk i b h]

#print axioms complementary_pattern_selection
#print axioms crossed_gram
#print axioms singlet_projector
#print axioms two_port_gram
#print axioms crossed_population_bound

end CrossedSpinVacuum
