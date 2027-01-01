import Mathlib

namespace SixGravitonContact
noncomputable section

open scoped BigOperators

/-- Momentum degree required by the graviton little-group weights of a
local bracket monomial. Each angle or square bracket contains two spinors. -/
theorem degree_bound {n degree : ℕ} (left right : Fin n → ℕ)
    (weight : ∀ i, left i = right i + 4 ∨ right i = left i + 4)
    (count : 2 * degree = ∑ i, (left i + right i)) : 2*n ≤ degree := by
  have h : ∀ i, 4 ≤ left i + right i := by
    intro i
    rcases weight i with h | h <;> omega
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  omega

abbrev Spinor := ℂ × ℂ
abbrev Legs := Fin 6 → Spinor
def bracket (a b : Spinor) := a.1*b.2-a.2*b.1
def cubic (a b c : Spinor) := (bracket a b * bracket b c * bracket c a)^2
def vertex (l r : Legs) := cubic (l 0) (l 1) (l 2) * cubic (r 3) (r 4) (r 5)

def shiftedL (l : Legs) (z : ℂ) : Legs :=
  Function.update l 3 (l 3 + z • l 0)
def shiftedR (r : Legs) (z : ℂ) : Legs :=
  Function.update r 0 (r 0 - z • r 3)

theorem shift_constant (l r : Legs) (z : ℂ) :
    vertex (shiftedL l z) (shiftedR r z) = vertex l r := by
  simp [vertex, shiftedL, shiftedR, Function.update, Fin.ext_iff]

def component (a : Spinor) (i : Bool) : ℂ := if i then a.2 else a.1
def momentum (l r : Legs) (i j : Bool) : ℂ :=
  let p := fun k => component (l k) i * component (r k) j
  p 0 + p 1 + p 2 + p 3 + p 4 + p 5

theorem shift_preserves_total (l r : Legs) (z : ℂ) (i j : Bool) :
    momentum (shiftedL l z) (shiftedR r z) i j = momentum l r i j := by
  cases i <;> cases j <;>
    simp [momentum, component, shiftedL, shiftedR, Function.update,
      Fin.ext_iff, smul_eq_mul] <;> ring

def exampleL : Legs := ![(1,0),(0,1),(1,1),(1,2),(2,1),(1,-1)]
def exampleR : Legs := ![(-3,-2),(-6,3),(3,-2),(1,0),(0,1),(-1,2)]

theorem regular_example_value : vertex exampleL exampleR = 4 ∧
    ∀ i j, momentum exampleL exampleR i j = 0 := by
  constructor
  · change cubic (1,0) (0,1) (1,1) * cubic (1,0) (0,1) (-1,2) = 4
    norm_num [cubic,bracket]
  · intro i j
    change component (1,0) i * component (-3,-2) j + component (0,1) i * component (-6,3) j
      + component (1,1) i * component (3,-2) j + component (1,2) i * component (1,0) j
      + component (2,1) i * component (0,1) j + component (1,-1) i * component (-1,2) j = 0
    cases i <;> cases j <;> norm_num [component]

#print axioms degree_bound
#print axioms shift_preserves_total
#print axioms regular_example_value
end
end SixGravitonContact
