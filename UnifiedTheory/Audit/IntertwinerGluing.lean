import Mathlib

namespace IntertwinerGluing

variable {β : Type*}
abbrev Energy (β : Type*) := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → β

/-- Integer pair occupations in complementary order 12,13,14,34,24,23. -/
def MoveY (F : Energy β) := ∀ a b c d e f,
  F (a+1) b c (d+1) e f = F a (b+1) c d (e+1) f

def MoveZ (F : Energy β) := ∀ a b c d e f,
  F (a+1) b c (d+1) e f = F a b (c+1) d e (f+1)

theorem move_y_many (F : Energy β) (hy : MoveY F) (n a b c d e f : ℕ) :
    F (a+n) b c (d+n) e f = F a (b+n) c d (e+n) f := by
  induction n generalizing a b d e with
  | zero => simp
  | succ n ih =>
    calc
      _ = F (a+n) (b+1) c (d+n) (e+1) f := hy _ _ _ _ _ _
      _ = F a ((b+1)+n) c d ((e+1)+n) f := ih _ _ _ _
      _ = _ := by simp [Nat.add_assoc, Nat.add_comm 1 n]

theorem move_z_many (F : Energy β) (hz : MoveZ F) (n a b c d e f : ℕ) :
    F (a+n) b c (d+n) e f = F a b (c+n) d e (f+n) := by
  induction n generalizing a c d f with
  | zero => simp
  | succ n ih =>
    calc
      _ = F (a+n) b (c+1) (d+n) e (f+1) := hz _ _ _ _ _ _
      _ = F a b ((c+1)+n) d e ((f+1)+n) := ih _ _ _ _
      _ = _ := by simp [Nat.add_assoc, Nat.add_comm 1 n]

private theorem canonical (F : Energy β) (hy : MoveY F) (hz : MoveZ F)
    (a b c d e f : ℕ) :
    F a b c d e f =
    F (a+min b e+min c f) (b-min b e) (c-min c f)
      (d+min b e+min c f) (e-min b e) (f-min c f) := by
  rw [move_z_many F hz, move_y_many F hy]
  simp [Nat.sub_add_cancel (min_le_left _ _), Nat.sub_add_cancel (min_le_right _ _)]

/-- The Plücker transfers connect the whole fiber of the four leg occupations.
Hence any diagonal energy respecting them factors through the four face spins. -/
theorem energy_constant_on_leg_fiber (F : Energy β) (hy : MoveY F) (hz : MoveZ F)
    {a b c d e f A B C D E G : ℕ}
    (h1 : a+b+c=A+B+C) (h2 : a+e+f=A+E+G)
    (h3 : d+b+f=D+B+G) (h4 : d+e+c=D+E+C) :
    F a b c d e f = F A B C D E G := by
  rw [canonical F hy hz a b c d e f, canonical F hy hz A B C D E G]
  congr 1 <;> omega

/-- Two independent Plücker evaluations fix all three multipliers. -/
theorem plucker_multipliers (a b c : ℂ)
    (h : ∀ x y : ℂ, a*x-b*(x+y)+c*y=0) : a=b ∧ b=c := by
  have h1 := h 1 0
  have h2 := h 0 1
  constructor
  · linear_combination h1
  · linear_combination -h2

#print axioms energy_constant_on_leg_fiber
#print axioms plucker_multipliers

end IntertwinerGluing
