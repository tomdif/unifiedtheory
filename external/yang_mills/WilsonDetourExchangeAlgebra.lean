import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-! Identities for swaps of two based Wilson loops. The group can be noncommutative. -/

namespace YangMillsMassGap.DetourExchange

variable {G : Type*} [Group G]

/-- Swap the marked loop words `x * k` and `y`, retaining the exterior word `k`. -/
def swap (k : G) (p : G × G) : G × G := (p.2 * k⁻¹, p.1 * k)

theorem swap_twice (k : G) (p : G × G) : swap k (swap k p) = p := by
  ext <;> simp [swap, mul_assoc]

theorem marked_words (k : G) (p : G × G) :
    ((swap k p).1 * k, (swap k p).2) = (p.2, p.1 * k) := by
  simp [swap, mul_assoc]

/-- A detour exchange after an ordinary exchange translates the two ports. -/
def translatePair (k : G) (p : G × G) : G × G := swap k (swap 1 p)

theorem translatePair_eq (k : G) (p : G × G) :
    translatePair k p = (p.1 * k⁻¹, p.2 * k) := by simp [translatePair, swap]

/-- Six exchanges turn just the first port, exactly, at the sampled exterior. -/
theorem one_port_commutator (k l : G) (p : G × G) :
    swap 1 (swap (k * l) (translatePair l (translatePair k p))) =
      (p.1 * (k⁻¹ * l⁻¹ * k * l), p.2) := by
  rw [translatePair_eq, translatePair_eq]
  apply Prod.ext <;> dsimp [swap] <;> group

/-- If conjugation by n inverts this detour, the two translations preserve
the indicated quantity. Two SU(2) detours always share such an n. -/
theorem paired_inversion_invariant (k n : G) (p : G × G)
    (h : n * k * n⁻¹ = k⁻¹) :
    (translatePair k p).1 * n * ((translatePair k p).2)⁻¹ =
      p.1 * n * p.2⁻¹ := by
  have hn : k⁻¹ * n = n * k := by rw [← h]; group
  rw [translatePair_eq]
  dsimp
  calc
    p.1 * k⁻¹ * n * (p.2 * k)⁻¹ =
        p.1 * (k⁻¹ * n) * (k⁻¹ * p.2⁻¹) := by group
    _ = p.1 * n * p.2⁻¹ := by rw [hn]; group

end YangMillsMassGap.DetourExchange

#print axioms YangMillsMassGap.DetourExchange.one_port_commutator
#print axioms YangMillsMassGap.DetourExchange.paired_inversion_invariant
