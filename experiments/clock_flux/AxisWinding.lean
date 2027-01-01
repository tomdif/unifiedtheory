/-
The film's exact doubling test classifies the relative-angle rule.  The
single-meeting and aligned-cell statements below use its existing chain.
Run in the Clock project's Lean 4.34.1 environment.
-/
import Chain

set_option autoImplicit false
noncomputable section
namespace AxisWinding
open CircleIntegerGeometry ButtonLine

def primitive (f : Button) : Prop := neighbors (chart 0) f

theorem test (m : ℤ) : primitive (chart m) ↔ m = -1 ∨ m = 1 := by
  rw [primitive,neighbors_iff]
  unfold IntegerLine.Adj
  omega

theorem classify (f : Button) :
    primitive f ↔ f = chart (-1) ∨ f = chart 1 := by
  obtain ⟨m,rfl⟩ := chart.surjective f
  rw [test,chart.injective.eq_iff,chart.injective.eq_iff]

theorem primitive_output {f : Button} (hf : primitive f) :
    (∀ x : S1, f.val x = -x) ∨ (∀ x : S1, f.val x = x) := by
  rcases (classify f).mp hf with h|h
  · left
    subst f
    intro x
    change (-1 : ℤ) • x = -x
    simp
  · right
    subst f
    intro x
    change (1 : ℤ) • x = x
    simp

def rule (f : Button) (a b : S1) : S1 := f.val (a-b)

theorem add_path (f : Button) (a b c : S1) :
    rule f a b + rule f b c = rule f a c := by
  obtain ⟨m,rfl⟩ := chart.surjective f
  change m • (a-b) + m • (b-c) = m • (a-c)
  rw [← smul_add,sub_add_sub_cancel]

theorem closed (f : Button) (a b c : S1) :
    rule f a b + rule f b c + rule f c a = 0 := by
  rw [add_path,add_path]
  obtain ⟨m,rfl⟩ := chart.surjective f
  change m • (a-a) = 0
  simp

/-- The outer pin edges are assigned identity, so only this open active
piece contributes to the cell even though the four-edge loop is closed. -/
theorem cell (f : Button) (a b : S1) :
    rule f a b + rule f b (-a) = f.val a + f.val a := by
  rw [add_path]
  unfold rule
  rw [sub_neg_eq_add]
  exact f.property.2 a

theorem phase_two (a b : S1) :
    rule (chart 1) a b + rule (chart 1) b (-a) = a+a := by
  rw [cell]
  change (1 : ℤ) • a + (1 : ℤ) • a = a+a
  simp

theorem one_meeting : Nat.card (meetings (chart 0) (chart 1)) = 1 := by
  rw [count_meetings (by decide : (0:ℤ) ≠ 1)]
  decide

theorem two_meetings : Nat.card (meetings (chart 0) (chart 2)) = 2 := by
  rw [count_meetings (by decide : (0:ℤ) ≠ 2)]
  decide

end AxisWinding
#print axioms AxisWinding.test
#print axioms AxisWinding.classify
#print axioms AxisWinding.primitive_output
#print axioms AxisWinding.add_path
#print axioms AxisWinding.closed
#print axioms AxisWinding.cell
#print axioms AxisWinding.phase_two
#print axioms AxisWinding.one_meeting
#print axioms AxisWinding.two_meetings
