/-
Use integer chart, meeting count and neighboring criterion in the pinned
Clock project. The increments are read from a closed, oriented shape path.
-/
import Chain
set_option autoImplicit false
noncomputable section
namespace ContactStep
open CircleIntegerGeometry ButtonLine

def hop (m : ℤ) (x y : S1) : S1 := (chart m).val (x-y)
def block (b a : ℤ) (z u v w : S1) : S1 :=
  hop b z u + hop a u v + hop a v w + hop b w z

theorem difference (a b : ℤ) (z u v w : S1) :
    block b a z u v w = (chart (a-b)).val (u-w) := by
  change b • (z-u)+a • (u-v)+a • (v-w)+b • (w-z)=(a-b) • (u-w)
  simp only [smul_sub,sub_smul]
  abel

theorem simultaneous (a b k : ℤ) (z u v w : S1) :
    block (b+k) (a+k) z u v w = block b a z u v w := by
  rw [difference,difference,add_sub_add_right_eq_sub]

theorem next_meeting (b : ℤ) : Nat.card (meetings (chart b) (chart (b+1))) = 1 := by
  rw [count_meetings (by omega : b ≠ b+1)]
  omega

theorem step (b : ℤ) (z u v w : S1) :
    block b (b+1) z u v w = u-w := by
  rw [difference,show b+1-b=1 by omega]
  change (1:ℤ) • (u-w) = u-w
  simp

theorem two_bends (b : ℤ) (z v r : S1) :
    block b (b+1) z (z+r) v (z-r) = r+r := by
  rw [step]
  abel

theorem no_boundary (b : ℤ) (z u v w : S1) :
    block b b z u v w = 0 := by
  rw [difference,sub_self]
  change (0:ℤ) • (u-w) = 0
  simp

theorem backtrack (n : ℤ) (a b : S1) : hop n a b + hop n b a=0 := by
  change n • (a-b)+n • (b-a) = 0
  rw [← smul_add,sub_add_sub_cancel,sub_self,smul_zero]

theorem paired (b : ℤ) (a c x y r s : S1) :
    block b (b+1) a (a+r) x (a-r) + hop b a c +
    (block b (b+1) c (c+s) y (c-s) + hop b c a) =
    (r+r)+(s+s) := by
  rw [two_bends,two_bends,add_add_add_comm,backtrack,add_zero]

open IntegerLine BeadChain

def contactChart : Chart neighbors (chart 0) (chart 1) where
  point := chart
  zero := rfl
  one := rfl
  edge := neighbors_iff

theorem same_step (a b c d : ℤ) :
    ReflectsTo neighbors (chart a) (chart b) (chart c) (chart d) ↔
    d-c=a-b := by
  rw [ternaryFormula contactChart]
  change chart d = chart (chart.symm (chart a)-chart.symm (chart b)+chart.symm (chart c)) ↔ _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,chart.injective.eq_iff]
  omega

theorem same_loop {a b c d : ℤ}
    (h : ReflectsTo neighbors (chart a) (chart b) (chart c) (chart d))
    (z r u v w : S1) :
    block b a z u v w = block c d r u v w := by
  rw [difference,difference,(same_step a b c d).mp h]

theorem carries_to_any (a b c : Button) :
    ∃! d, ReflectsTo neighbors a b c d := by
  obtain ⟨i,rfl⟩ := chart.surjective a
  obtain ⟨j,rfl⟩ := chart.surjective b
  obtain ⟨k,rfl⟩ := chart.surjective c
  use chart (i-j+k)
  constructor
  · change ReflectsTo neighbors (chart i) (chart j) (chart k) (chart (i-j+k))
    rw [same_step]
    omega
  · intro d hd
    obtain ⟨m,rfl⟩ := chart.surjective d
    rw [same_step] at hd
    rw [chart.injective.eq_iff]
    omega

theorem turn_pair : ReflectsTo neighbors (chart 1) (chart 0) (chart 1) (chart 2) := by
  rw [same_step]
  decide

theorem no_mark (f : Button) : ∃ h, Symmetry neighbors h ∧ h f ≠ f := by
  let _ : Infinite Button := Infinite.of_injective chart chart.injective
  exact noPreferredOrigin arithmetic_of_meetings.1 f

theorem reverse (a b k : ℤ) (z u v w : S1) :
    block (k-b) (k-a) z u v w = -block b a z u v w := by
  rw [difference,difference,show k-a-(k-b)= -(a-b) by omega]
  change (-(a-b)) • (u-w) = -((a-b) • (u-w))
  exact neg_smul _ _

end ContactStep

#print axioms ContactStep.difference
#print axioms ContactStep.simultaneous
#print axioms ContactStep.next_meeting
#print axioms ContactStep.step
#print axioms ContactStep.two_bends
#print axioms ContactStep.no_boundary
#print axioms ContactStep.backtrack
#print axioms ContactStep.paired
#print axioms ContactStep.same_step
#print axioms ContactStep.same_loop
#print axioms ContactStep.carries_to_any
#print axioms ContactStep.turn_pair
#print axioms ContactStep.no_mark
#print axioms ContactStep.reverse
