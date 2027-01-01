/-
An ensemble of closed shape paths supplies pairwise angular scores. The
analytic strict gap is an input. The proof uses the actual chain and mirror.
-/
import Chain
set_option autoImplicit false
noncomputable section
namespace BridgeButtons
open CircleIntegerGeometry ButtonLine BeadChain IntegerLine

def Strongest (S : Button → Button → ℝ) (x y : Button) : Prop :=
  x ≠ y ∧ ∀ z, x ≠ z → S x z ≤ S x y

def Profile (S : Button → Button → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ i j : ℤ, S (chart i) (chart j) = b (j-i).natAbs

def Separated (b : ℕ → ℝ) : Prop := ∀ k : ℕ, 2 ≤ k → b k < b 1

variable {S : Button → Button → ℝ} {b : ℕ → ℝ}

theorem next (i : ℤ) : neighbors (chart i) (chart (i+1)) := by
  rw [neighbors_iff]
  exact .inr rfl

theorem score_meeting (hp : Profile S b) (x y : Button) (h : x≠y) :
    S x y = b (Nat.card (meetings x y)) := by
  obtain ⟨i,rfl⟩ := chart.surjective x
  obtain ⟨j,rfl⟩ := chart.surjective y
  rw [hp,count_meetings (fun e => h (congrArg chart e))]

theorem at_most (hp : Profile S b) (hs : Separated b) (x y : Button) (h : x ≠ y) :
    S x y ≤ b 1 := by
  obtain ⟨i,rfl⟩ := chart.surjective x
  obtain ⟨j,rfl⟩ := chart.surjective y
  have hij : i ≠ j := fun e => h (congrArg chart e)
  rw [hp]
  by_cases he : (j-i).natAbs=1
  · exact le_of_eq (congrArg b he)
  · exact (hs _ (by omega)).le

theorem read_chain (hp : Profile S b) (hs : Separated b) :
    Strongest S = neighbors := by
  funext x y
  apply propext
  constructor
  · rintro ⟨ne,best⟩
    obtain ⟨i,rfl⟩ := chart.surjective x
    obtain ⟨j,rfl⟩ := chart.surjective y
    have hij : i ≠ j := fun e => ne (congrArg chart e)
    have q := best _ (next i).1
    rw [hp,hp,show (i+1-i).natAbs=1 by omega] at q
    refine ⟨ne,?_⟩
    rw [count_meetings hij]
    by_contra bad
    exact not_lt.mpr q (hs _ (by omega))
  · rintro ⟨ne,one⟩
    refine ⟨ne,fun z neq => ?_⟩
    rw [score_meeting hp _ _ ne,one]
    exact at_most hp hs x z neq

theorem recover_links (hp : Profile S b) (hs : Separated b) :
    Chain (Strongest S) := by
  rw [read_chain hp hs]
  exact arithmetic_of_meetings.1

theorem transfer_step (hp : Profile S b) (hs : Separated b) (i j k l : ℤ) :
    ReflectsTo (Strongest S) (chart i) (chart j) (chart k) (chart l) ↔ l-k=i-j := by
  let C : Chart neighbors (chart 0) (chart 1) := ⟨chart,rfl,rfl,neighbors_iff⟩
  rw [read_chain hp hs,ternaryFormula C]
  change chart l = chart (chart.symm (chart i) - chart.symm (chart j) + chart.symm (chart k)) ↔ _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,chart.injective.eq_iff]
  omega

theorem no_label (hp : Profile S b) (hs : Separated b) (x : Button) :
    ∃ f, Symmetry (Strongest S) f ∧ f x ≠ x := by
  let _ : Infinite Button := Infinite.of_injective chart chart.injective
  exact noPreferredOrigin (recover_links hp hs) x

theorem reflect_without_zero (hp : Profile S b) (hs : Separated b) (x z : Button) :
    ∃! f, Mirror (Strongest S) x z f := by
  let _ : Infinite Button := Infinite.of_injective chart chart.injective
  exact uniqueMirror (recover_links hp hs) x z

theorem one_anchor (hp : Profile S b) (hs : Separated b) (x : Button) :
    ∃ plus m n : Button → Button → Button, m ≠ n ∧
      (∀ a c w, ReflectsTo (Strongest S) a x c w ↔ w = plus a c) ∧
      ∀ add mul, Compatible (Strongest S) x add mul ↔ add = plus ∧ (mul = m ∨ mul = n) := by
  let _ : Infinite Button := Infinite.of_injective chart chart.injective
  exact oneMark (recover_links hp hs) x

end BridgeButtons

#print axioms BridgeButtons.next
#print axioms BridgeButtons.score_meeting
#print axioms BridgeButtons.at_most
#print axioms BridgeButtons.read_chain
#print axioms BridgeButtons.recover_links
#print axioms BridgeButtons.transfer_step
#print axioms BridgeButtons.no_label
#print axioms BridgeButtons.reflect_without_zero
#print axioms BridgeButtons.one_anchor
