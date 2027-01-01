import WilsonDiagonal
import Mathlib.Data.List.OfFn

/-!
An arbitrary observable of a finite sequence of transitions can be
inserted before matrix multiplication. Adjacent blocks multiply exactly,
including blocks of length zero. Reversing the sequence and conjugating
the observable gives the adjoint matrix.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {U I : Type} {m n : ℕ}

def glueWords : ((Fin m → U) × (Fin n → U)) ≃ (Fin (m+n) → U) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd m j))
  left_inv p := by
    apply Prod.ext
    · exact funext fun i => Fin.append_left _ _ i
    · exact funext fun i => Fin.append_right _ _ i
  right_inv z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ j
    · exact Fin.append_right _ _ j

abbrev TestWord (U : Type) := List U → ℂ

def splice (m : ℕ) (F H : TestWord U) : TestWord U :=
  fun w => F (w.take m) * H (w.drop m)

theorem splice_append (F H : TestWord U) (a : Fin m → U) (b : Fin n → U) :
    splice m F H (List.ofFn (Fin.append a b)) = F (List.ofFn a) * H (List.ofFn b) := by
  simp [splice]

def turnWord (σ : Equiv.Perm U) (w : List U) := w.reverse.map σ
def backward (σ : Equiv.Perm U) (F : TestWord U) : TestWord U :=
  fun w => conj (F (turnWord σ w))

def turnLabels (σ : Equiv.Perm U) : Equiv.Perm (Fin n → U) :=
  Fin.revPerm.arrowCongr σ

theorem turn_ofFn (σ : Equiv.Perm U) (f : Fin n → U) :
    turnWord σ (List.ofFn f) = List.ofFn (turnLabels σ f) := by
  apply List.ext_getElem (by simp [turnWord])
  intro i h₁ h₂
  simp only [turnWord, List.getElem_map, List.getElem_reverse, List.getElem_ofFn]
  change σ (f _) = σ (f (Fin.rev _))
  congr 2
  apply Fin.ext
  simp [Fin.rev]
  omega

variable [Fintype I] [DecidableEq I] (A : U → Matrix I I ℂ)

def pathMat (w : List U) := (w.map A).prod

theorem turn_mat (σ : Equiv.Perm U) (hA : ∀ u, A (σ u) = (A u)ᴴ) (w : List U) :
    pathMat A (turnWord σ w) = (pathMat A w)ᴴ := by
  induction w with
  | nil => simp [pathMat, turnWord]
  | cons a w ih =>
    change ((w.reverse.map σ).map A).prod = (w.map A).prodᴴ at ih
    simp only [pathMat, turnWord, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, conjTranspose_mul,
      hA, ih]

variable [Fintype U]

def propagate (n : ℕ) (F : TestWord U) :=
  ∑ z : Fin n → U, F (List.ofFn z) • pathMat A (List.ofFn z)

theorem propagate_splice (m n : ℕ) (F H : TestWord U) :
    propagate A (m+n) (splice m F H) = propagate A m F * propagate A n H := by
  unfold propagate
  rw [← (glueWords (m := m) (n := n) (U := U)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change splice m F H (List.ofFn (Fin.append a b)) •
      pathMat A (List.ofFn (Fin.append a b)) = _
  rw [splice_append, List.ofFn_fin_append, pathMat, List.map_append, List.prod_append,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rfl

theorem propagate_back (σ : Equiv.Perm U) (hA : ∀ u, A (σ u) = (A u)ᴴ)
    (n : ℕ) (F : TestWord U) :
    propagate A n (backward σ F) = (propagate A n F)ᴴ := by
  rw [propagate, propagate, conjTranspose_sum]
  refine Fintype.sum_equiv (turnLabels σ) _ _ fun z => ?_
  rw [← turn_ofFn, turn_mat A σ hA, conjTranspose_smul, conjTranspose_conjTranspose,
    backward, Complex.star_def]

def blank : TestWord U := fun _ => 1

theorem propagate_blank (n : ℕ) : propagate A n blank = (∑ u, A u)^n := by
  induction n with
  | zero => simp [propagate, pathMat, blank]
  | succ n ih =>
    rw [pow_succ', ← ih, propagate, ← (Fin.consEquiv (fun _ : Fin (n+1) => U)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [propagate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change blank _ • pathMat A (List.ofFn (Fin.cons (α := fun _ => U) a b)) = _
    simp [pathMat, blank, List.ofFn_succ]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
