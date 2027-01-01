import WilsonCircuit
import WilsonTraceCells

/-!
Gluing independent open slabs. The internal labels may contain all
interior link variables of a slab. The two marked expressions use the
same amplitude. Summation, reflection, and contraction are exact.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {I : Type} {n : ℕ}

structure Slab (I : Type) where
  labels : Type
  finite : Fintype labels
  amp : I → I → labels → ℂ

attribute [instance] Slab.finite

def contract (S : Slab I) : Matrix I I ℂ :=
  Matrix.of fun a b => ∑ r, S.amp a b r

def flipSlab (S : Slab I) : Slab I :=
  ⟨S.labels, S.finite, fun a b r => conj (S.amp b a r)⟩

theorem flip_contract (S : Slab I) :
    contract (flipSlab S) = (contract S)ᴴ := by
  ext a b
  simp only [contract, of_apply, conjTranspose_apply, Complex.star_def, map_sum]
  rfl

theorem reflect_contract (S T : Slab I) (e : T.labels ≃ S.labels)
    (h : ∀ a b r, T.amp a b r = conj (S.amp b a (e r))) :
    contract T = (contract S)ᴴ := by
  ext a b
  simp only [contract, of_apply, conjTranspose_apply, Complex.star_def, map_sum, h]
  exact e.sum_comp fun r => conj (S.amp b a r)

variable [Fintype I]

def joinSlabs (S : Fin (n+1) → Slab I) :=
  ∑ s : Fin (n+1) → I, ∑ r : ∀ k, (S k).labels,
    ∏ k, (S k).amp (s k) (s (k+1)) (r k)

variable [DecidableEq I]

theorem join_trace (S : Fin (n+1) → Slab I) :
    joinSlabs S = trace (List.ofFn (fun k => contract (S k))).prod := by
  rw [← circuit_trace, circuit, joinSlabs]
  exact Finset.sum_congr rfl fun s _ =>
    (Fintype.prod_sum fun k r => (S k).amp (s k) (s (k+1)) r).symm

def emptySlab (Q : Matrix I I ℂ) (n : ℕ) : Slab I :=
  ⟨Fin n → I, inferInstance, fun a b s =>
    (1 : Matrix I I ℂ) a (rear s b 0) * chainWeight (fun _ => Q) s b⟩

theorem empty_contract (Q : Matrix I I ℂ) (n : ℕ) :
    contract (emptySlab Q n) = Q^n := by
  ext a b
  have h := path_entry (1 : Matrix I I ℂ) (fun _ : Fin n => Q) a b
  rw [List.ofFn_const, List.prod_replicate, one_mul] at h
  exact h.symm

def joinTwo (Q : Matrix I I ℂ) (S : Slab I) (n m : ℕ) :=
  joinSlabs ![flipSlab S, emptySlab Q n, S, emptySlab Q m]

def joinFour (Q : Matrix I I ℂ) (S : Slab I) (m : ℕ) :=
  joinSlabs ![flipSlab S, S, flipSlab S, S, emptySlab Q m]

theorem join_two (Q : Matrix I I ℂ) (S : Slab I) (n m : ℕ) :
    (joinTwo Q S n m).re = paired Q (contract S) n m := by
  rw [joinTwo, join_trace]
  simp [List.ofFn_succ, flip_contract, empty_contract, paired, Matrix.mul_assoc]

theorem join_four (Q : Matrix I I ℂ) (S : Slab I) (m : ℕ) :
    joinFour Q S m = trace (((contract S)ᴴ * contract S)^2 * Q^m) := by
  rw [joinFour, join_trace]
  simp [List.ofFn_succ, flip_contract, empty_contract, sq, Matrix.mul_assoc]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
