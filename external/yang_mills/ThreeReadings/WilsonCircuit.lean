import WilsonMarkedTrace

/-!
Cut a closed finite path at a boundary state. A transition may stand for
one tick, one physical unit, or a whole marked slab with its own internal
variables. Products of matrices are ordered in the direction of time.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {I : Type} {n : ℕ}

def front (a : I) (s : Fin n → I) : Fin (n+1) → I :=
  Fin.cons (α := fun _ => I) a s

def rear (s : Fin n → I) (b : I) : Fin (n+1) → I :=
  Fin.snoc (α := fun _ => I) s b

theorem rear_front_zero (a : I) (s : Fin n → I) (b : I) :
    rear (front a s) b 0 = a := by
  change rear (front a s) b (0 : Fin (n+1)).castSucc = a
  rw [rear, Fin.snoc_castSucc, front, Fin.cons_zero]

theorem rear_front_succ (a : I) (s : Fin n → I) (b : I) (i : Fin (n+1)) :
    rear (front a s) b i.succ = rear s b i := by
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, rear, rear, Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.succ_castSucc, rear, rear, Fin.snoc_castSucc, Fin.snoc_castSucc, front, Fin.cons_succ]

variable [Fintype I]

theorem cut_sum (h : (Fin (n+1) → I) → ℂ) :
    ∑ s, h s = ∑ a, ∑ s : Fin n → I, h (front a s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp h, Fintype.sum_prod_type]
  rfl

def chainWeight (M : Fin n → Matrix I I ℂ) (s : Fin n → I) (b : I) :=
  ∏ k, M k (s k) (rear s b k.succ)

omit [Fintype I] in
theorem split_chain (M : Fin (n+1) → Matrix I I ℂ) (a : I) (s : Fin n → I) (b : I) :
    chainWeight M (front a s) b =
      M 0 a (rear s b 0) * chainWeight (fun k => M k.succ) s b := by
  rw [chainWeight, Fin.prod_univ_succ, rear_front_succ]
  simp only [rear_front_succ]
  simp only [chainWeight, front, Fin.cons_succ, Fin.cons_zero]

variable [DecidableEq I]

theorem path_entry (A : Matrix I I ℂ) (M : Fin n → Matrix I I ℂ) (a b : I) :
    (A * (List.ofFn M).prod) a b =
      ∑ s : Fin n → I, A a (rear s b 0) * chainWeight M s b := by
  induction n generalizing A a with
  | zero =>
    have h (s : Fin 0 → I) : rear s b 0 = b := by
      change rear s b (Fin.last 0) = _
      rw [rear, Fin.snoc_last]
    simp [chainWeight, h]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, cut_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [rear_front_zero, split_chain]

omit [Fintype I] [DecidableEq I] in
theorem close_path (s : Fin (n+1) → I) (i : Fin (n+1)) :
    rear s (s 0) i.succ = s (i+1) := by
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, rear, Fin.snoc_last, Fin.last_add_one]
  | cast j => rw [Fin.succ_castSucc, rear, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]

def circuit (M : Fin (n+1) → Matrix I I ℂ) :=
  ∑ s : Fin (n+1) → I, ∏ k, M k (s k) (s (k+1))

theorem circuit_trace (M : Fin (n+1) → Matrix I I ℂ) :
    circuit M = trace (List.ofFn M).prod := by
  have hx (s : Fin (n+1) → I) :
      (∏ k, M k (s k) (s (k+1))) = chainWeight M s (s 0) := by
    simp only [chainWeight, close_path]
  simp only [circuit, hx]
  rw [cut_sum, List.ofFn_succ, List.prod_cons, trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply]
  rw [path_entry]
  exact Finset.sum_congr rfl fun s _ => by
    rw [split_chain, show front a s 0 = a from Fin.cons_zero _ _]

theorem free_circuit (T : Matrix I I ℂ) :
    (∑ s : Fin (n+1) → I, ∏ k, T (s k) (s (k+1))) = trace (T^(n+1)) := by
  change circuit (fun _ : Fin (n+1) => T) = _
  rw [circuit_trace, List.ofFn_const, List.prod_replicate]

theorem powers_circuit (T : Matrix I I ℂ) {D t : ℕ} [NeZero (D*t)] :
    partitionTrace (T^D) t =
      (∑ s : Fin (D*t) → I, ∏ k, T (s k) (s (k+1))).re := by
  rw [partitionTrace, ← pow_mul]
  suffices ∀ m : ℕ, [NeZero m] →
      trace (T^m) = ∑ s : Fin m → I, ∏ k, T (s k) (s (k+1)) by rw [this (D*t)]
  intro m hm
  cases m with
  | zero => exact (hm.out rfl).elim
  | succ m => exact (free_circuit T).symm

end UnifiedTheory.Clay.YangMills.WilsonBox
end
