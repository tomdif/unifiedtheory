import Mathlib

/-! Four copies of a finite transfer with binary seam permutations. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.FourReplicaParity

open scoped BigOperators Matrix

abbrev Sheet := Fin 4

def twist : Equiv.Perm Sheet := Equiv.swap 0 1 * Equiv.swap 2 3

def turn : Equiv.Perm Sheet := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The second seam carries the inverse rotation. -/
def wiring (b c : Bool) : Equiv.Perm Sheet :=
  (if c then turn⁻¹ else 1) * twist * (if b then turn else 1)

/-- Zero-based images of all four monodromies, including fixed sheets. -/
theorem wiring_table (b c : Bool) :
    (fun i => wiring b c i) = if b then
      (if c then ![2,3,0,1] else ![0,3,1,2]) else
      (if c then ![0,2,3,1] else ![1,0,3,2]) := by
  cases b <;> cases c <;> funext i <;> fin_cases i <;> decide

section Sewing

variable {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R]

/-- Sum over the four sheets' cut indices, before any cycle contraction. -/
def sewn (K : Matrix ι ι R) (w : Sheet → Sheet) : R :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    let x := ![a,b,c,d]
    K a (x (w 0)) * K b (x (w 1)) * K c (x (w 2)) * K d (x (w 3))

private def z₁ (K : Matrix ι ι R) := ∑ a, K a a
private def z₂ (K : Matrix ι ι R) := ∑ a, ∑ b, K a b * K b a
private def z₃ (K : Matrix ι ι R) := ∑ a, ∑ b, ∑ c, K a b * K b c * K c a

private theorem contract00 (K : Matrix ι ι R) :
    sewn K ![1,0,3,2] = z₂ K * z₂ K := by
  change (∑ a, ∑ b, ∑ c, ∑ d, K a b * K b a * K c d * K d c) = _
  simp only [z₂, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_assoc]

private theorem contract01 (K : Matrix ι ι R) :
    sewn K ![0,2,3,1] = z₁ K * z₃ K := by
  change (∑ a, ∑ b, ∑ c, ∑ d, K a a * K b c * K c d * K d b) = _
  simp only [z₁, z₃, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_assoc]

private theorem contract10 (K : Matrix ι ι R) :
    sewn K ![0,3,1,2] = sewn K ![0,2,3,1] := by
  change (∑ a, ∑ b, ∑ c, ∑ d, K a a * K b d * K c b * K d c) =
    ∑ a, ∑ b, ∑ c, ∑ d, K a a * K b c * K c d * K d b
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

private theorem contract11 (K : Matrix ι ι R) :
    sewn K ![2,3,0,1] = sewn K ![1,0,3,2] := by
  change (∑ a, ∑ b, ∑ c, ∑ d, K a c * K b d * K c a * K d b) =
    ∑ a, ∑ b, ∑ c, ∑ d, K a b * K b a * K c d * K d c
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

private theorem trace_two [DecidableEq ι] (K : Matrix ι ι R) : (K ^ 2).trace = z₂ K := by
  simp [sq, Matrix.trace, Matrix.mul_apply, z₂]

private theorem trace_three [DecidableEq ι] (K : Matrix ι ι R) : (K ^ 3).trace = z₃ K := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, z₃]
  simp only [mul_assoc]

/-- Contraction for every finite matrix, with the one-sheet base transfer `K`.
Taking `K` to be an `n`-step transfer gives the covered partition traces. -/
theorem four_replica_trace [DecidableEq ι] (K : Matrix ι ι R) (b c : Bool) :
    sewn K (fun i => wiring b c i) =
      if b = c then (K ^ 2).trace ^ 2 else K.trace * (K ^ 3).trace := by
  rw [wiring_table, trace_two, trace_three]
  change _ = if b = c then (z₂ K)^2 else z₁ K * z₃ K
  cases b <;> cases c
  · simpa [sq] using contract00 K
  · simpa using contract01 K
  · simpa using (contract10 K).trans (contract01 K)
  · simpa [sq] using (contract11 K).trans (contract00 K)

/-- Summing the intermediate slice between two arbitrary permutation seams
composes the transfers and the sheet permutations. -/
theorem middle_cut {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K L : Matrix ι ι R) (u v : Equiv.Perm σ) (x : σ → ι) :
    (∑ y : σ → ι, ∏ j, K (x (u.symm j)) (y j) * L (y j) (x (v j))) =
      ∏ i, (K * L) (x i) (x ((v*u) i)) := by
  let f := fun j t => K (x (u.symm j)) t * L t (x (v j))
  have h := Finset.prod_univ_sum (fun _ : σ => (Finset.univ : Finset ι)) f
  rw [Fintype.piFinset_univ] at h
  change (∑ y : σ → ι, ∏ j, f j (y j)) = _
  rw [← h]
  let g := fun j => (K * L) (x (u.symm j)) (x (v j))
  change (∏ j, g j) = _
  rw [← Equiv.prod_comp u g]
  simp [g]

/-- Keep both cut slices in the four-copy sum on two arcs with transfers `K,L`. -/
def twoSeams (K L : Matrix ι ι R) (u v : Equiv.Perm Sheet) : R :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    let x := ![a,b,c,d]
    ∑ y : Sheet → ι, ∏ j, K (x (u.symm j)) (y j) * L (y j) (x (v j))

theorem twoSeams_contract (K L : Matrix ι ι R) (u v : Equiv.Perm Sheet) :
    twoSeams K L u v = sewn (K*L) (fun i => (v*u) i) := by
  unfold twoSeams sewn
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact (middle_cut K L u v ![a,b,c,d]).trans (Fin.prod_univ_four _)

/-- Actual two-arc sum for a single transfer `T` at arbitrary arc lengths.
The total length contributes two double covers or a single and a triple cover. -/
theorem four_replica_cover_traces [DecidableEq ι] (T : Matrix ι ι R)
    (p q : ℕ) (b c : Bool) :
    twoSeams (T^p) (T^q) (if b then turn else 1) ((if c then turn⁻¹ else 1) * twist) =
      if b = c then (T^((p+q)*2)).trace^2
      else (T^(p+q)).trace * (T^((p+q)*3)).trace := by
  rw [twoSeams_contract, ← pow_add]
  simpa only [wiring, pow_mul] using four_replica_trace (T^(p+q)) b c

/-- Each one-bit marginal has the same total weight for either value. -/
theorem bit_marginals [DecidableEq ι] (K : Matrix ι ι R) (b : Bool) :
    (∑ c : Bool, sewn K (fun i => wiring b c i)) = (K^2).trace^2 + K.trace * (K^3).trace ∧
    (∑ c : Bool, sewn K (fun i => wiring c b i)) = (K^2).trace^2 + K.trace * (K^3).trace := by
  cases b <;> simp [four_replica_trace, add_comm]

end Sewing

section Correlation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed expectation with equal priors on the four bit pairs. -/
noncomputable def parity (K : Matrix ι ι ℝ) : ℝ :=
  (∑ b : Bool, ∑ c : Bool, (if b = c then (1 : ℝ) else -1) *
    sewn K (fun i => wiring b c i)) / (∑ b : Bool, ∑ c : Bool, sewn K (fun i => wiring b c i))

noncomputable def curvature (K : Matrix ι ι ℝ) : ℝ :=
  K.trace * (K ^ 3).trace / (K ^ 2).trace ^ 2 - 1

/-- The annealed finite-matrix parity equals `-V/(2+V)` with `V` the
three-cover partition curvature. Both normalization denominators are positive. -/
theorem parity_eq_curvature (K : Matrix ι ι ℝ) (h₂ : 0 < (K^2).trace)
    (hs : 0 < (K^2).trace ^ 2 + K.trace * (K^3).trace) :
    parity K = -curvature K / (2 + curvature K) := by
  simp only [parity, Fintype.sum_bool, four_replica_trace, curvature]
  let A := (K^2).trace^2
  let B := K.trace * (K^3).trace
  change ((1 * A + -1 * B) + (-1 * B + 1 * A)) / ((A+B)+(B+A)) =
    -(B/A-1)/(2+(B/A-1))
  have hA : 0 < A := sq_pos_of_pos h₂
  have hp : 2 + (B/A-1) = (A+B)/A := by field_simp; ring
  rw [hp]
  change 0 < A+B at hs
  have hx : (A+B)+(B+A) ≠ 0 := by linarith
  field_simp [hA.ne', hs.ne', hx]
  ring

open Matrix Unitary

private theorem trace_pow_spectrum (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (k : ℕ) :
    (K^k).trace = ∑ i, hK.1.eigenvalues i ^ k := by
  conv_lhs => rw [hK.1.spectral_theorem, ← map_pow, conjStarAlgAut_apply,
    trace_mul_cycle, coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  rfl

/-- Log-convexity of the first three cover traces for a positive semidefinite transfer. -/
theorem cover_trace_logConvex (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    (K^2).trace ^ 2 ≤ K.trace * (K^3).trace := by
  have ht := trace_pow_spectrum K hK 1
  simp only [pow_one] at ht
  rw [trace_pow_spectrum K hK 2, ht, trace_pow_spectrum K hK 3]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun i _ => hK.eigenvalues_nonneg i) (fun i _ => pow_nonneg (hK.eigenvalues_nonneg i) 3)
    (fun i _ => by ring)

theorem parity_nonpositive (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (h₂ : 0 < (K^2).trace) : parity K ≤ 0 := by
  have hA := sq_pos_of_pos h₂
  have hCS := cover_trace_logConvex K hK
  have hV : 0 ≤ curvature K := sub_nonneg.mpr ((one_le_div hA).mpr hCS)
  rw [parity_eq_curvature K h₂ (by linarith)]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hV) (by linarith)

end Correlation

#print axioms wiring_table
#print axioms four_replica_trace
#print axioms middle_cut
#print axioms four_replica_cover_traces
#print axioms bit_marginals
#print axioms parity_eq_curvature
#print axioms cover_trace_logConvex
#print axioms parity_nonpositive

end UnifiedTheory.Clay.YangMills.FourReplicaParity
