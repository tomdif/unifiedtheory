import Mathlib

/-! Algebra and graph counting used in the generic rooted Wilson seam
reconstruction. The real-algebraic dimension and coarea arguments are
given separately in the research note. -/

namespace WilsonRootedSeamIncidence

/-- The only pair of endpoint gauges fixing every possible link is a
common central gauge. -/
theorem fixed_link_for_all_inputs {G : Type*} [Group G] (a b : G)
    (h : ∀ x : G, a * x * b⁻¹ = x) :
    a = b ∧ ∀ x : G, a * x = x * a := by
  have he (x : G) : a * x = x * b := by
    simpa [mul_assoc] using congrArg (fun y => y * b) (h x)
  have hab : a = b := by simpa using he 1
  exact ⟨hab, fun x => hab ▸ he x⟩

/-- Each vertex owns three outgoing edges. An entering edge makes the
number of touched readings strictly exceed three times the size of the
set of vertices where the competing gauge is noncentral. -/
theorem touched_edges_exceed_unknowns {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (step : Fin 3 → V → V)
    (enter : ∃ v i, v ∉ S ∧ step i v ∈ S) :
    3 * S.card < (Finset.univ.filter
      (fun p : V × Fin 3 => p.1 ∈ S ∨ step p.2 p.1 ∈ S)).card := by
  classical
  let A := S ×ˢ (Finset.univ : Finset (Fin 3))
  let B := Finset.univ.filter (fun p : V × Fin 3 => p.1 ∈ S ∨ step p.2 p.1 ∈ S)
  have hAB : A ⊂ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_product.mp hp).1⟩
    · obtain ⟨v,i,hv,hi⟩ := enter
      intro eq
      have hm : (v,i) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi⟩
      exact hv (Finset.mem_product.mp (eq ▸ hm : (v,i) ∈ A)).1
  simpa [A, B, Nat.mul_comm] using Finset.card_lt_card hAB

/-- A line of ordinary difference equations with one sign-reversing
wrap has no nonzero null vector. This includes the final wrap row. -/
theorem antiperiodic_line_kernel (x : ℕ → ℝ) (n : ℕ)
    (step : ∀ k < n, x (k+1) = x k) (wrap : x 0 = -x n) :
    ∀ k ≤ n, x k = 0 := by
  have const : ∀ k ≤ n, x k = x 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      exact (step k (by omega)).trans (ih (by omega))
  have hz : x 0 = 0 := by linarith [const n (le_refl n)]
  exact fun k hk => (const k hk).trans hz

#print axioms fixed_link_for_all_inputs
#print axioms touched_edges_exceed_unknowns
#print axioms antiperiodic_line_kernel

end WilsonRootedSeamIncidence
