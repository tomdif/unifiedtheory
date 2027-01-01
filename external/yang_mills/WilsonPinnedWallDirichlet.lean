import Mathlib

/-! Finite Dirichlet minimization for one mode of the pinned Wilson
wall Hessian. Each end slice carries half the spatial action. -/

namespace WilsonPinnedWallDirichlet

noncomputable def pairing (mass : ℝ) (u v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => pairing mass u v j
      + (u (j+1)-u j)*(v (j+1)-v j)
      + (mass/2)*(u j*v j+u (j+1)*v (j+1))

/-- A discrete harmonic extension pairs with an arbitrary variation by
two endpoint terms, including when the time interval is only one tick. -/
theorem endpoint_pairing (mass : ℝ) (u v : ℕ → ℝ) (n : ℕ)
    (harm : ∀ j < n, u (j+2)+u j=(2+mass)*u (j+1)) :
    pairing mass u v (n+1) =
      ((1+mass/2)*u 0-u 1)*v 0 + ((1+mass/2)*u (n+1)-u n)*v (n+1) := by
  induction n with
  | zero =>
    simp [pairing]
    ring
  | succ n ih =>
    have inner := ih (fun j hj => harm j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have atLast := congrArg (fun y : ℝ => y*v (n+1)) (harm n (Nat.lt_succ_self n))
    change pairing mass u v (n+1) + _ + _ = _
    rw [inner]
    dsimp at atLast
    linear_combination -atLast

theorem energy_add (mass : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    pairing mass (fun j => u j+v j) (fun j => u j+v j) n =
      pairing mass u u n + 2*pairing mass u v n + pairing mass v v n := by
  induction n with
  | zero => simp [pairing]
  | succ n ih =>
    simp only [pairing, ih]
    ring

theorem energy_nonnegative {mass : ℝ} (hmass : 0 ≤ mass) (v : ℕ → ℝ) (n : ℕ) :
    0 ≤ pairing mass v v n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [pairing]
    have hlast : 0 ≤ mass/2 * (v n*v n + v (n+1)*v (n+1)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    linarith [mul_self_nonneg (v (n+1)-v n)]

/-- This minimization allows a zero spatial mode and arbitrary segment
length. No spectral gap is required for the spatial Hessian. -/
theorem minimizes_at_fixed_ends {mass : ℝ} (hmass : 0 ≤ mass)
    (u v : ℕ → ℝ) (n : ℕ)
    (harm : ∀ j < n, u (j+2)+u j=(2+mass)*u (j+1))
    (left : v 0=0) (right : v (n+1)=0) :
    pairing mass u u (n+1) ≤
      pairing mass (fun j => u j+v j) (fun j => u j+v j) (n+1) := by
  rw [energy_add, endpoint_pairing mass u v n harm, left, right]
  linarith [energy_nonnegative hmass v (n+1)]

#print axioms endpoint_pairing
#print axioms minimizes_at_fixed_ends

end WilsonPinnedWallDirichlet
