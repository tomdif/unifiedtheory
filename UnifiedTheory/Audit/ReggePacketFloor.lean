import Mathlib

namespace ReggePacketFloor

/-- Sum of the products left after independently deleting one factor. -/
def deleted : List ℝ → ℝ
  | [] => 0
  | x :: xs => xs.prod + x * deleted xs

private theorem nonneg_product {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact mul_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem nonneg_deleted {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ deleted l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht : ∀ x ∈ l, 0 ≤ x := fun x hx => h x (by simp [hx])
    exact add_nonneg (nonneg_product ht) (mul_nonneg (h a (by simp)) (ih ht))

/-- Nonnegative base weights can have zeros. Giving every factor an additive
floor changes the product by at most the floor times its one-deletion sum. -/
theorem product_floor (e : ℝ) (he : 0 ≤ e) (l : List ℝ)
    (hl : ∀ x ∈ l, 0 ≤ x) :
    let raised := l.map (fun x => e + x)
    0 ≤ raised.prod - l.prod ∧ raised.prod - l.prod ≤ e * deleted raised := by
  induction l with
  | nil => simp [deleted]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ l, 0 ≤ x := fun x hx => hl x (by simp [hx])
    have hr : ∀ x ∈ l.map (fun y => e+y), 0 ≤ x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact add_nonneg he (ht y hy)
    obtain ⟨hlo,hhi⟩ := ih ht
    dsimp only at hlo hhi ⊢
    simp only [List.map_cons, List.prod_cons, deleted]
    constructor
    · nlinarith [mul_nonneg he (nonneg_product hr), mul_nonneg ha hlo]
    · nlinarith [mul_le_mul_of_nonneg_left hhi ha,
        mul_nonneg (mul_nonneg he he) (nonneg_deleted hr)]

#print axioms product_floor

end ReggePacketFloor
