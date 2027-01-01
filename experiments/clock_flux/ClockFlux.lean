/-
Standalone bridge for the pinned Clock repository (Lean 4.34.1).
The heat-kernel minor argument supplying the triple inequality is written
in PRIMITIVE_CLOCK_DYNAMICS.md. This file does not import the arithmetic archive.
-/
import Chain

set_option autoImplicit false
noncomputable section
namespace ClockFlux
open IntegerLine Incidence

variable {S : Type*}

/-- An intervening state has to be at least as highly ranked at BOTH ends. -/
def edge (u : S → S → ℝ) (x y : S) : Prop :=
  x ≠ y ∧ ¬∃ z, z ≠ x ∧ z ≠ y ∧ u x y ≤ u x z ∧ u y x ≤ u y z

theorem rescale (u : S → S → ℝ) (f : S → ℝ → ℝ) (hf : ∀ x, StrictMono (f x)) :
    edge (fun i j => f i (u i j)) = edge u := by
  funext x y
  apply propext
  simp only [edge, (hf x).le_iff_le, (hf y).le_iff_le]

theorem split {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hua : a ≤ 1) (hub : b ≤ 1) (h : c < a*b) : c < a ∧ c < b :=
  ⟨h.trans_le (mul_le_of_le_one_right ha.le hub),
   h.trans_le (mul_le_of_le_one_left hb.le hua)⟩

def between (a k b : ℤ) := (a < k ∧ k < b) ∨ (b < k ∧ k < a)

theorem no_between (a b : ℤ) :
    (a ≠ b ∧ ¬∃ k, between a k b) ↔ Adj a b := by
  unfold Adj between
  constructor
  · rintro ⟨ne,h⟩
    by_contra h'
    apply h
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨a+1,by omega⟩
    · exact ⟨a-1,by omega⟩
  · intro h
    refine ⟨by omega,?_⟩
    rintro ⟨k,hk⟩
    omega

/-- The hypotheses allow unrelated numerical rulers in different rows. -/
def ordered (u : S → S → ℝ) (e : ℤ ≃ S) :=
  ∀ a k b : ℤ, between a k b →
    u (e a) (e b) < u (e a) (e k) ∧ u (e b) (e a) < u (e b) (e k)

theorem order_from_minors (u : S → S → ℝ) (e : ℤ ≃ S)
    (sym : ∀ i j, u i j = u j i) (pos : ∀ i j, 0 < u i j) (bd : ∀ i j, u i j ≤ 1)
    (minor : ∀ a k b : ℤ, a < k → k < b →
      u (e a) (e b) < u (e a) (e k) * u (e k) (e b)) : ordered u e := by
  have tri (a k b : ℤ) (ha : a < k) (hb : k < b) :
      u (e a) (e b) < u (e a) (e k) ∧ u (e b) (e a) < u (e b) (e k) := by
    have h := split (pos _ _) (pos _ _) (bd _ _) (bd _ _) (minor a k b ha hb)
    rw [sym (e b) (e a),sym (e b) (e k)]
    exact h
  intro a k b h
  rcases h with h|h
  · exact tri a k b h.1 h.2
  · exact (tri b k a h.1 h.2).symm

theorem chart_of_orders {u : S → S → ℝ} {e : ℤ ≃ S} (h : ordered u e)
    (a b : ℤ) : edge u (e a) (e b) ↔ Adj a b := by
  rw [← no_between]
  constructor
  · rintro ⟨ne,he⟩
    refine ⟨e.injective.ne_iff.mp ne,?_⟩
    rintro ⟨k,hk⟩
    have hz := h a k b hk
    unfold between at hk
    exact he ⟨e k,e.injective.ne (by omega),e.injective.ne (by omega),hz.1.le,hz.2.le⟩
  · rintro ⟨ne,he⟩
    refine ⟨e.injective.ne ne,?_⟩
    rintro ⟨z,hx,hy,h1,h2⟩
    obtain ⟨k,rfl⟩ := e.surjective z
    have ka : k ≠ a := fun eq => hx (congrArg e eq)
    have kb : k ≠ b := fun eq => hy (congrArg e eq)
    have nk : ¬between a k b := fun hk => he ⟨k,hk⟩
    have hcases : between a b k ∨ between b a k := by
      unfold between at *
      omega
    rcases hcases with h'|h'
    · exact (not_lt_of_ge h1) (h a b k h').1
    · exact (not_lt_of_ge h2) (h b a k h').1

theorem arithmetic {u : S → S → ℝ} {e : ℤ ≃ S} (h : ordered u e)
    (f : S → ℝ → ℝ) (hf : ∀ i, StrictMono (f i)) :
    let G := edge (fun i j => f i (u i j))
    Chain G ∧ adjacent (allAtoms G) = G ∧ recoversRing (allAtoms G) := by
  dsimp only
  rw [rescale u f hf]
  let _ : Infinite S := Infinite.of_injective e e.injective
  have hc := chainOfChart (e := e) (G := edge u) (chart_of_orders h)
  exact ⟨hc,(intrinsic hc).1,(intrinsic hc).2.1⟩

theorem depth_from_heat {u : S → S → ℝ} {e : ℤ ≃ S} (h : ordered u e)
    (f : S → ℝ → ℝ) (hf : ∀ i, StrictMono (f i)) (p : Nat.Primes)
    {a b : ℤ} (ne : a ≠ b) (k : ℕ) :
    lastTogether (edge (fun i j => f i (u i j))) (residue e p.val) k (e a) (e b) ↔
      k = (b-a).natAbs.factorization p.val := by
  rw [rescale u f hf]
  exact exponent_iff (chart_of_orders h) p ne k

theorem same_as_clock {u : ButtonLine.Button → ButtonLine.Button → ℝ}
    (h : ordered u ButtonLine.chart) : edge u = ButtonLine.neighbors := by
  funext x y
  obtain ⟨a,rfl⟩ := ButtonLine.chart.surjective x
  obtain ⟨b,rfl⟩ := ButtonLine.chart.surjective y
  exact propext ((chart_of_orders h a b).trans (ButtonLine.neighbors_iff a b).symm)

end ClockFlux
#print axioms ClockFlux.rescale
#print axioms ClockFlux.split
#print axioms ClockFlux.no_between
#print axioms ClockFlux.order_from_minors
#print axioms ClockFlux.chart_of_orders
#print axioms ClockFlux.arithmetic
#print axioms ClockFlux.depth_from_heat
#print axioms ClockFlux.same_as_clock
