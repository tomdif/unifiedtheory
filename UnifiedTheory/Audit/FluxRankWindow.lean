/-
The two-slot rule for a finite consecutive flux box with at least four
vertices. The path counts providing the margins belong to the written note.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.FluxRankWindow

def gap (a b : ℤ) := max (a-b) (b-a)
def inside (n i : ℤ) := 0 ≤ i ∧ i ≤ n

/-- Any two-slot choice consistent with separating distances 1, 2 and larger.
The endpoint exception is kept explicit. -/
def slots (n i j : ℤ) := gap i j = 1 ∨ ((i=0 ∨ i=n) ∧ gap i j=2)

theorem mutual_slots {i j n : ℤ} (h : 3 ≤ n) (hi : inside n i) (hj : inside n j) :
    slots n i j ∧ slots n j i ↔ gap i j=1 := by
  unfold slots gap
  unfold inside at *
  omega

theorem two_choices {n i : ℤ} (h : 3 ≤ n) (hi : inside n i) :
    ∃ j k : ℤ, j≠k ∧ inside n j ∧ inside n k ∧
      ∀ a, inside n a → (slots n i a ↔ a=j ∨ a=k) := by
  unfold inside at *
  unfold slots gap
  by_cases hl : i=0
  · refine ⟨1,2,by omega,by omega,by omega,?_⟩
    intro a ha
    omega
  by_cases hr : i=n
  · refine ⟨n-1,n-2,by omega,by omega,by omega,?_⟩
    intro a ha
    omega
  refine ⟨i-1,i+1,by omega,by omega,by omega,?_⟩
  intro a ha
  omega

theorem separation {n i j k : ℤ} (hi : inside n i) (hj : inside n j)
    (hne : k ≠ i) (hy : slots n i j) (hn : ¬ slots n i k) :
    (gap i j=1 ∧ 2 ≤ gap i k) ∨ (gap i j=2 ∧ 3 ≤ gap i k) := by
  unfold slots gap at *
  unfold inside at *
  omega

theorem robust {a b A B r a' b' : ℝ} (ha : A≤a) (hb : b≤B)
    (e₁ : |a'-a|≤r) (e₂ : |b'-b|≤r) (h : 2*r<A-B) : b'<a' := by
  obtain ⟨h1,_⟩ := abs_le.mp e₁
  obtain ⟨_,h2⟩ := abs_le.mp e₂
  linarith

theorem slot_preferred {n i j k : ℤ} (hi : inside n i) (hj : inside n j)
    (hne : k ≠ i) (hy : slots n i j) (hn : ¬ slots n i k)
    {s t : ℤ → ℝ} {L₁ U₂ L₂ U₃ r : ℝ}
    (lj : gap i j=1 → L₁ ≤ s j) (lk : 2 ≤ gap i k → s k ≤ U₂)
    (mj : gap i j=2 → L₂ ≤ s j) (mk : 3 ≤ gap i k → s k ≤ U₃)
    (ej : |t j-s j| ≤ r) (ek : |t k-s k| ≤ r)
    (s₁ : 2*r < L₁-U₂) (s₂ : 2*r < L₂-U₃) (f : ℝ → ℝ) (hf : StrictMono f) :
    f (t k)<f (t j) := by
  apply hf
  rcases separation hi hj hne hy hn with h|h
  · exact robust (lj h.1) (lk h.2) ej ek s₁
  · exact robust (mj h.1) (mk h.2) ej ek s₂

end UnifiedTheory.Audit.FluxRankWindow
