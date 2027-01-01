import WilsonPathLocal

/-!
A cyclic cut at minus one slab width puts the first reflected copy first.
All occurrences are evaluated by the same function on open paths.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice
open scoped Fin.NatCast

variable (G : YM.Gauge) (k : ℕ) (n : Side) (A : SiteField G n → ℂ)

def twoField (r : ℕ) (U : SiteField G n) : ℂ :=
  conj (A (reflectedField G n U)) * A (translatedField G n r U)

def fourField (w : ℕ) (U : SiteField G n) : ℂ :=
  (conj (A (reflectedField G n U)) * A U) *
  (conj (A (reflectedField G n (translatedField G n (2*w) U))) *
    A (translatedField G n (2*w) U))

theorem translated_zero (U : SiteField G n) : translatedField G n 0 U = U := by
  funext e
  simp [translatedField, Lattice.translate]

variable {w : ℕ} (hA : LocalOn (intervalSites n w) A)
include hA

theorem two_observed {r : ℕ} (h : 2*w+r ≤ n.val) :
    Observed G k n (-(w : Fin n.val)) (twoField G n A r)
      (watchTwo (reverseStep G k n) (restriction G k n A) w r) := by
  intro X g
  rw [watch_pair_eval,
    reverse_local G k n A hA (-(w : Fin n.val)) X g 0 0 (by omega) (by simp),
    forward_local G k n A hA (-(w : Fin n.val)) X g (w+r) r (by omega)
      (by rw [Nat.cast_add]; abel), translated_zero]
  rfl

theorem four_observed (h : 4*w ≤ n.val) :
    Observed G k n (-(w : Fin n.val)) (fourField G n A w)
      (watchFour (reverseStep G k n) (restriction G k n A) w) := by
  intro X g
  rw [watch_four_eval,
    reverse_local G k n A hA (-(w : Fin n.val)) X g 0 0 (by omega) (by simp),
    reverse_local G k n A hA (-(w : Fin n.val)) X g (2*w) (2*w) (by omega) (by abel),
    forward_local G k n A hA (-(w : Fin n.val)) X g w 0 (by omega) (by simp),
    forward_local G k n A hA (-(w : Fin n.val)) X g (3*w) (2*w) (by omega)
      (by rw [show 3*w=w+2*w by omega, Nat.cast_add]; abel), translated_zero]
  rfl

end UnifiedTheory.Clay.YangMills.WilsonBox
end
