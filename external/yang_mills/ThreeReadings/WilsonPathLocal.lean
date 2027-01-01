import WilsonPathField
import WilsonPathBlock

/-!
A single native observable local to the first w slices can be evaluated
on every translated or reflected w-tick piece of the cyclic path.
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
    {w : ℕ} (hA : LocalOn (intervalSites n w) A)

def restriction : TestWord (NativeStep G k n) := fun z => A (decode n G k z)
def translatedField (n : Side) (d : ℕ) (U : SiteField G n) :=
  Lattice.translate (d • (step timeAxis : Site n)) U
def reflectedField (n : Side) (U : SiteField G n) := pull (Signed.mirror timeAxis) 0 U

theorem tick_index (t : Fin n.val) : (t.val : Fin n.val) = t := by
  apply Fin.ext
  rw [Fin.val_natCast, Nat.mod_eq_of_lt t.isLt]

variable (s : Fin n.val) (X : Fin n.val → NativeState G k n)
    (g : Fin n.val → NativeBond G k n)
include hA

theorem forward_local (a d : ℕ) (ha : a+w ≤ n.val) (he : s+a = (d : Fin n.val)) :
    restriction G k n A (piece a w (nativePath G k n s X g)) =
    A (translatedField G n d (nativeConfig G k n X g)) := by
  apply hA
  apply interval_agrees n G (by omega : w ≤ n.val)
  intro t ht x j
  rw [translatedField, Lattice.translate]
  dsimp only
  rw [site_shift, add_comm t]
  apply read_forward_step n G k X g
  rw [nativePath, forward_piece s X g ha ht, he, tick_index]

theorem reverse_local (a d : ℕ) (ha : a+w ≤ n.val) (he : s+a+w = (d : Fin n.val)) :
    restriction G k n A (turnWord (reverseStep G k n) (piece a w (nativePath G k n s X g))) =
    A (reflectedField G n (translatedField G n d (nativeConfig G k n X g))) := by
  apply hA
  apply interval_agrees n G (by omega : w ≤ n.val)
  intro t ht x j
  apply read_reflected_step n G k X g _ t d
  rw [nativePath, reverseStep, reverse_piece s X g _ ha ht, he, tick_index]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
