import WilsonPathJoin
import WilsonSliceReading
import WilsonSlabs

/-!
One-step matrix units on the actual time-last Wilson stack. Pointwise
identities of local observables suffice for both marked contractions.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice

variable (G : YM.Gauge) (k : ℕ) (n : Side)

abbrev NativeStep := SliceStep (NativeState G k n) (NativeBond G k n)
abbrev SiteField := YM.Wilson.Config G n

def reverseStep : Equiv.Perm (NativeStep G k n) := flipStep (inverseField G k)

def nativePath := @shiftedPath (NativeState G k n) (NativeBond G k n) n.val inferInstance

variable (β : ℝ)

def localWeight : Weight (NativeState G k n) (NativeBond G k n) :=
  let d := spaceShift n n n
  tickAtom G k Prod.fst (incident d) β (spatialEnergy G k d)

theorem reverse_weight (a b : NativeState G k n) (j : NativeBond G k n) :
    localWeight G k n β b a (inverseField G k j) = localWeight G k n β a b j :=
  tickAtom_reverse G k _ _ β _ a b j

def nativeStrip (D : Side) :=
  let d := spaceShift n n n
  tickStrip G k Prod.fst (incident d) β (spatialEnergy G k d) D.val D.property

theorem native_clock (D : Side) :
    (matrixTick (localWeight G k n β))^D.val = (nativeStrip G k n β D).Q := by
  change _ = (sliceTick G k (spaceShift n n n) β)^D.val
  congr 1
  ext a b
  rw [matrixTick, sum_unit, sliceTick, tick_apply_sum]
  rfl

def Observed (s : Fin n.val) (A : SiteField G n → ℂ) (F : TestWord (NativeStep G k n)) : Prop :=
  ∀ X g, A (nativeConfig G k n X g) = F (nativePath G k n s X g)

theorem observe_trace {s : Fin n.val} {A : SiteField G n → ℂ} {F : TestWord (NativeStep G k n)}
    (h : Observed G k n s A F) :
    nativeNumerator G k n β A = trace (propagate (unitTick (localWeight G k n β)) n.val F) := by
  rw [path_trace_shift _ s, nativeNumerator]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun g _ => ?_
  rw [h X g]
  rfl

def openSlab (F : TestWord (NativeStep G k n)) (w : ℕ) : Slab (NativeState G k n) where
  labels := Fin w → NativeStep G k n
  finite := by
    letI : Fintype (NativeStep G k n) := inferInstanceAs
      (Fintype (SliceStep (NativeState G k n) (NativeBond G k n)))
    exact inferInstanceAs (Fintype (Fin w → NativeStep G k n))
  amp a b z := F (List.ofFn z) * pathMat (unitTick (localWeight G k n β)) (List.ofFn z) a b

theorem openSlab_eq (F : TestWord (NativeStep G k n)) (w : ℕ) :
    contract (openSlab G k n β F w) = openMark (localWeight G k n β) F w := by
  ext a b
  rw [openMark, propagate, Matrix.sum_apply]
  rfl

variable (F : TestWord (NativeStep G k n)) (D : Side)
    {P W : ℕ} {s : Fin n.val} {A : SiteField G n → ℂ}

theorem observe_pair (r : ℕ) (h : n.val = D.val*P) (hr : 2*W+r ≤ P)
    (ha : Observed G k n s A (watchTwo (reverseStep G k n) F (D.val*W) (D.val*r))) :
    (nativeNumerator G k n β A).re =
      (joinTwo (nativeStrip G k n β D).Q (openSlab G k n β F (D.val*W)) r (P-2*W-r)).re := by
  rw [observe_trace G k n β ha, reverseStep,
    two_ticks _ _ _ (reverse_weight G k n β) D.val P W r h hr,
    join_two]
  erw [openSlab_eq, native_clock]
  rfl

theorem observe_four (h : n.val = D.val*P) (hw : 4*W ≤ P)
    (ha : Observed G k n s A (watchFour (reverseStep G k n) F (D.val*W))) :
    nativeNumerator G k n β A =
      joinFour (nativeStrip G k n β D).Q (openSlab G k n β F (D.val*W)) (P-4*W) := by
  rw [observe_trace G k n β ha, reverseStep,
    four_ticks _ _ _ (reverse_weight G k n β) D.val P W h hw,
    join_four]
  erw [openSlab_eq, native_clock]
  rfl

end UnifiedTheory.Clay.YangMills.WilsonBox
end
