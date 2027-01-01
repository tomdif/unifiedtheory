import WilsonSlices
import WilsonTraceCells
import WilsonBoxStep

/-!
Concrete rectangles of the Wilson quadrature, with axes measured in
blocks of two physical units. Their transfer traces and the normalization
of the two cubes are consequences of the actual link energy.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice

variable (G : YM.Gauge) (k : ℕ) (β : ℝ)

theorem grid_trace {S : Type} [Fintype S] [DecidableEq S] (d : Fin 3 → S → S)
    (m : ℕ) [NeZero m] :
    gridZ G k (stackedShift (fun i : Fin m => i+1) d) β =
      partitionTrace (sliceTick G k d β) m := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [partitionTrace, ← free_circuit]
    exact slice_partition G k d (Equiv.addRight (1 : Fin (m+1))) β

def rectZ (x y z t : Side) := gridZ G k (rectShift x y z t) β

theorem rectZ_turn (x y z t : Side) :
    rectZ G k β x y z t = rectZ G k β y z t x := by
  obtain ⟨e,p,h⟩ := rect_turn x y z t
  exact gridZ_equiv G k _ _ β e p h

theorem rectZ_spin (x y z t : Side) :
    rectZ G k β x y z t = rectZ G k β y z x t := by
  obtain ⟨e,p,h⟩ := rect_spin x y z t
  exact gridZ_equiv G k _ _ β e p h

theorem rectZ_cube (n : Side) : rectZ G k β n n n n = approxPartition G n β k := by
  obtain ⟨e,h⟩ := rect_native n
  rw [← gridZ_native]
  exact gridZ_equiv G k _ _ β e (Equiv.refl _) h

variable (D : Side)

def positiveSide (n : ℕ) : Side := ⟨max n 1, by omega⟩

def ticks (n : ℕ) : Side := 2 * positiveSide n * D

theorem ticks_eq (n : Side) : ticks D n.val = 2*n*D := by
  have h : positiveSide n.val = n := by
    apply Subtype.ext
    exact max_eq_left n.property
  rw [ticks, h]

theorem ticks_count (n : ℕ) (hn : 0 < n) : (ticks D n).val = D.val * (2*n) := by
  change 2 * max n 1 * D.val = _
  rw [max_eq_left hn, mul_comm]

def torusStrip (x y z : ℕ) : Strip :=
  let d := spaceShift (ticks D x) (ticks D y) (ticks D z)
  tickStrip G k Prod.fst (incident d) β (spatialEnergy G k d) D.val D.property

theorem torus_trace (x y z t : ℕ) (ht : 0 < t) :
    partitionTrace (torusStrip G k β D x y z).Q (2*t) =
      rectZ G k β (ticks D x) (ticks D y) (ticks D z) (ticks D t) := by
  rw [rectZ, rectShift, grid_trace]
  let d := spaceShift (ticks D x) (ticks D y) (ticks D z)
  change partitionTrace ((sliceTick G k d β)^D.val) (2*t) = _
  rw [partitionTrace, ← pow_mul, partitionTrace, ticks_count D t ht]

theorem torus_value (x y z t : ℕ) (ht : 0 < t) :
    value (asCell (torusStrip G k β D x y z)) t =
      Real.log (rectZ G k β (ticks D x) (ticks D y) (ticks D z) (ticks D t)) := by
  rw [trace_value, torus_trace _ _ _ _ _ _ _ _ ht]

def torusBoxes : Boxes where
  atSide x y z := asCell (torusStrip G k β D x y z)
  turn x y z t hx _ _ ht := by
    rw [torus_value _ _ _ _ _ _ _ _ ht, torus_value _ _ _ _ _ _ _ _ hx, rectZ_turn]
  spin x y z t _ _ _ ht := by
    rw [torus_value _ _ _ _ _ _ _ _ ht, torus_value _ _ _ _ _ _ _ _ ht, rectZ_spin]

theorem torus_cube (n : Side) :
    cube (torusBoxes G k β D) n.val = Real.log (approxPartition G (2*n*D) β k) := by
  change value (asCell (torusStrip G k β D n.val n.val n.val)) n.val = _
  refine (torus_value G k β D n.val n.val n.val n.val n.property).trans ?_
  rw [rectZ_cube, ticks_eq]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
