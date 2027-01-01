import WilsonTick

/-!
Rectangular tori as a stack of three-dimensional slices. Axis zero
advances the stack. The four-side turn and the three-side spin are
literal coordinate permutations with the indicated axis actions.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

open YM YM.Lattice
open scoped Matrix

abbrev TripleSite (x y z : Side) := Fin x.val × Fin y.val × Fin z.val

def spaceShift (x y z : Side) : Fin 3 → TripleSite x y z → TripleSite x y z :=
  ![fun r => (r.1 + 1, r.2.1, r.2.2),
    fun r => (r.1, r.2.1 + 1, r.2.2),
    fun r => (r.1, r.2.1, r.2.2 + 1)]

def stackedShift {I S : Type} (σ : I → I) (d : Fin 3 → S → S) :
    Axis → I × S → I × S :=
  Fin.cons (fun r => (σ r.1, r.2)) (fun j r => (r.1, d j r.2))

def rectShift (x y z t : Side) :=
  stackedShift (fun i : Fin t.val => i + 1) (spaceShift x y z)

theorem stackedShift_zero {I S : Type} (σ : I → I) (d : Fin 3 → S → S) (r : I × S) :
    stackedShift σ d 0 r = (σ r.1, r.2) := rfl

theorem stackedShift_succ {I S : Type} (σ : I → I) (d : Fin 3 → S → S)
    (j : Fin 3) (r : I × S) :
    stackedShift σ d j.succ r = (r.1, d j r.2) := by
  rw [stackedShift, Fin.cons_succ]

def turnAxes : Equiv.Perm Axis where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def spinAxes : Equiv.Perm Axis where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def turnSites (x y z t : Side) :
    (Fin t.val × TripleSite x y z) ≃ (Fin x.val × TripleSite y z t) where
  toFun r := (r.2.1, r.2.2.1, r.2.2.2, r.1)
  invFun r := (r.2.2.2, r.1, r.2.1, r.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def spinSites (x y z t : Side) :
    (Fin t.val × TripleSite x y z) ≃ (Fin t.val × TripleSite y z x) where
  toFun r := (r.1, r.2.2.1, r.2.2.2, r.2.1)
  invFun r := (r.1, r.2.2.2, r.2.1, r.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem turnSites_shift (x y z t : Side) (i : Axis) (r : Fin t.val × TripleSite x y z) :
    turnSites x y z t (rectShift x y z t i r) =
      rectShift y z t x (turnAxes i) (turnSites x y z t r) := by
  fin_cases i <;> rfl

theorem spinSites_shift (x y z t : Side) (i : Axis) (r : Fin t.val × TripleSite x y z) :
    spinSites x y z t (rectShift x y z t i r) =
      rectShift y z x t (spinAxes i) (spinSites x y z t r) := by
  fin_cases i <;> rfl

theorem rect_turn (x y z t : Side) :
    ∃ (e : (Fin t.val × TripleSite x y z) ≃ (Fin x.val × TripleSite y z t))
      (p : Equiv.Perm Axis),
      ∀ i r, e (rectShift x y z t i r) = rectShift y z t x (p i) (e r) :=
  ⟨turnSites x y z t, turnAxes, turnSites_shift x y z t⟩

theorem rect_spin (x y z t : Side) :
    ∃ (e : (Fin t.val × TripleSite x y z) ≃ (Fin t.val × TripleSite y z x))
      (p : Equiv.Perm Axis),
      ∀ i r, e (rectShift x y z t i r) = rectShift y z x t (p i) (e r) :=
  ⟨spinSites x y z t, spinAxes, spinSites_shift x y z t⟩

def gridTuple (n : Side) : (Fin n.val × TripleSite n n n) ≃ Four (Fin n.val) where
  toFun r := ![r.1, r.2.1, r.2.2.1, r.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem gridTuple_shift (n : Side) (i : Axis) (r : Fin n.val × TripleSite n n n) (j : Axis) :
    gridTuple n (rectShift n n n n i r) j =
      if j = i then gridTuple n r j + 1 else gridTuple n r j := by
  fin_cases i <;> fin_cases j <;> rfl

def nativeSites (n : Side) : (Fin n.val × TripleSite n n n) ≃ Site n :=
  (gridTuple n).trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv n.val).toEquiv)

theorem nativeSites_apply (n : Side) (r : Fin n.val × TripleSite n n n) (i : Axis) :
    nativeSites n r i = ZMod.finEquiv n.val (gridTuple n r i) := rfl

theorem nativeSites_shift (n : Side) (i : Axis) (r : Fin n.val × TripleSite n n n) :
    nativeSites n (rectShift n n n n i r) = nativeSites n r + step i := by
  funext j
  rw [nativeSites_apply, Pi.add_apply, nativeSites_apply, step_apply, gridTuple_shift]
  split <;> simp

theorem rect_native (n : Side) :
    ∃ e : (Fin n.val × TripleSite n n n) ≃ Site n,
      ∀ i r, e (rectShift n n n n i r) = e r + step i :=
  ⟨nativeSites n, nativeSites_shift n⟩

/-- The stack index is native axis zero in nativeSites. To place the
same index on the upstream time axis, turn the tuple first. -/
def nativeTimeSites (n : Side) : (Fin n.val × TripleSite n n n) ≃ Site n :=
  (turnSites n n n n).trans (nativeSites n)

theorem rect_time_last (n : Side) (i : Axis) (r : Fin n.val × TripleSite n n n) :
    nativeTimeSites n (rectShift n n n n i r) =
      nativeTimeSites n r + step (turnAxes i) := by
  rw [nativeTimeSites, Equiv.trans_apply, turnSites_shift, nativeSites_shift, Equiv.trans_apply]

theorem nativeTimeSites_time (n : Side) (r : Fin n.val × TripleSite n n n) :
    nativeTimeSites n r timeAxis = ZMod.finEquiv n.val r.1 := rfl

theorem turnAxes_zero : turnAxes 0 = timeAxis := rfl

theorem turnAxes_succ (i : Fin 3) : turnAxes i.succ = i.castSucc := by
  fin_cases i <;> rfl

end UnifiedTheory.Clay.YangMills.WilsonBox
end
