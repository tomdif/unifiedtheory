import WilsonPathJoin

/-!
The three blocks needed for the paired and repeated measurements,
as restrictions of a single time-shifted cyclic path.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

variable {I J U : Type}

def piece (a w : ℕ) (z : List U) := (z.drop a).take w

theorem watch_pair_eval (ρ : Equiv.Perm U) (F : TestWord U) (w r : ℕ) (z : List U) :
    watchTwo ρ F w r z =
      conj (F (turnWord ρ (piece 0 w z))) * F (piece (w+r) w z) := by
  simp [watchTwo, splice, backward, piece, blank, List.drop_drop]

theorem watch_four_eval (ρ : Equiv.Perm U) (F : TestWord U) (w : ℕ) (z : List U) :
    watchFour ρ F w z =
      (conj (F (turnWord ρ (piece 0 w z))) * F (piece w w z)) *
      (conj (F (turnWord ρ (piece (2*w) w z))) * F (piece (3*w) w z)) := by
  simp [watchFour, splice, backward, piece, blank, List.drop_drop, mul_assoc,
    show w + w = 2*w by omega, show 2*w+w = 3*w by omega]

theorem piece_length {a w : ℕ} {z : List U} (h : a+w ≤ z.length) :
    (piece a w z).length = w := by
  rw [piece, List.length_take, List.length_drop]
  omega

open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] (s : Fin m) (X : Fin m → I) (g : Fin m → J)
    {a w i : ℕ}

theorem forward_piece (hw : a+w ≤ m) (hi : i < w) :
    (piece a w (shiftedPath s X g))[i]? =
      some (X (s+a+i), X (s+a+i+1), g (s+a+i)) := by
  have h : i < (piece a w (shiftedPath s X g)).length := by
    rw [piece_length (by simpa [shiftedPath] using hw)]
    exact hi
  rw [List.getElem?_eq_getElem h]
  simp only [piece, List.getElem_take, List.getElem_drop,
    shiftedPath, List.getElem_ofFn]
  have he : ∀ h : a+i < m, (⟨a+i,h⟩ : Fin m) = (a:Fin m)+i := by
    intro h
    rw [← Nat.cast_add]
    ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt h]
  simp only [he, add_assoc]

theorem reverse_piece (σ : Equiv.Perm J) (hw : a+w ≤ m) (hi : i < w) :
    (turnWord (flipStep σ) (piece a w (shiftedPath s X g)))[i]? =
      some (X (s+a+w-i), X (s+a+w-i-1), σ (g (s+a+w-i-1))) := by
  have hl : (piece a w (shiftedPath s X g)).length = w :=
    piece_length (by simpa [shiftedPath] using hw)
  rw [turnWord, List.getElem?_map, List.getElem?_reverse (by omega), hl,
    forward_piece s X g hw (show w-1-i < w by omega)]
  have he : ((w-1-i : ℕ) : Fin m) = (w:Fin m)-i-1 := by
    have e := congrArg (fun b : ℕ => (b : Fin m)) (show w-1-i+i+1 = w by omega)
    simp only [Nat.cast_add, Nat.cast_one] at e
    rw [← e]
    abel
  simp only [Option.map_some, flipStep, Equiv.coe_fn_mk, he]
  rw [show s+a+((w:Fin m)-i-1) = s+a+w-i-1 by abel, sub_add_cancel]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
