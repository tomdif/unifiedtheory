import WilsonSmearSum
import WilsonProductWindow

/-!
A single smearing rule for all marked plants. The link field and the
localization index are common throughout each product, in every arity.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox

open YM YM.Lattice YM.Extraction Filter
open scoped BigOperators Topology

variable {G : YM.Gauge} (C : Family G) (N p j : ℕ)

def plantObs (a : C.book.Plant) (U : YM.Wilson.Config G (C.side N p)) : ℂ :=
  letterSmear C N p a.2 (fun y => (localBump j a.1 (C.S.place y) : ℂ)) U

def wordObs (w : C.book.Word) (U : YM.Wilson.Config G (C.side N p)) : ℂ :=
  (w.map (fun a => plantObs C N p j a U)).prod

theorem wordObs_nil (U : YM.Wilson.Config G (C.side N p)) :
    wordObs C N p j [] U = 1 := rfl

theorem wordObs_append (v w : C.book.Word) (U : YM.Wilson.Config G (C.side N p)) :
    wordObs C N p j (v ++ w) U = wordObs C N p j v U * wordObs C N p j w U := by
  rw [wordObs, List.map_append, List.prod_append]
  rfl

theorem wordObs_carry (w : C.book.Word) (d : E4)
    (U : YM.Wilson.Config G (C.side N p)) :
    wordObs C N p j (Word.carry w d) U =
      ∏ i : Fin w.length, plantObs C N p j ((w.get i).1 + d, (w.get i).2) U := by
  let f : C.book.Plant → ℂ := fun a => plantObs C N p j (a.1 + d, a.2) U
  rw [wordObs, Word.carry, List.map_map]
  change (w.map f).prod = ∏ i, (f ∘ w.get) i
  rw [← Fin.prod_ofFn (f ∘ w.get), ← List.map_ofFn, List.ofFn_get]

theorem smearObservable_wordObs (w : C.book.Word) (d : E4) (t : Test w.length)
    (ht : ∀ y : Points w.length,
      t y = ∏ i, (localBump j (Points.across d (Word.positions w) i) (y i) : ℂ))
    (U : YM.Wilson.Config G (C.side N p)) :
    smearObservable C N p (Word.tokens w) t U = wordObs C N p j (Word.carry w d) U := by
  rw [smearObservable_product C N p (Word.tokens w) t
    (fun i z => (localBump j (Points.across d (Word.positions w) i) (C.S.place z) : ℂ))
    (fun r => ht (Order.cells C N p r)), wordObs_carry]
  rfl

theorem smearObservable_productWindow (w : C.book.Word) (d : E4) (hx : Word.distinct w) :
    ∀ᶠ j in atTop, ∀ (N p : ℕ) (U : YM.Wilson.Config G (C.side N p)),
      smearObservable C N p (Word.tokens w)
        ((productWindow (Points.across_in d (x := Word.positions w) hx)).test j) U =
          wordObs C N p j (Word.carry w d) U := by
  filter_upwards [productWindow_eventually (Points.across_in d (x := Word.positions w) hx)]
    with j hj
  exact fun N p U => smearObservable_wordObs C N p j w d _ hj U

theorem smearObservable_productWindow_zero (w : C.book.Word) (hx : Word.distinct w) :
    ∀ᶠ j in atTop, ∀ (N p : ℕ) (U : YM.Wilson.Config G (C.side N p)),
      smearObservable C N p (Word.tokens w)
        ((productWindow (x := Word.positions w) hx).test j) U = wordObs C N p j w U := by
  filter_upwards [productWindow_eventually (x := Word.positions w) hx] with j hj
  intro N p U
  have h := smearObservable_wordObs C N p j w 0 _ (by
    intro y
    simpa only [Points.across_coord, add_zero] using hj y) U
  simpa [Word.carry] using h

end UnifiedTheory.Clay.YangMills.WilsonBox
end
