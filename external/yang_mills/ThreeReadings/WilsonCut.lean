import WilsonAtomicGlue
import WilsonSlabs
import WilsonTorus
import WilsonSliceReading

/-!
For Wilson quadrature the boxes, free traces, normalizations, and marked
spectral formulas are derived. What remains here about a local probe is
the cut into copies of one common open slab with separated supports.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order) (R : Side)

def measurement (u : Index) (k : ℕ) :=
  let p := halfPeriod C f u.2.1
  torusStrip G k (C.beta (f.mesh u.2.2) (f.per u.2.1)) (C.S.denominator (f.mesh u.2.2)) p p p

def comparisons (u : Index) (k : ℕ) :=
  torusBoxes G k (C.beta (f.mesh u.2.2) (f.per u.2.1)) (C.S.denominator (f.mesh u.2.2))

theorem comparison_cubes (u : Index) (k : ℕ) :
    16*cube (comparisons C f u k) R.val - cube (comparisons C f u k) (2*R.val) =
      finiteDifference C R (f.mesh u.2.2) (f.per u.2.1) k := by
  unfold comparisons finiteDifference finiteCube
  change 16*cube _ R.val - cube _ (2*R : Side).val = _
  rw [torus_cube, torus_cube]

theorem clock_positive (b : ℕ) : 0 < halfPeriod C f b := by
  have h := (C.S.period (f.per b)).property
  have h' := period_eq C f b
  change 0 < (C.S.period (f.per b)).val at h
  omega

theorem ticks_side (N b : ℕ) :
    ticks (C.S.denominator N) (halfPeriod C f b) = C.side N (f.per b) := by
  apply Subtype.ext
  change (ticks _ _).val = (C.S.period (f.per b)).val * (C.S.denominator N).val
  rw [ticks_count _ _ (clock_positive C f b), period_eq, mul_comm]

theorem measurement_partition (u : Index) (k : ℕ) :
    partitionTrace (measurement C f u k).Q (2*halfPeriod C f u.2.1) =
      approxPartition G (C.side (f.mesh u.2.2) (f.per u.2.1))
        (C.beta (f.mesh u.2.2) (f.per u.2.1)) k := by
  unfold measurement
  dsimp only
  rw [torus_trace _ _ _ _ _ _ _ _ (clock_positive C f u.2.1), rectZ_cube, ticks_side]

def numerator {n : ℕ} {x : Points n} (W : Window x) (v : Fin n → C.book.Token)
    (u : Index) (k : ℕ) :=
  let N := f.mesh u.2.2
  let p := f.per u.2.1
  nativeNumerator G k (C.side N p) (C.beta N p) (smearObservable C N p v (W.test u.1))

theorem smoothed_eq {n : ℕ} {x : Points n} (W : Window x) (v : Fin n → C.book.Token)
    (u : Index) (k : ℕ) :
    smoothed C f W v u k = (numerator C f W v u k).re /
      partitionTrace (measurement C f u k).Q (2*halfPeriod C f u.2.1) := by
  rw [smoothed, native_reading, measurement_partition]
  rfl

def insert (u : Index) (k W : ℕ) (S : Slab (measurement C f u k).State) :
    Marked (comparisons C f u k) (halfPeriod C f u.2.1) :=
  ⟨W, rotated (measurement C f u k) (contract S) W⟩

theorem insert_pair (u : Index) (k W : ℕ) (S : Slab (measurement C f u k).State)
    (n : ℕ) (hn : 2*W+n < 2*halfPeriod C f u.2.1) :
    read (insert C f u k W S) n =
      (joinTwo (measurement C f u k).Q S n (2*halfPeriod C f u.2.1-2*W-n)).re /
        partitionTrace (measurement C f u k).Q (2*halfPeriod C f u.2.1) := by
  rw [join_two]
  exact (two_formula (measurement C f u k) (contract S) hn).symm

theorem insert_four (u : Index) (k W : ℕ) (S : Slab (measurement C f u k).State)
    (hw : 4*W < 2*halfPeriod C f u.2.1) :
    repeatNorm (insert C f u k W S) =
      Real.sqrt ((joinFour (measurement C f u k).Q S (2*halfPeriod C f u.2.1-4*W)).re /
        partitionTrace (measurement C f u k).Q (2*halfPeriod C f u.2.1)) := by
  rw [join_four]
  exact congrArg Real.sqrt (four_formula (measurement C f u k) (contract S) hw).symm

/-- A local geometric assertion only. No divisibility of the mesh by two,
partition functions, spectral bounds, or quadrature limits occur here. -/
def Cut : Prop :=
  ∀ w : Future C.book timeAxis, ∃ T : Patterns C w,
    ∀ᶠ u in orderedTail, ∀ k : ℕ, ∃ (W : ℕ) (S : Slab (measurement C f u k).State),
      4*W+2 < 2*halfPeriod C f u.2.1 ∧
      (numerator C f T.copies (Word.tokens T.four) u k).re =
        (joinFour (measurement C f u k).Q S (2*halfPeriod C f u.2.1-4*W)).re ∧
      ∀ n, n ≤ 2 →
        (numerator C f (T.pairs n) (Word.tokens (pairWord w n)) u k).re =
          (joinTwo (measurement C f u k).Q S n (2*halfPeriod C f u.2.1-2*W-n)).re

theorem glue_of_cut (hc : Cut C f) : Glue C f R := by
  intro w
  obtain ⟨T,hT⟩ := hc w
  refine ⟨T,?_⟩
  filter_upwards [hT] with u hu
  intro k
  obtain ⟨W,S,hW,h₄,h₂⟩ := hu k
  refine ⟨comparisons C f u k, insert C f u k W S, comparison_cubes C f R u k, ?_, ?_⟩
  · rw [insert_four C f u k W S (by omega), smoothed_eq, h₄]
  · intro n hn
    rw [insert_pair C f u k W S n (by omega), smoothed_eq, h₂ n hn]

theorem cut_gap {T : YM.Table C.book} (F : Spec.Final C f T) (hs : G.Simple)
    (B : Row) (hc : Cut C f) (h : Starts C f R B) :
    0 < mass B R.val ∧ Gapped F.action (mass B R.val) ∧ Excited F.action (mass B R.val) :=
  atomic_gap C f R F hs B (glue_of_cut C f R hc) h

end UnifiedTheory.Clay.YangMills.WilsonBox
end
