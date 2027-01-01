import WilsonSlices
import WilsonSmearSum

/-!
Native time is the last coordinate. Each term of the finite smeared
moment is represented on the actual cyclic sequence of spatial slices.
The letter observable is evaluated after all fields are reassembled.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice YM.Extraction MeasureTheory

abbrev NativeState (G : YM.Gauge) (k : ℕ) (n : Side) :=
  TripleSite n n n × Fin 3 → Letter G k

abbrev NativeBond (G : YM.Gauge) (k : ℕ) (n : Side) :=
  TripleSite n n n → Letter G k

def nativeIndex (n : Side) := (nativeTimeSites n).prodCongr turnAxes

variable (G : YM.Gauge) (k : ℕ) (n : Side) (β : ℝ)

theorem native_energy_split
    (U : (Fin n.val × TripleSite n n n) × Axis → G.El) :
    YM.Wilson.energy (G := G) (n := n) (U ∘ (nativeIndex n).symm) =
      gridEnergy G (rectShift n n n n) U := by
  rw [← gridEnergy_native,
    ← gridEnergy_equiv G (rectShift n n n n) (fun i (x : Site n) => x + step i)
      (nativeTimeSites n) turnAxes (rect_time_last n)]
  unfold nativeIndex
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

def nativeWeight (X : Fin n.val → NativeState G k n) (g : Fin n.val → NativeBond G k n) :=
  let d := spaceShift n n n
  ∏ i, tickAtom G k Prod.fst (incident d) β (spatialEnergy G k d) (X i) (X (i+1)) (g i)

def nativeConfig (X : Fin n.val → NativeState G k n) (g : Fin n.val → NativeBond G k n) :
    YM.Wilson.Config G n := sliceField G k X g ∘ (nativeIndex n).symm

def nativeNumerator (A : YM.Wilson.Config G n → ℂ) :=
  ∑ X : Fin n.val → NativeState G k n, ∑ g : Fin n.val → NativeBond G k n,
    (nativeWeight G k n β X g : ℂ) * A (nativeConfig G k n X g)

theorem native_moment (A : YM.Wilson.Config G n → ℂ) :
    approxMoment G β A k = nativeNumerator G k n β A / (approxPartition G n β k : ℂ) := by
  rw [approxMoment, div_eq_inv_mul, fieldLaw_reindex G k (nativeIndex n).symm]
  simp only [YM.Wilson.bare, native_energy_split]
  exact congrArg (_ * ·) (slice_marked G k (spaceShift n n n)
    (Equiv.addRight (1 : Fin n.val)) β (fun U => A (U ∘ (nativeIndex n).symm)))

theorem native_reading {H : YM.Gauge} (C : Family H) (N p : ℕ)
    {l : ℕ} (v : Fin l → C.book.Token) (t : Test l) :
    (finiteSmear C N p v t k).re =
      (nativeNumerator H k (C.side N p) (C.beta N p) (smearObservable C N p v t)).re /
        approxPartition H (C.side N p) (C.beta N p) k := by
  rw [finiteSmear_moment, native_moment, Complex.div_ofReal_re]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
