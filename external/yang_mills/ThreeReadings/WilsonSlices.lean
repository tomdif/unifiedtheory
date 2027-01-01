import WilsonRectangle
import WilsonCircuit
import WilsonGrid

/-!
Split the positive links into spatial edges and temporal bonds. The three
spatial and three temporal plaquettes each occur once. Time is axis zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice MeasureTheory

abbrev SliceAxes := {q : Fin 3 × Fin 3 // q.1 < q.2}

def classifyFace : SliceAxes ⊕ Fin 3 ≃ PlaqAxes :=
  Equiv.ofBijective (Sum.elim
    (fun q => ⟨(q.val.1.succ, q.val.2.succ), Fin.succ_lt_succ_iff.mpr q.property⟩)
    (fun j => ⟨(0, j.succ), Fin.succ_pos _⟩)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨by decide, by decide⟩)

variable {I S : Type}

def sliceIndex : ((I × S) × Axis) ≃ I × ((S × Fin 3) ⊕ S) where
  toFun x := (x.1.1, Fin.cases (.inr x.1.2) (fun j => .inl (x.1.2, j)) x.2)
  invFun r := Sum.elim (fun e => ((r.1, e.1), e.2.succ)) (fun s => ((r.1,s),0)) r.2
  left_inv x := by
    rcases x with ⟨⟨i,s⟩,a⟩
    induction a using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv r := by
    rcases r with ⟨i,⟨s,j⟩|s⟩ <;> rfl

def incident (d : Fin 3 → S → S) (e : S × Fin 3) : S := d e.2 e.1

variable (G : YM.Gauge) (k : ℕ)

theorem turn_face (x y a b : G.El) :
    G.price (a * y * b⁻¹ * x⁻¹) = G.price (x * b * y⁻¹ * a⁻¹) := by
  rw [← G.price_inv (x * b * y⁻¹ * a⁻¹)]
  simp [mul_assoc]

variable [Fintype S] (d : Fin 3 → S → S)

def spatialEnergy (X : S × Fin 3 → Letter G k) : ℝ :=
  let U := fieldValue G k X
  ∑ s, ∑ q : SliceAxes, G.price
    (U (s,q.val.1) * U (d q.val.1 s,q.val.2) *
      (U (d q.val.2 s,q.val.1))⁻¹ * (U (s,q.val.2))⁻¹)

def sliceField (X : I → S × Fin 3 → Letter G k) (g : I → S → Letter G k) :=
  fieldValue G k ((ringLetters G k).symm (X,g)) ∘ sliceIndex

omit [Fintype S] in
theorem slice_temporal (X : I → S × Fin 3 → Letter G k) (g : I → S → Letter G k)
    (i : I) (s : S) :
    sliceField G k X g ((i,s),0) = fieldValue G k (g i) s := rfl

omit [Fintype S] in
theorem slice_spatial (X : I → S × Fin 3 → Letter G k) (g : I → S → Letter G k)
    (i : I) (s : S) (a : Fin 3) :
    sliceField G k X g ((i,s),a.succ) = fieldValue G k (X i) (s,a) := rfl

theorem classify_space (q : SliceAxes) :
    (classifyFace (.inl q)).val = (q.val.1.succ,q.val.2.succ) := rfl

theorem classify_time (j : Fin 3) :
    (classifyFace (.inr j)).val = (0,j.succ) := rfl

variable [Fintype I]

theorem slice_energy (σ : I → I) (X : I → S × Fin 3 → Letter G k) (g : I → S → Letter G k) :
    gridEnergy G (stackedShift σ d) (sliceField G k X g) =
      ∑ i, (spatialEnergy G k d (X i) +
        timeCost G k Prod.fst (incident d) (X i) (X (σ i)) (g i)) := by
  rw [gridEnergy, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spatialEnergy, timeCost, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← classifyFace.sum_comp, Fintype.sum_sum_type]
  simp only [classify_space, classify_time, stackedShift_zero, stackedShift_succ, slice_temporal,
    slice_spatial, incident]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => turn_face G _ _ _ _)

variable [DecidableEq S] [DecidableEq I]

def sliceTick (β : ℝ) :=
  tick G k Prod.fst (incident d) β (spatialEnergy G k d)

theorem slice_partition (σ : Equiv.Perm I) (β : ℝ) :
    gridZ G k (stackedShift σ d) β =
      (∑ X : I → S × Fin 3 → Letter G k, ∏ i, sliceTick G k d β (X i) (X (σ i)) : ℂ).re := by
  rw [gridZ, fieldLaw_reindex G k sliceIndex]
  have h := tick_integral_real G k Prod.fst (incident d) β (spatialEnergy G k d) σ
    (fun U => gridEnergy G (stackedShift σ d) (U ∘ sliceIndex)) (slice_energy G k d σ)
  simp only [sliceTick, tick_apply, ← Complex.ofReal_prod, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact h

theorem slice_marked (σ : Equiv.Perm I) (β : ℝ)
    (B : ((I × S) × Axis → G.El) → ℂ) :
    (∫ U, (Real.exp (-β * gridEnergy G (stackedShift σ d) U) : ℂ) * B U
      ∂fieldLaw G ((I × S) × Axis) k) =
    ∑ X : I → S × Fin 3 → Letter G k, ∑ g : I → S → Letter G k,
      ((∏ i, tickAtom G k Prod.fst (incident d) β (spatialEnergy G k d)
        (X i) (X (σ i)) (g i) : ℝ) : ℂ) * B (sliceField G k X g) := by
  rw [fieldLaw_reindex G k sliceIndex]
  exact tick_integral G k Prod.fst (incident d) β (spatialEnergy G k d) σ
    (fun U => gridEnergy G (stackedShift σ d) (U ∘ sliceIndex))
    (fun U => B (U ∘ sliceIndex)) (slice_energy G k d σ)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
