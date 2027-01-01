import WilsonTick

/-!
The Wilson plaquette energy on four specified positive shifts of a
finite vertex set. Relabeling the vertices and axes preserves the
integral for every quadrature. On the native torus this is the same
energy used by the upstream Wilson law.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators
open YM YM.Lattice MeasureTheory

variable (G : YM.Gauge) (k : ℕ)
variable {X Y : Type} [Fintype X] [Fintype Y]

def gridEnergy (d : Axis → X → X) (U : X × Axis → G.El) : ℝ :=
  ∑ x : X, ∑ q : PlaqAxes,
    G.price (U (x,q.val.1) * U (d q.val.1 x,q.val.2) *
      (U (d q.val.2 x,q.val.1))⁻¹ * (U (x,q.val.2))⁻¹)

def gridZ (d : Axis → X → X) (β : ℝ) : ℝ :=
  ∫ U, Real.exp (-β * gridEnergy G d U) ∂fieldLaw G (X × Axis) k

/-- Reordering the two positive axes of a square inverts its product. -/
theorem gridEnergy_equiv (d : Axis → X → X) (d' : Axis → Y → Y)
    (e : X ≃ Y) (p : Equiv.Perm Axis) (h : ∀ i x, e (d i x) = d' (p i) (e x))
    (U : Y × Axis → G.El) :
    gridEnergy G d (U ∘ e.prodCongr p) = gridEnergy G d' U := by
  unfold gridEnergy
  refine Fintype.sum_equiv e _ _ fun x => ?_
  refine Fintype.sum_equiv (PlaqAxes.transform ⟨p,fun _ => false⟩) _ _ fun q => ?_
  rcases q with ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  change G.price (U (e x,p i) * U (e (d i x),p j) *
      (U (e (d j x),p i))⁻¹ * (U (e x,p j))⁻¹) =
    G.price (U (e x,min (p i) (p j)) * U (d' (min (p i) (p j)) (e x),max (p i) (p j)) *
      (U (d' (max (p i) (p j)) (e x),min (p i) (p j)))⁻¹ * (U (e x,max (p i) (p j)))⁻¹)
  rw [h i x, h j x]
  rcases lt_or_gt_of_ne (p.injective.ne hij.ne) with hij'|hji'
  · rw [min_eq_left hij'.le, max_eq_right hij'.le]
  · rw [min_eq_right hji'.le, max_eq_left hji'.le, ← G.price_inv]
    simp [mul_assoc]

theorem gridZ_equiv (d : Axis → X → X) (d' : Axis → Y → Y) (β : ℝ)
    (e : X ≃ Y) (p : Equiv.Perm Axis) (h : ∀ i x, e (d i x) = d' (p i) (e x)) :
    gridZ G k d β = gridZ G k d' β := by
  unfold gridZ
  rw [fieldLaw_reindex G k (e.prodCongr p) (fun U => Real.exp (-β * gridEnergy G d U))]
  simp_rw [gridEnergy_equiv G d d' e p h]

theorem gridEnergy_native (n : Side) (U : YM.Wilson.Config G n) :
    gridEnergy G (fun i (x : Site n) => x + step i) U = YM.Wilson.energy U := by
  unfold gridEnergy YM.Wilson.energy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
  rcases q with ⟨⟨i,j⟩,hij⟩
  have hs : x + step i + step j - step i = x + step j := by abel
  simp only [faceValue, square, travel, Step.pos_read, Step.neg_read,
    Step.vec_pos, Step.vec_neg, ← sub_eq_add_neg, hs, add_sub_cancel_right, mul_one, mul_assoc]

theorem gridZ_native (n : Side) (β : ℝ) :
    gridZ G k (fun i (x : Site n) => x + step i) β = approxPartition G n β k := by
  unfold gridZ approxPartition YM.Wilson.bare
  simp_rw [gridEnergy_native G n]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
