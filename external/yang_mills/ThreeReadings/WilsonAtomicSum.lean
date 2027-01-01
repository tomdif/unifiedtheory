import WilsonQuadrature

/-!
The exact finite alphabet of the rounded link law. Only atoms of strictly
positive mass are kept. One inversion permutation works in every product.
The integral identity uses the actual singleton masses of the product
measure and does not require regularity of the integrand.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open YM YM.Lattice MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical

variable (G : YM.Gauge) (k : ℕ)

def atomSupport : Set G.El := {a | atoms G k {a} ≠ 0}

theorem atomSupport_finite : (atomSupport G k).Finite := by
  obtain ⟨s, hs, hz⟩ := atoms_finite G k
  apply hs.subset
  intro a ha
  by_contra hn
  exact ha (measure_mono_null (singleton_subset_iff.mpr hn) hz)

theorem ae_atomSupport : ∀ᵐ a ∂atoms G k, a ∈ atomSupport G k := by
  obtain ⟨s, hs, hz⟩ := atoms_finite G k
  let t := s \ atomSupport G k
  have ht : t.Finite := hs.subset sdiff_subset
  have h0 : atoms G k (⋃ a ∈ t, ({a} : Set G.El)) = 0 := by
    apply (measure_biUnion_null_iff ht.countable).mpr
    exact fun a ha => not_ne_iff.mp ha.2
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_union_null hz h0)
  intro a ha
  by_cases h : a ∈ s
  · exact Or.inr (mem_iUnion₂.mpr ⟨a, ⟨h, ha⟩, rfl⟩)
  · exact Or.inl h

def Letter := ↥(atomSupport G k)

instance letterFintype : Fintype (Letter G k) := (atomSupport_finite G k).fintype

instance letterNonempty : Nonempty (Letter G k) := by
  obtain ⟨a,ha⟩ := (ae_atomSupport G k).exists
  exact ⟨⟨a,ha⟩⟩

def letterValue (a : Letter G k) : G.El := a.val

def letterWeight (a : Letter G k) : ℝ := (atoms G k).real {letterValue G k a}

theorem letterValue_injective : Function.Injective (letterValue G k) :=
  fun _ _ h => Subtype.ext h

theorem letterWeight_pos (a : Letter G k) : 0 < letterWeight G k a :=
  ENNReal.toReal_pos a.property (measure_ne_top _ _)

theorem atoms_inv_singleton (a : G.El) :
    atoms G k {a⁻¹} = atoms G k {a} := by
  have h : Inv.inv ⁻¹' ({a} : Set G.El) = {a⁻¹} := by
    ext b
    exact inv_eq_iff_eq_inv
  rw [← h, ← Measure.map_apply measurable_inv (measurableSet_singleton a), inversion]

def invertAtom (a : Letter G k) : Letter G k :=
  ⟨a.val⁻¹, show atoms G k {a.val⁻¹} ≠ 0 from
    (atoms_inv_singleton G k a.val).symm ▸ (show atoms G k {a.val} ≠ 0 from a.property)⟩

theorem invertAtom_twice (a : Letter G k) :
    invertAtom G k (invertAtom G k a) = a := Subtype.ext (inv_inv a.val)

def inverseLetter : Equiv.Perm (Letter G k) :=
  ⟨invertAtom G k, invertAtom G k, invertAtom_twice G k, invertAtom_twice G k⟩

theorem inverseLetter_twice (a : Letter G k) :
    inverseLetter G k (inverseLetter G k a) = a := invertAtom_twice G k a

@[simp]
theorem letterValue_inverse (a : Letter G k) :
    letterValue G k (inverseLetter G k a) = (letterValue G k a)⁻¹ := rfl

@[simp]
theorem letterWeight_inverse (a : Letter G k) :
    letterWeight G k (inverseLetter G k a) = letterWeight G k a := by
  simp only [letterWeight, measureReal_def, letterValue_inverse, atoms_inv_singleton]

variable {ι : Type}

def fieldValue (x : ι → Letter G k) : ι → G.El := fun i => letterValue G k (x i)

theorem fieldValue_injective : Function.Injective (fieldValue G k (ι := ι)) := by
  intro x y h
  exact funext fun i => letterValue_injective G k (congrFun h i)

def inverseField : Equiv.Perm (ι → Letter G k) :=
  (Equiv.refl ι).arrowCongr (inverseLetter G k)

@[simp]
theorem fieldValue_inverse (x : ι → Letter G k) (i : ι) :
    fieldValue G k (inverseField G k x) i = (fieldValue G k x i)⁻¹ := rfl

variable [Fintype ι]

def fieldWeight (x : ι → Letter G k) : ℝ := ∏ i, letterWeight G k (x i)

theorem fieldWeight_pos (x : ι → Letter G k) : 0 < fieldWeight G k x :=
  Finset.prod_pos fun _ _ => letterWeight_pos G k _

@[simp]
theorem fieldWeight_inverse (x : ι → Letter G k) :
    fieldWeight G k (inverseField G k x) = fieldWeight G k x :=
  Finset.prod_congr rfl fun i _ => letterWeight_inverse G k (x i)

theorem fieldLaw_singleton (x : ι → Letter G k) :
    (fieldLaw G ι k).real {fieldValue G k x} = fieldWeight G k x := by
  have h := Measure.pi_singleton (fun _ : ι => atoms G k) (fieldValue G k x)
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_prod _ _)

theorem fieldLaw_covered :
    ∀ᵐ y ∂fieldLaw G ι k, y ∈ ⋃ x : ι → Letter G k, {fieldValue G k x} := by
  have ha : ∀ᵐ y ∂fieldLaw G ι k, ∀ i, y i ∈ atomSupport G k :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : ι => atoms G k) i).quasiMeasurePreserving.ae
        (ae_atomSupport G k)
  filter_upwards [ha] with y hy
  exact mem_iUnion.mpr ⟨fun i => ⟨y i, hy i⟩, rfl⟩

theorem integral_fieldLaw [DecidableEq ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : (ι → G.El) → E) :
    (∫ y, F y ∂fieldLaw G ι k) =
      ∑ x : ι → Letter G k, fieldWeight G k x • F (fieldValue G k x) := by
  letI : IsProbabilityMeasure (fieldLaw G ι k) := by unfold fieldLaw; infer_instance
  have h := integral_iUnion_fintype (μ := fieldLaw G ι k) (f := F)
    (s := fun x : ι → Letter G k => {fieldValue G k x})
    (fun _ => measurableSet_singleton _)
    (fun _ _ hne => disjoint_singleton.mpr ((fieldValue_injective G k).ne hne))
    (fun _ => integrableOn_singleton)
  rw [Measure.restrict_eq_self_of_ae_mem (fieldLaw_covered G k)] at h
  simpa only [integral_singleton, fieldLaw_singleton] using h

theorem fieldWeight_sum (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ x : ι → Letter G k, fieldWeight G k x) = 1 := by
  letI : IsProbabilityMeasure (fieldLaw G ι k) := by unfold fieldLaw; infer_instance
  simpa using (integral_fieldLaw G k (fun _ : ι → G.El => (1 : ℝ))).symm

theorem letterWeight_sum : (∑ a : Letter G k, letterWeight G k a) = 1 := by
  let e : (Unit → Letter G k) ≃ Letter G k :=
    ⟨fun x => x (), fun a _ => a, fun _ => rfl, fun _ => rfl⟩
  refine (Fintype.sum_equiv e (fieldWeight G k) (letterWeight G k) ?_).symm.trans
    (fieldWeight_sum G k Unit)
  intro x
  simp [fieldWeight, e]

section Relabel

variable {α γ : Type}

/-- Transport a link assignment through a coordinate bijection, reversing
precisely the orientations selected on the original coordinates. -/
def signedRelabel (e : α ≃ γ) (flip : α → Bool) :
    (α → Letter G k) ≃ (γ → Letter G k) :=
  (Equiv.piCongrRight (fun i => if flip i then inverseLetter G k
    else Equiv.refl (Letter G k))).trans (e.arrowCongr (Equiv.refl (Letter G k)))

theorem signedRelabel_apply (e : α ≃ γ) (flip : α → Bool) (x : α → Letter G k) (i : α) :
    signedRelabel G k e flip x (e i) =
      if flip i then inverseLetter G k (x i) else x i := by
  change (if flip (e.symm (e i)) then inverseLetter G k else Equiv.refl (Letter G k))
    (x (e.symm (e i))) = _
  rw [e.symm_apply_apply]
  split <;> rfl

theorem fieldValue_signedRelabel (e : α ≃ γ) (flip : α → Bool) (x : α → Letter G k) (i : α) :
    fieldValue G k (signedRelabel G k e flip x) (e i) =
      if flip i then (fieldValue G k x i)⁻¹ else fieldValue G k x i := by
  unfold fieldValue
  rw [signedRelabel_apply]
  split <;> rfl

theorem fieldWeight_signedRelabel [Fintype α] [Fintype γ] (e : α ≃ γ) (flip : α → Bool)
    (x : α → Letter G k) :
    fieldWeight G k (signedRelabel G k e flip x) = fieldWeight G k x := by
  symm
  apply Fintype.prod_equiv e
  intro i
  rw [signedRelabel_apply]
  split
  · exact (letterWeight_inverse G k _).symm
  · rfl

end Relabel

theorem approxPartition_sum (n : Side) (β : ℝ) :
    approxPartition G n β k =
      ∑ x : Edge (Site n) → Letter G k,
        fieldWeight G k x * YM.Wilson.bare β (fieldValue G k x) := by
  exact integral_fieldLaw G k (ι := Edge (Site n)) (YM.Wilson.bare β)

theorem approxPartition_pos (n : Side) (β : ℝ) : 0 < approxPartition G n β k := by
  rw [approxPartition_sum]
  exact Finset.sum_pos (fun x _ => mul_pos (fieldWeight_pos G k x)
    (YM.Wilson.bare_pos β _)) Finset.univ_nonempty

theorem approxMoment_sum {n : Side} (β : ℝ) (F : YM.Wilson.Config G n → ℂ) :
    approxMoment G β F k = (approxPartition G n β k : ℂ)⁻¹ *
      ∑ x : Edge (Site n) → Letter G k,
        ((fieldWeight G k x * YM.Wilson.bare β (fieldValue G k x) : ℝ) : ℂ) *
          F (fieldValue G k x) := by
  unfold approxMoment
  rw [integral_fieldLaw]
  simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
