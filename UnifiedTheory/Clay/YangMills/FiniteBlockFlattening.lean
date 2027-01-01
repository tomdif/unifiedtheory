/- Successive integrations over a finite block and its complement inside a
larger block equal the single normalized integration over the larger block.
The reference-product coordinate change is measure preserving. -/
import UnifiedTheory.Clay.YangMills.WilsonBlockMarginal

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.FiniteBlockFlattening
noncomputable section
open MeasureTheory WilsonBlockMarginal GibbsMarginalTower

variable {I G : Type*} [DecidableEq I] [MeasurableSpace G]

def remaining (S V : Finset I) : Finset {i : I // i ∉ S} :=
  V.subtype (fun i => i ∉ S)

def indexEquiv (S V : Finset I) (hSV : S ⊆ V) :
    ({i : {i : I // i ∉ S} // i ∈ remaining S V} ⊕ {i : I // i ∈ S}) ≃
      {i : I // i ∈ V} where
  toFun z := match z with
    | .inl i => ⟨i.val.val, Finset.mem_subtype.mp i.property⟩
    | .inr i => ⟨i.val, hSV i.property⟩
  invFun i := if h : i.val ∈ S then .inr ⟨i.val,h⟩
    else .inl ⟨⟨i.val,h⟩,Finset.mem_subtype.mpr i.property⟩
  left_inv z := by
    cases z with
    | inl i => simp only [dif_neg i.val.property]
    | inr i => simp only [dif_pos i.property]
  right_inv i := by
    by_cases hi : i.val ∈ S <;> simp only [hi, dite_true, dite_false]

def insideEquiv (S V : Finset I) (hSV : S ⊆ V) :
    Inside (G := G) (remaining S V) × Inside (G := G) S ≃ᵐ Inside (G := G) V :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : ({i : {i : I // i ∉ S} // i ∈ remaining S V} ⊕ {i : I // i ∈ S}) => G)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : {i : I // i ∈ V} => G) (indexEquiv S V hSV))

theorem insideEquiv_left (S V : Finset I) (hSV : S ⊆ V)
    (z : Inside (G := G) (remaining S V) × Inside (G := G) S)
    (i : {i : {i : I // i ∉ S} // i ∈ remaining S V}) :
    insideEquiv S V hSV z ⟨i.val.val, Finset.mem_subtype.mp i.property⟩ = z.1 i := by
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {i : I // i ∈ V} => G) (indexEquiv S V hSV)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm z) (.inl i)

theorem insideEquiv_right (S V : Finset I) (hSV : S ⊆ V)
    (z : Inside (G := G) (remaining S V) × Inside (G := G) S) (i : {i : I // i ∈ S}) :
    insideEquiv S V hSV z ⟨i.val, hSV i.property⟩ = z.2 i := by
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {i : I // i ∈ V} => G) (indexEquiv S V hSV)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm z) (.inr i)

theorem insideEquiv_preserving (μ : Measure G) [SigmaFinite μ]
    (S V : Finset I) (hSV : S ⊆ V) :
    MeasurePreserving (insideEquiv (G := G) S V hSV)
      ((insideMeasure (remaining S V) μ).prod (insideMeasure S μ)) (insideMeasure V μ) :=
  (measurePreserving_piCongrLeft (fun _ : {i : I // i ∈ V} => μ) (indexEquiv S V hSV)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => μ))

/-- Evaluation identity for the full configuration, including the fixed exterior. -/
theorem assemble_flatten (S V : Finset I) (hSV : S ⊆ V) (U : I → G)
    (z : Inside (G := G) (remaining S V) × Inside (G := G) S) :
    assemble V ((fun e => U e.val), insideEquiv S V hSV z) =
      assembleTwo S (remaining S V) (((fun e => U e.val.val),z.1),z.2) := by
  funext i
  rw [assembleTwo_apply]
  by_cases hiS : i ∈ S
  · rw [assemble_inside V _ i (hSV hiS), assemble_inside S _ i hiS]
    exact insideEquiv_right S V hSV z ⟨i,hiS⟩
  · rw [assemble_outside S _ i hiS]
    dsimp only [Prod.fst, Prod.snd]
    by_cases hiV : i ∈ V
    · rw [assemble_inside V _ i hiV,
        assemble_inside (remaining S V) _ ⟨i,hiS⟩ (Finset.mem_subtype.mpr hiV)]
      exact insideEquiv_left S V hSV z ⟨⟨i,hiS⟩,Finset.mem_subtype.mpr hiV⟩
    · rw [assemble_outside V _ i hiV,
        assemble_outside (remaining S V) _ ⟨i,hiS⟩ (fun h => hiV (Finset.mem_subtype.mp h))]

theorem outside_projection (S : Finset I) (U : I → G) :
    ((assemble S).symm U).1 = fun i => U i.val := by
  funext i
  have h := congrArg (fun W => W i.val) ((assemble S).apply_symm_apply U)
  simpa only [assemble_outside S _ i.val i.property] using h.symm

variable [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

/-- The complete normalized tower identity at an arbitrary exterior configuration. -/
theorem response_flatten (μ : Measure G) [IsProbabilityMeasure μ]
    (S V : Finset I) (hSV : S ⊆ V) (A F : (I → G) → ℝ)
    (hA : Continuous A) (hF : Continuous F) (U : I → G) :
    response (insideMeasure (remaining S V) μ)
      ((effectiveAction (insideMeasure S μ) (A ∘ assemble S)) ∘ assemble (remaining S V))
      ((response (insideMeasure S μ) (A ∘ assemble S) (F ∘ assemble S)) ∘
        assemble (remaining S V)) (fun e => U e.val.val) =
      response (insideMeasure V μ) (A ∘ assemble V) (F ∘ assemble V) (fun e => U e.val) := by
  let A' := A ∘ assembleTwo (G := G) S (remaining S V)
  let F' := F ∘ assembleTwo (G := G) S (remaining S V)
  have hA' : Continuous A' := hA.comp (assembleTwo_continuous S (remaining S V))
  have hF' : Continuous F' := hF.comp (assembleTwo_continuous S (remaining S V))
  have ht := response_tower (insideMeasure (remaining S V) μ) (insideMeasure S μ)
    A' F' hA' hF' (fun e => U e.val.val)
  change response _ (effectiveAction _ A') (response _ A' F') _ = _
  rw [ht]
  have hn := (insideEquiv_preserving μ S V hSV).integral_comp'
    (fun v => Real.exp (-A (assemble V ((fun e => U e.val),v))) *
      F (assemble V ((fun e => U e.val),v)))
  have hd := (insideEquiv_preserving μ S V hSV).integral_comp'
    (fun v => Real.exp (-A (assemble V ((fun e => U e.val),v))))
  simp only [assemble_flatten] at hn hd
  exact congrArg₂ (fun a b : ℝ => a/b) hn hd

end
end UnifiedTheory.Clay.YangMills.FiniteBlockFlattening
