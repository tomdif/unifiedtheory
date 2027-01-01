/-
The SU(2) (more generally: any compact group with a unitary representation) Wilson partition
function on `t × a × b × c` tori is an `IsoTorus`: axis exchange and the trace formula are theorems.
-/
import UnifiedTheory.Audit.WilsonOneBoxGap
import UnifiedTheory.Audit.WilsonOneBoxSlices
import UnifiedTheory.Audit.WilsonOneBoxTrace
import UnifiedTheory.Clay.YangMills.WilsonSlabPositivity
import UnifiedTheory.Clay.YangMills.WilsonEnergyDensity

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.WilsonCrossingKernel
open UnifiedTheory.Clay.YangMills.PositiveKernelForm
open UnifiedTheory.Clay.YangMills.KernelHilbertCompletion
open UnifiedTheory.Clay.YangMills.CountableCorrelationCompactness
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d]

section measure
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : G →* Matrix.unitaryGroup d ℂ) (hρ : Continuous (chi ρ)) (β : ℝ)
section slicing
variable {Sl : Type} [Fintype Sl] (sstep : Fin 3 → Sl → Sl)

/-! ### Positivity: a Hilbert feature for the kernel -/

/-- The kinetic exponential as a positive kernel. -/
def kinPK {E : Type} [Fintype E] (hβ : 0 ≤ β) : PositiveKernel (E → G) where
  value uv := (Real.exp (β * kin ρ uv.1 uv.2) : ℂ)
  positive N u z := by
    have hk : ∀ a b : E → G, kin ρ a b = featureKernel
        (fun (v : E → G) (p : E × ((d × d) ⊕ (d × d))) =>
          matrixFeatures (ρ (v p.1) : Matrix d d ℂ) p.2) a b := by
      intro a b
      unfold featureKernel kin
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      change _ = featureKernel matrixFeatures (ρ (a e) : Matrix d d ℂ) (ρ (b e) : Matrix d d ℂ)
      simpa only [chi, unitaryCharacter, map_mul, map_inv, Matrix.UnitaryGroup.mul_val,
        Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose] using
        (real_trace_eq_featureKernel (ρ (a e) : Matrix d d ℂ) (ρ (b e) : Matrix d d ℂ))
    have hp := exp_feature_complex_nonneg (fun i => (fun p : E × ((d × d) ⊕ (d × d)) =>
          matrixFeatures (ρ (u i p.1) : Matrix d d ℂ) p.2)) z β hβ
    simp only [hk]
    simpa only [gramValue, complexQuadratic, mul_right_comm] using And.intro hp.2 hp.1

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma kin_gauge (h k : Sl → G) (u v : Sl × Fin 3 → G) :
    kin ρ (gs sstep h u) (gs sstep k v) = kin ρ u (gs sstep (h⁻¹ * k) v) := by
  unfold kin
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← chi_conj ρ (h (sstep p.2 p.1))⁻¹]
  congr 1
  simp only [gs, Pi.mul_apply, Pi.inv_apply]
  group

variable (hβ : 0 ≤ β)

/-- Haar-averaged canonical feature. -/
def avg (u : Sl × Fin 3 → G) : Hilbert (kinPK (E := Sl × Fin 3) ρ β hβ) :=
  ∫ h : Sl → G, canonical (kinPK ρ β hβ) (gs sstep h u) ∂(Measure.pi fun _ => compactHaar G)

include hρ in
omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma canonical_cont : Continuous (canonical (kinPK (E := Sl × Fin 3) ρ β hβ)) := by
  apply WilsonSlabPositivity.continuous_canonical
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (kin_continuous ρ hρ)))

include hρ in
lemma avg_continuous : Continuous (avg ρ β sstep hβ) := by
  have he : Continuous (fun p : (Sl × Fin 3 → G) × (Sl → G) =>
      canonical (kinPK ρ β hβ) (gs sstep p.2 p.1)) :=
    (canonical_cont ρ hρ β hβ).comp ((gs_continuous sstep).comp continuous_swap)
  haveI : SecondCountableTopologyEither (Sl → G) (Hilbert (kinPK (E := Sl × Fin 3) ρ β hβ)) :=
    secondCountableTopologyEither_of_left _ _
  simpa only [Measure.restrict_univ, avg] using
    (continuous_parametric_integral_of_continuous
      (μ := (Measure.pi fun _ : Sl => compactHaar G)) he isCompact_univ)

include hρ in
lemma avg_inner (u v : Sl × Fin 3 → G) :
    inner ℂ (avg ρ β sstep hβ u) (avg ρ β sstep hβ v) =
      ((∫ h : Sl → G, Real.exp (β * kin ρ u (gs sstep h v))
        ∂(Measure.pi fun _ => compactHaar G) : ℝ) : ℂ) := by
  have hint : ∀ w, Integrable (fun h : Sl → G => canonical (kinPK ρ β hβ) (gs sstep h w))
      (Measure.pi fun _ => compactHaar G) := fun w =>
    ((canonical_cont ρ hρ β hβ).comp ((gs_continuous sstep).comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold avg
  rw [← CompactKernelOperatorPositivity.integral_inner_left _ (hint u)]
  have he : ∀ h : Sl → G, inner ℂ (canonical (kinPK ρ β hβ) (gs sstep h u))
      (∫ k : Sl → G, canonical (kinPK ρ β hβ) (gs sstep k v) ∂(Measure.pi fun _ => compactHaar G))
      = ((∫ h : Sl → G, Real.exp (β * kin ρ u (gs sstep h v))
        ∂(Measure.pi fun _ => compactHaar G) : ℝ) : ℂ) := by
    intro h
    rw [← integral_inner (hint v), ← integral_complex_ofReal]
    simp only [canonical_inner, kinPK, kin_gauge]
    exact integral_mul_left_eq_self
      (fun k : Sl → G => ((Real.exp (β * kin ρ u (gs sstep k v)) : ℝ) : ℂ)) h⁻¹
  simp only [he, integral_const, probReal_univ, one_smul]

/-- Feature of the full kernel. -/
def feat (u : Sl × Fin 3 → G) : Hilbert (kinPK (E := Sl × Fin 3) ρ β hβ) :=
  ((Real.exp (β / 2 * pot ρ sstep u) : ℝ) : ℂ) • avg ρ β sstep hβ u

include hρ in
lemma feat_continuous : Continuous (feat ρ β sstep hβ) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (pot_continuous ρ hρ sstep)))).smul (avg_continuous ρ hρ β sstep hβ)

include hρ in
lemma feat_inner (u v : Sl × Fin 3 → G) :
    inner ℂ (feat ρ β sstep hβ u) (feat ρ β sstep hβ v) = (kern ρ β sstep u v : ℂ) := by
  unfold feat kern
  rw [inner_smul_left (𝕜 := ℂ) (avg ρ β sstep hβ u)
    (((Real.exp (β / 2 * pot ρ sstep v) : ℝ) : ℂ) • avg ρ β sstep hβ v)
    ((Real.exp (β / 2 * pot ρ sstep u) : ℝ) : ℂ),
    inner_smul_right (𝕜 := ℂ) (avg ρ β sstep hβ u) (avg ρ β sstep hβ v)
    ((Real.exp (β / 2 * pot ρ sstep v) : ℝ) : ℂ),
    avg_inner ρ hρ β sstep hβ, Complex.conj_ofReal]
  push_cast; ring

include hρ in
lemma kern_continuous :
    Continuous (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) => kern ρ β sstep p.1 p.2) := by
  have h2 : Continuous (fun q : ((Sl × Fin 3 → G) × (Sl × Fin 3 → G)) × (Sl → G) =>
      kin ρ q.1.1 (gs sstep q.2 q.1.2)) := by
    unfold kin gs
    exact continuous_finset_sum _ fun e _ => hρ.comp (by fun_prop)
  have h3 : Continuous (fun q : ((Sl × Fin 3 → G) × (Sl × Fin 3 → G)) × (Sl → G) =>
      Real.exp (β * kin ρ q.1.1 (gs sstep q.2 q.1.2))) := by fun_prop
  have hi : Continuous (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) =>
      ∫ h : Sl → G, Real.exp (β * kin ρ p.1 (gs sstep h p.2))
        ∂(Measure.pi fun _ => compactHaar G)) := by
    have := continuous_parametric_integral_of_continuous
      (μ := (Measure.pi fun _ : Sl => compactHaar G))
      (f := fun (p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G)) (h : Sl → G) =>
        Real.exp (β * kin ρ p.1 (gs sstep h p.2))) h3 isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have hw : Continuous (fun u : Sl × Fin 3 → G => Real.exp (β / 2 * pot ρ sstep u)) :=
    Real.continuous_exp.comp (continuous_const.mul (pot_continuous ρ hρ sstep))
  have hw1 : Continuous (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) =>
      Real.exp (β / 2 * pot ρ sstep p.1)) := hw.comp continuous_fst
  have hw2 : Continuous (fun p : (Sl × Fin 3 → G) × (Sl × Fin 3 → G) =>
      Real.exp (β / 2 * pot ρ sstep p.2)) := hw.comp continuous_snd
  exact (hw1.mul hw2).mul hi

/-- The kernel as a continuous map. -/
def kernC : C((Sl × Fin 3 → G) × (Sl × Fin 3 → G), ℝ) :=
  ⟨fun p => kern ρ β sstep p.1 p.2, kern_continuous ρ hρ β sstep⟩

/-- Product Haar measure on the links of a slice. -/
abbrev sliceMeasure (Sl : Type) [Fintype Sl] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] : Measure (Sl × Fin 3 → G) := Measure.pi fun _ => compactHaar G

/-- **The Wilson transfer operator** on complex `L²` of a spatial slice. -/
def transfer : Lp ℂ 2 (sliceMeasure Sl G) →L[ℂ] Lp ℂ 2 (sliceMeasure Sl G) :=
  CompactKernelOperator.operator (sliceMeasure Sl G) (kernC ρ hρ β sstep)

include hβ in
lemma transfer_positive : (transfer ρ hρ β sstep).IsPositive :=
  CompactKernelOperatorPositivity.operator_positive _ _ (feat ρ β sstep hβ)
    (feat_continuous ρ hρ β sstep hβ) (feat_inner ρ hρ β sstep hβ)

lemma transfer_compact : IsCompactOperator (transfer ρ hρ β sstep) :=
  CompactKernelOperator.operator_compact _ _

/-- A chosen eigenbasis. -/
structure EigenData {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) where
  ι : Type
  b : HilbertBasis ι ℂ H
  lam : ι → ℝ
  nonneg : ∀ i, 0 ≤ lam i
  eig : ∀ i, T (b i) = (lam i : ℂ) • b i

def eigenData : EigenData (transfer ρ hρ β sstep) :=
  Classical.choice (by
    obtain ⟨ι, b, lam, h1, h2⟩ := exists_eigenbasis _ (transfer_positive ρ hρ β sstep hβ)
      (transfer_compact ρ hρ β sstep)
    exact ⟨⟨ι, b, lam, h1, h2⟩⟩)

/-- Trace formula for the Wilson torus. -/
lemma wilson_trace (n : ℕ) :
    HasSum (fun i => (eigenData ρ hρ β sstep hβ).lam i ^ (n+3))
      (partition ρ β (tstep sstep (n+2))) := by
  rw [partition_slices ρ hρ β sstep (n+2)]
  exact trace_formula (μ := sliceMeasure Sl G) (K := kernC ρ hρ β sstep)
    (CompactKernelOperatorPositivity.gram_symm _ (feat ρ β sstep hβ)
      (feat_inner ρ hρ β sstep hβ)) _ _
    (eigenData ρ hρ β sstep hβ).nonneg (eigenData ρ hρ β sstep hβ).eig
    (transfer_positive ρ hρ β sstep hβ).isSymmetric n

end slicing

/-! ### The four-torus -/

/-- Spatial sites of an `(a+1) × (b+1) × (c+1)` torus. -/
abbrev Sp (a b c : ℕ) := Fin (a+1) × Fin (b+1) × Fin (c+1)

/-- Periodic unit steps. -/
def boxStep (a b c : ℕ) : Fin 3 → Sp a b c → Sp a b c :=
  ![fun s => (s.1 + 1, s.2.1, s.2.2), fun s => (s.1, s.2.1 + 1, s.2.2),
    fun s => (s.1, s.2.1, s.2.2 + 1)]

/-- Wilson partition function on the periodic `t × a × b × c` lattice (sides at least one). -/
def torusZ (t a b c : ℕ) : ℝ := partition ρ β (tstep (boxStep (a-1) (b-1) (c-1)) (t-1))

include hρ in
lemma torusZ_swap_time (t a b c : ℕ) : torusZ ρ β t a b c = torusZ ρ β a t b c := by
  refine partition_relabel ρ hρ β _ _
    ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
    (Equiv.swap 0 1) ?_
  intro m x; fin_cases m <;> rfl

include hρ in
lemma torusZ_swap_ab (t a b c : ℕ) : torusZ ρ β t a b c = torusZ ρ β t b a c := by
  refine partition_relabel ρ hρ β _ _
    ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2),
      fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 1 2) ?_
  intro m x; fin_cases m <;> rfl

include hρ in
lemma torusZ_swap_bc (t a b c : ℕ) : torusZ ρ β t a b c = torusZ ρ β t a c b := by
  refine partition_relabel ρ hρ β _ _
    ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 2 3) ?_
  intro m x; fin_cases m <;> rfl

/-- **Lattice gauge theory satisfies every input of the finite-size criterion.** -/
def wilsonTorus (hβ : 0 ≤ β) : IsoTorus where
  Z := torusZ ρ β
  idx a b c := (eigenData ρ hρ β (boxStep (a-1) (b-1) (c-1)) hβ).ι
  lam a b c := (eigenData ρ hρ β (boxStep (a-1) (b-1) (c-1)) hβ).lam
  swap_time := torusZ_swap_time ρ hρ β
  swap_ab := torusZ_swap_ab ρ hρ β
  swap_bc := torusZ_swap_bc ρ hρ β
  pos _ _ _ _ _ _ _ _ := partition_pos ρ hρ β _
  lam_nonneg a b c := (eigenData ρ hρ β (boxStep (a-1) (b-1) (c-1)) hβ).nonneg
  trace t a b c ht _ _ _ := by
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 3 := ⟨t - 3, by omega⟩
    exact wilson_trace ρ hρ β _ hβ n

end measure
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.wilsonTorus
