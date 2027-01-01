import PushedIteration

/- Exact restriction of the actual product noise to any finite set of links.
The comparison constant depends on support size, not the ambient volume.
No spatial or continuum limit is asserted. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalLocalKernelNoise
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set
open ExternalWilsonKernelNoise

variable (G : Gauge) {c f : Side} (S : StepData c f)

def productPrior (ι : Type*) [Fintype ι] : Measure (ι → G.El) := Measure.pi (fun _ => G.probHaar)

instance productPrior_probability (ι : Type*) [Fintype ι] : IsProbabilityMeasure (productPrior G ι) := by
  unfold productPrior
  infer_instance

local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasureOnCompacts (productPrior G ι) :=
  ⟨fun {_} _ => measure_lt_top _ _⟩
local instance (ι : Type*) [Fintype ι] : SigmaFinite (productPrior G ι) := IsFiniteMeasure.toSigmaFinite _
local instance (ι : Type*) [Fintype ι] : SFinite (productPrior G ι) := by infer_instance

def productNoise {ι : Type*} [Fintype ι] (β : ℝ) (Q V : ι → G.El) : ℝ :=
  ∏ i, penaltyDensity G S β (V i*(Q i)⁻¹)

theorem productNoise_nonneg {ι : Type*} [Fintype ι] (β : ℝ) (Q V : ι → G.El) :
    0 ≤ productNoise G S β Q V :=
  Finset.prod_nonneg (fun _ _ => (penaltyDensity_pos G S β _).le)

theorem productNoise_continuous {ι : Type*} [Fintype ι] (β : ℝ) :
    Continuous (fun z : (ι → G.El) × (ι → G.El) => productNoise G S β z.1 z.2) := by
  unfold productNoise penaltyDensity StepData.penaltyWeight
  fun_prop

theorem productNoise_mass {ι : Type*} [Fintype ι] (β : ℝ) (Q : ι → G.El) :
    (∫ V, productNoise G S β Q V ∂productPrior G ι) = 1 := by
  unfold productNoise productPrior
  rw [integral_fintype_prod_eq_prod (fun (i : ι) (v : G.El) => penaltyDensity G S β (v*(Q i)⁻¹))]
  simp_rw [shiftedDensity_mass]
  simp

theorem noise_eq_productNoise (β : ℝ) (Q V : Config G c) :
    S.noise β Q V = productNoise G S β Q V := by
  unfold StepData.noise productNoise penaltyDensity
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- The unchanged noise channel has this marginal on every finite support.
Unused links integrate to one, including on small tori. -/
theorem productNoise_restrict {ι : Type*} [Fintype ι] (A : Finset ι)
    (β : ℝ) (Q : ι → G.El) (F : (A → G.El) → ℝ) :
    (∫ V, productNoise G S β Q V*F (fun i => V i) ∂productPrior G ι) =
      ∫ v, productNoise G S β (fun i : A => Q i) v*F v ∂productPrior G A := by
  classical
  have hA : (Subtype.fintype (fun i : ι => i ∈ A)) = Finset.Subtype.fintype A := Subsingleton.elim _ _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G.El) (fun i => i ∈ A)
  let a := fun v : A → G.El => productNoise G S β (fun i : A => Q i) v*F v
  let b := fun v : {i : ι // i ∉ A} → G.El => productNoise G S β (fun i : {i : ι // i ∉ A} => Q i) v
  have hp (V : ι → G.El) : productNoise G S β Q V*F (fun i => V i) = a (e V).1*b (e V).2 := by
    unfold a b productNoise
    have hh := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A)
      (fun i => penaltyDensity G S β (V i*(Q i)⁻¹))
    rw [hA] at hh
    change (∏ i, penaltyDensity G S β (V i*(Q i)⁻¹))*F (fun i => V i) = _
    rw [← hh]
    change (_*_)*F (fun i => V i) = (_*F (fun i => V i))*_
    dsimp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    ring
  simp_rw [hp]
  have hm := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => G.probHaar) (fun i => i ∈ A)
  have he := hm.integral_comp e.measurableEmbedding (fun z => a z.1*b z.2)
  rw [hA] at he
  calc
    _ = ∫ z, a z.1*b z.2 ∂(productPrior G A).prod (productPrior G {i : ι // i ∉ A}) := by
      simpa only [productPrior, e] using he
    _ = _ := by
      rw [integral_prod_mul]
      change (∫ v, a v ∂productPrior G A)*(∫ v, productNoise G S β
        (fun i : {i : ι // i ∉ A} => Q i) v ∂productPrior G {i : ι // i ∉ A}) = _
      rw [productNoise_mass, mul_one]

theorem price_range (v : G.El) : 0 ≤ G.price v ∧ G.price v ≤ 2 := by
  have hp := G.chord_price v
  have hn := G.chord_nonneg v
  have hu := G.chord_le_two v
  constructor <;> nlinarith [sq_nonneg (G.chord v)]

omit G S in
def retention (β κ : ℝ) (k : ℕ) : ℝ := Real.exp (-2*β*κ*k)

omit G S in
theorem retention_pos (β κ : ℝ) (k : ℕ) : 0 < retention β κ k := Real.exp_pos _

omit G S in
theorem retention_le_one (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (k : ℕ) : retention β κ k ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg (mul_nonneg hβ hκ) hk]

omit G S in
theorem retention_antitone (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {k l : ℕ} (hkl : k ≤ l) :
    retention β κ l ≤ retention β κ k := by
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ l by exact_mod_cast hkl) (mul_nonneg hβ hκ)
  nlinarith

omit G S in
theorem contraction_range (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (k : ℕ) :
    0 ≤ 1-retention β κ k ∧ 1-retention β κ k < 1 := by
  constructor
  · linarith [retention_le_one β κ hβ hκ k]
  · linarith [retention_pos β κ k]

theorem penaltyDensity_compare (β : ℝ) (hβ : 0 ≤ β) (v w : G.El) :
    Real.exp (-2*β*S.kernel.penalty)*penaltyDensity G S β w ≤ penaltyDensity G S β v := by
  unfold penaltyDensity StepData.penaltyWeight
  rw [← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (S.penaltyZ_pos β)).mpr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hγ := mul_nonneg hβ S.kernel.penalty_pos.le
  have hv := mul_le_mul_of_nonneg_left (price_range G v).2 hγ
  have hw := mul_nonneg hγ (price_range G w).1
  nlinarith

/-- Comparison of any two shifted product-noise densities; the partition
function cancels and the exponent counts only the observed links. -/
theorem productNoise_compare {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 ≤ β)
    (Q R V : ι → G.El) :
    retention β S.kernel.penalty (Fintype.card ι)*productNoise G S β R V ≤ productNoise G S β Q V := by
  have hh := Finset.prod_le_prod
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => mul_nonneg (Real.exp_pos _).le (penaltyDensity_pos G S β _).le)
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => penaltyDensity_compare G S β hβ (V i*(Q i)⁻¹) (V i*(R i)⁻¹))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hh
  simpa only [productNoise, retention, mul_comm (Fintype.card ι : ℝ)] using hh

def localDensity (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f) (v : A → G.El) : ℝ :=
  ∑ t : S.Choices, S.likelihood U t*productNoise G S β (fun i : A => S.prediction U t i) v

theorem localDensity_nonneg (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f) (v : A → G.El) :
    0 ≤ localDensity G S A β U v :=
  Finset.sum_nonneg (fun t _ => mul_nonneg (S.likelihood_pos U t) (productNoise_nonneg G S β _ v))

theorem localDensity_continuous (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f) :
    Continuous (localDensity G S A β U) := by
  unfold localDensity
  apply continuous_finsetSum
  intro t _
  exact ((productNoise_continuous G S β).comp (continuous_const.prodMk continuous_id)).const_mul _

theorem localDensity_mass (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (U : Config G f) :
    (∫ v, localDensity G S A β U v ∂productPrior G A) = 1 := by
  unfold localDensity
  rw [integral_finsetSum _]
  · simp_rw [integral_const_mul, productNoise_mass, mul_one]
    exact S.chosen h U
  · intro t _
    exact (((productNoise_continuous G S β).comp (continuous_const.prodMk continuous_id)).const_mul
      (S.likelihood U t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem density_restrict (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f)
    (F : (A → G.El) → ℝ) (hF : Continuous F) :
    (∫ V, S.density β U V*F (fun i => V i) ∂prior G c) =
      ∫ v, localDensity G S A β U v*F v ∂productPrior G A := by
  have hLift : Continuous (fun V : Config G c => F (fun i : A => V i)) := hF.comp (by fun_prop)
  unfold StepData.density localDensity
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _, integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro t _
    rw [integral_const_mul, integral_const_mul]
    simp_rw [noise_eq_productNoise]
    exact congrArg (fun z => S.likelihood U t*z) (productNoise_restrict G S A β (S.prediction U t) F)
  · intro t _
    exact ((((productNoise_continuous G S β).comp (continuous_const.prodMk continuous_id)).mul hF).const_mul
      (S.likelihood U t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro t _
    exact (noise_weighted_integrable G S β (S.prediction U t) _ hLift).const_mul _

theorem localDensity_compare (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U W : Config G f) (v : A → G.El) :
    retention β S.kernel.penalty A.card*localDensity G S A β W v ≤ localDensity G S A β U v := by
  have ht (t : S.Choices) : retention β S.kernel.penalty A.card*localDensity G S A β W v ≤
      productNoise G S β (fun i : A => S.prediction U t i) v := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
      mul_le_mul_of_nonneg_left (productNoise_compare G S β hβ
        (fun i : A => S.prediction U t i) (fun i : A => S.prediction W r i) v) (S.likelihood_pos W r))
    simp only [Fintype.card_coe] at hh
    rw [← Finset.sum_mul, S.chosen h W, one_mul] at hh
    have he : (∑ r : S.Choices, S.likelihood W r*(retention β S.kernel.penalty A.card*
        productNoise G S β (fun i : A => S.prediction W r i) v)) =
        retention β S.kernel.penalty A.card*localDensity G S A β W v := by
      unfold localDensity
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [he] at hh
    exact hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (ht t) (S.likelihood_pos U t))
  rw [← Finset.sum_mul, S.chosen h U, one_mul] at hh
  exact hh

end UnifiedTheory.Clay.YangMills.ExternalLocalKernelNoise
