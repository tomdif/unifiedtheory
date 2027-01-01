import WilsonConnectorMoments
import YM.Branch.Pick

/- Noise estimates for the actual normalized blocking kernel. The branch
contract is retained explicitly where it supplies normalization and
measurability of the mixture. No closure of the pushed law under further
blocking, covariance contraction, or mass gap is asserted. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalWilsonKernelNoise
open YM YM.Lattice YM.Wilson YM.RG YM.RG.Patch MeasureTheory Set Filter
open ExternalFrameAlignment ExternalWilsonPlaquetteMoments ExternalWilsonConnectorMoments
open ExternalRoutePlaquetteControl

variable (G : Gauge) {c f : Side} (S : StepData c f)

local instance : IsProbabilityMeasure (prior G c) := by unfold prior; infer_instance
local instance : IsFiniteMeasure (prior G c) := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts (prior G c) := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
local instance : SFinite (prior G c) := by infer_instance

def penaltyDensity (β : ℝ) (v : G.El) : ℝ := S.penaltyWeight β v / S.penaltyZ β G

theorem penaltyDensity_pos (β : ℝ) (v : G.El) : 0 < penaltyDensity G S β v :=
  div_pos (Real.exp_pos _) (S.penaltyZ_pos β)

theorem penaltyDensity_continuous (β : ℝ) : Continuous (penaltyDensity G S β) :=
  (S.penaltyWeight_cont β).div_const _

theorem penaltyDensity_mass (β : ℝ) : (∫ v, penaltyDensity G S β v ∂G.probHaar) = 1 := by
  unfold penaltyDensity
  rw [integral_div, ← StepData.penaltyZ, div_self (S.penaltyZ_pos β).ne']

def penaltyLaw (β : ℝ) : Measure G.El := G.probHaar.withDensity (fun v => ENNReal.ofReal (penaltyDensity G S β v))

instance penaltyLaw_probability (β : ℝ) : IsProbabilityMeasure (penaltyLaw G S β) where
  measure_univ := by
    have hi := (penaltyDensity_continuous G S β).integrable_of_hasCompactSupport
      (μ := G.probHaar) (HasCompactSupport.of_compactSpace _)
    rw [penaltyLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun v => (penaltyDensity_pos G S β v).le)),
      penaltyDensity_mass, ENNReal.ofReal_one]

theorem penalty_integral_formula (β : ℝ) (F : G.El → ℝ) :
    (∫ v, F v ∂penaltyLaw G S β) = ∫ v, penaltyDensity G S β v*F v ∂G.probHaar := by
  unfold penaltyLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (penaltyDensity_continuous G S β).measurable.ennreal_ofReal]
  · apply integral_congr_ae
    filter_upwards with v
    rw [ENNReal.toReal_ofReal (penaltyDensity_pos G S β v).le, smul_eq_mul]
  exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem penalty_continuous_integrable (β : ℝ) (F : G.El → ℝ) (hF : Continuous F) :
    Integrable F (penaltyLaw G S β) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def penaltyMoment (β : ℝ) : ℝ := ∫ v, G.chord v^2 ∂penaltyLaw G S β

theorem penaltyMoment_nonneg (β : ℝ) : 0 ≤ penaltyMoment G S β :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem penalty_partition_lower (β r : ℝ) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    ballMass G r*Real.exp (-(β*S.kernel.penalty)*r^2/2) ≤ S.penaltyZ β G := by
  have hi := (S.penaltyWeight_cont (G := G) β).integrable_of_hasCompactSupport
    (μ := G.probHaar) (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ v in chordBall G r, Real.exp (-(β*S.kernel.penalty)*r^2/2) ∂G.probHaar := by
      rw [setIntegral_const, smul_eq_mul]
      rfl
    _ ≤ ∫ v in chordBall G r, S.penaltyWeight β v ∂G.probHaar := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn (chordBall_open G r).measurableSet
      intro v hv
      have hc : G.chord v ≤ r := (hv : G.chord v < r).le
      have hp : G.price v ≤ r^2/2 := by
        have hs := (sq_le_sq₀ (G.chord_nonneg v) hr).mpr hc
        nlinarith [G.chord_price v]
      unfold StepData.penaltyWeight
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg hβ S.kernel.penalty_pos.le)
      nlinarith
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall (fun v => (Real.exp_pos _).le))

theorem penalty_reciprocal (β : ℝ) :
    (∫ v, Real.exp ((β*S.kernel.penalty)*G.price v) ∂penaltyLaw G S β) = (S.penaltyZ β G)⁻¹ := by
  rw [penalty_integral_formula]
  unfold penaltyDensity StepData.penaltyWeight
  have he (v : G.El) : Real.exp (-β*S.kernel.penalty*G.price v)/S.penaltyZ β G *
      Real.exp ((β*S.kernel.penalty)*G.price v) = (S.penaltyZ β G)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, ← Real.exp_add]
    rw [show -β*S.kernel.penalty*G.price v+(β*S.kernel.penalty)*G.price v = 0 by ring]
    simp
  simp_rw [he]
  simp only [integral_const, probReal_univ, one_smul]

theorem penalty_expected_action (β : ℝ) :
    (β*S.kernel.penalty)*(∫ v, G.price v ∂penaltyLaw G S β) ≤ -Real.log (S.penaltyZ β G) := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ : G.El => mem_univ _))
    (penalty_continuous_integrable G S β (fun v => (β*S.kernel.penalty)*G.price v) (by fun_prop))
    (penalty_continuous_integrable G S β (fun v => Real.exp ((β*S.kernel.penalty)*G.price v)) (by fun_prop))
  rw [penalty_reciprocal G S β] at hj
  have hh := Real.log_le_log (Real.exp_pos _) hj
  simpa only [Real.log_exp, Real.log_inv, integral_const_mul] using hh

omit S in
def noiseEnvelope (β κ r : ℝ) : ℝ := r^2-2*Real.log (ballMass G r)/(β*κ)

theorem penaltyMoment_bound (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) :
    penaltyMoment G S β ≤ noiseEnvelope G β S.kernel.penalty r := by
  have hq := ballMass_pos G r hr
  have hz := penalty_partition_lower G S β r hβ.le hr.le
  have hl := Real.log_le_log (mul_pos hq (Real.exp_pos _)) hz
  rw [Real.log_mul hq.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
  have he := penalty_expected_action G S β
  have hγ := mul_pos hβ S.kernel.penalty_pos
  have hm : penaltyMoment G S β = 2*(∫ v, G.price v ∂penaltyLaw G S β) := by
    unfold penaltyMoment
    simp_rw [G.chord_price]
    rw [integral_const_mul]
  rw [hm]
  have hb : 2*(∫ v, G.price v ∂penaltyLaw G S β) ≤
      ((β*S.kernel.penalty)*r^2-2*Real.log (ballMass G r))/(β*S.kernel.penalty) :=
    (le_div_iff₀ hγ).mpr (by nlinarith)
  exact hb.trans_eq (by unfold noiseEnvelope; field_simp [hβ.ne', S.kernel.penalty_pos.ne'])

theorem shiftedDensity_mass (β : ℝ) (q : G.El) :
    (∫ v, penaltyDensity G S β (v*q⁻¹) ∂G.probHaar) = 1 := by
  have hh := (measurePreserving_mul_right G.probHaar q⁻¹).integral_comp
    ((Homeomorph.mulRight q⁻¹).measurableEmbedding) (penaltyDensity G S β)
  exact hh.trans (penaltyDensity_mass G S β)

theorem shiftedDensity_moment (β : ℝ) (q : G.El) :
    (∫ v, penaltyDensity G S β (v*q⁻¹)*distance G v q^2 ∂G.probHaar) = penaltyMoment G S β := by
  have hh := (measurePreserving_mul_right G.probHaar q⁻¹).integral_comp
    ((Homeomorph.mulRight q⁻¹).measurableEmbedding) (fun v => penaltyDensity G S β v*G.chord v^2)
  change _ = ∫ v, G.chord v^2 ∂penaltyLaw G S β
  rw [penalty_integral_formula]
  exact hh

/-- Exact single-bond marginal of the product noise, including every
normalizing factor and every unused bond. -/
theorem noise_single_integral (β : ℝ) (Q : Config G c) (e : Edge (Site c)) (F : G.El → ℝ) :
    (∫ V, S.noise β Q V*F (V e) ∂prior G c) =
      ∫ v, penaltyDensity G S β (v*(Q e)⁻¹)*F v ∂G.probHaar := by
  classical
  let a := fun (i : Edge (Site c)) (v : G.El) => penaltyDensity G S β (v*(Q i)⁻¹)
  have he (V : Config G c) : S.noise β Q V*F (V e) =
      ∏ i, a i (V i)*(if i=e then F (V i) else 1) := by
    have hn : S.noise β Q V = ∏ i, a i (V i) := by
      unfold StepData.noise a penaltyDensity
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', hn]
  simp_rw [he]
  unfold prior
  rw [integral_fintype_prod_eq_prod (fun (i : Edge (Site c)) (v : G.El) =>
    a i v*(if i=e then F v else 1))]
  have hi (i : Edge (Site c)) : (∫ v, a i v*(if i=e then F v else 1) ∂G.probHaar) =
      if i=e then (∫ v, a e v*F v ∂G.probHaar) else 1 := by
    by_cases h : i=e
    · subst i; simp only [if_true]
    · simp only [if_neg h, mul_one]
      exact shiftedDensity_mass G S β (Q i)
  simp_rw [hi]
  simp only [Fintype.prod_ite_eq']
  rfl

theorem noise_nonneg (β : ℝ) (Q V : Config G c) : 0 ≤ S.noise β Q V := by
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (inv_pos.mpr (S.penaltyZ_pos β)).le (Real.exp_pos _).le

theorem noise_weighted_integrable (β : ℝ) (Q : Config G c) (F : Config G c → ℝ) (hF : Continuous F) :
    Integrable (fun V => S.noise β Q V*F V) (prior G c) :=
  (((S.noise_cont β).comp (continuous_const.prodMk continuous_id)).mul hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem noise_error_moment (β : ℝ) (Q : Config G c) (e : Edge (Site c)) :
    (∫ V, S.noise β Q V*distance G (V e) (Q e)^2 ∂prior G c) = penaltyMoment G S β := by
  exact (noise_single_integral G S β Q e (fun v => distance G v (Q e)^2)).trans
    (shiftedDensity_moment G S β (Q e))

theorem noise_reference_moment_le (β : ℝ) (Q : Config G c) (e : Edge (Site c)) (u : G.El) :
    (∫ V, S.noise β Q V*distance G (V e) u^2 ∂prior G c) ≤
      2*penaltyMoment G S β+2*distance G (Q e) u^2 := by
  have hi := noise_weighted_integrable G S β Q (fun V => distance G (V e) u^2) (by unfold distance; fun_prop)
  have hn := noise_weighted_integrable G S β Q (fun V => distance G (V e) (Q e)^2) (by unfold distance; fun_prop)
  have hc := (S.noise_integrable β Q).const_mul (2*distance G (Q e) u^2)
  calc
    _ ≤ ∫ V, 2*(S.noise β Q V*distance G (V e) (Q e)^2) +
        (2*distance G (Q e) u^2)*S.noise β Q V ∂prior G c := by
      apply integral_mono hi ((hn.const_mul 2).add hc)
      intro V
      have hh := mul_le_mul_of_nonneg_left (distance_sq_triangle G (V e) (Q e) u) (noise_nonneg G S β Q V)
      simp only [Pi.add_apply]
      nlinarith
    _ = _ := by
      rw [integral_add (hn.const_mul 2) hc, integral_const_mul, integral_const_mul,
        noise_error_moment, S.noise_mass, mul_one]

def outputError (β : ℝ) (U : Config G f) (e : Edge (Site c)) : ℝ :=
  ∫ V, S.density β U V*distance G (V e) (centerTransport G S U e)^2 ∂prior G c

theorem density_error_integrable (β : ℝ) (U : Config G f) (e : Edge (Site c)) :
    Integrable (fun V => S.density β U V*distance G (V e) (centerTransport G S U e)^2) (prior G c) := by
  have hd : Continuous (fun V : Config G c => S.density β U V) := by
    unfold StepData.density
    apply continuous_finsetSum
    intro t _
    exact ((S.noise_cont β).comp (continuous_const.prodMk continuous_id)).const_mul _
  exact (hd.mul (by unfold distance; fun_prop)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem outputError_nonneg (β : ℝ) (U : Config G f) (e : Edge (Site c)) :
    0 ≤ outputError G S β U e :=
  integral_nonneg (fun V => mul_nonneg (S.density_positive β U V) (sq_nonneg _))

theorem outputError_le_four (h : S.patch.Branches S.kernel G) (β : ℝ) (U : Config G f) (e : Edge (Site c)) :
    outputError G S β U e ≤ 4 := by
  have hh : outputError G S β U e ≤ ∫ V, 4*S.density β U V ∂prior G c := by
    apply integral_mono (density_error_integrable G S β U e) ((S.density_integrable β U).const_mul 4)
    intro V
    have hd : distance G (V e) (centerTransport G S U e)^2 ≤ 4 := by
      have hc := G.chord_le_two (V e*(centerTransport G S U e)⁻¹)
      have hn := G.chord_nonneg (V e*(centerTransport G S U e)⁻¹)
      unfold distance
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hd (S.density_positive β U V)
    nlinarith
  simpa only [integral_const_mul, S.density_total h, mul_one] using hh

theorem outputError_stronglyMeasurable (h : S.patch.Branches S.kernel G) (β : ℝ) (e : Edge (Site c)) :
    StronglyMeasurable (fun U : Config G f => outputError G S β U e) := by
  have hc : Continuous (fun z : Config G f × Config G c =>
      distance G (z.2 e) (centerTransport G S z.1 e)^2) := by
    unfold distance centerTransport expandAt
    fun_prop
  have hm := (S.density_meas h β).mul hc.measurable
  exact hm.stronglyMeasurable.integral_prod_right'

theorem outputError_integrable (h : S.patch.Branches S.kernel G) (β : ℝ) (e : Edge (Site c)) :
    Integrable (fun U => outputError G S β U e) (law G f β) := by
  apply Integrable.of_bound (outputError_stronglyMeasurable G S h β e).aestronglyMeasurable 4
  exact Eventually.of_forall (fun U => by
    rw [Real.norm_of_nonneg (outputError_nonneg G S β U e)]
    exact outputError_le_four G S h β U e)

/-- The mixture is the original density, with its actual likelihoods. Its
normalization is supplied only by the explicitly named upstream contract. -/
theorem outputError_bound (h : S.patch.Branches S.kernel G) (β : ℝ) (U : Config G f)
    (l : Lattice.Order) (e : Edge (Site c)) :
    outputError G S β U e ≤ 2*penaltyMoment G S β+2*predictionCost G S U l e := by
  have hi (t : S.Choices) : Integrable (fun V => S.noise β (S.prediction U t) V*
      distance G (V e) (centerTransport G S U e)^2) (prior G c) :=
    noise_weighted_integrable G S β _ _ (by unfold distance; fun_prop)
  unfold outputError StepData.density
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun t _ => (hi t).const_mul (S.likelihood U t))]
  simp_rw [integral_const_mul]
  have ht (t : S.Choices) : (∫ V, S.noise β (S.prediction U t) V*
      distance G (V e) (centerTransport G S U e)^2 ∂prior G c) ≤
      2*penaltyMoment G S β+2*predictionCost G S U l e := by
    have hn := noise_reference_moment_le G S β (S.prediction U t) e (centerTransport G S U e)
    have hp := prediction_squared_le_cost G S U l e t
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (ht t) (S.likelihood_pos U t))
  simpa only [← Finset.sum_mul, S.chosen h, one_mul] using hh

/-- An actual kernel-averaged mean squared error under the original Wilson
input. Both nested integrals are proved integrable. -/
theorem outputError_mean_bound (h : S.patch.Branches S.kernel G) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (l : Lattice.Order) (e : Edge (Site c)) :
    (∫ U, outputError G S β U e ∂law G f β) ≤
      2*penaltyMoment G S β+2*predictionGeometry S.patch l*plaquetteEnvelope G β r := by
  have hi := YM.Wilson.continuous_integrable β (predictionCost_continuous G S l e)
  have hh := integral_mono (outputError_integrable G S h β e)
    ((integrable_const (2*penaltyMoment G S β)).add (hi.const_mul 2))
    (fun U => outputError_bound G S h β U l e)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (2*penaltyMoment G S β)) (hi.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hh
  have hp := predictionCost_moment_bound G S β r hβ hr l e
  nlinarith

theorem outputError_mean_envelope (h : S.patch.Branches S.kernel G) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (l : Lattice.Order) (e : Edge (Site c)) :
    (∫ U, outputError G S β U e ∂law G f β) ≤
      2*noiseEnvelope G β S.kernel.penalty r+2*predictionGeometry S.patch l*plaquetteEnvelope G β r := by
  have hh := outputError_mean_bound G S h β r hβ hr l e
  have hn := penaltyMoment_bound G S β r hβ hr
  linarith

theorem penaltyMoment_le_plaquetteEnvelope (β κ r : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (hκS : κ ≤ S.kernel.penalty) (hr : 0 < r) :
    penaltyMoment G S β ≤ plaquetteEnvelope G (β*κ) r := by
  let d := -2*Real.log (ballMass G r)
  have hd : 0 ≤ d := mul_nonneg_of_nonpos_of_nonpos (by norm_num) (ballMass_log_nonpos G r hr)
  have hden : β*κ ≤ β*S.kernel.penalty := mul_le_mul_of_nonneg_left hκS hβ.le
  have hdiv := div_le_div_of_nonneg_left hd (mul_pos hβ hκ) hden
  have hpos := div_nonneg hd (mul_pos hβ hκ).le
  have h1 : noiseEnvelope G β S.kernel.penalty r = r^2+d/(β*S.kernel.penalty) := by
    unfold noiseEnvelope d
    ring
  have h2 : plaquetteEnvelope G (β*κ) r = 96*r^2+4*(d/(β*κ)) := by
    unfold plaquetteEnvelope d
    ring
  apply (penaltyMoment_bound G S β r hβ hr).trans
  rw [h1,h2]
  nlinarith [sq_nonneg r]

omit S in
/-- Uniformity over kernel choices requires a fixed positive penalty floor. -/
theorem penaltyMoment_uniform_small (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (c f : Side) (T : StepData c f),
      κ ≤ T.kernel.penalty → penaltyMoment G T β < ε := by
  obtain ⟨r,hr,A,hA,hsmall⟩ := plaquetteEnvelope_uniform_small G ε hε
  have hB : 0 < A/κ := div_pos hA hκ
  refine ⟨A/κ,hB,?_⟩
  intro β hβ c f T hκT
  have hβ0 := hB.trans_le hβ
  have hm : A ≤ β*κ := (div_le_iff₀ hκ).mp hβ
  exact (penaltyMoment_le_plaquetteEnvelope G T β κ r hβ0 hκ hκT hr).trans_lt (hsmall (β*κ) hm)

omit S in
/-- Actual noisy output approaches the center-path reference in mean square
for fixed patch geometry, uniformly in compatible volumes and bonds. Kernel
normalization/measurability and a positive penalty floor are explicit. -/
theorem kernel_mean_error_uniform_small (P : Patch) (l : Lattice.Order) (κ : ℝ) (hκ : 0 < κ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (c f : Side) (T : StepData c f),
      T.patch = P → κ ≤ T.kernel.penalty → T.patch.Branches T.kernel G →
      ∀ e : Edge (Site c), (∫ U, outputError G T β U e ∂law G f β) < ε := by
  have hε8 : 0 < ε/8 := by positivity
  obtain ⟨r,hr,A,hA,hsmall⟩ := scaledEnvelope_uniform_small G (predictionGeometry P l)
    (predictionGeometry_nonneg P l) (ε/8) hε8
  obtain ⟨B,hB,hnoise⟩ := penaltyMoment_uniform_small G κ hκ (ε/8) hε8
  refine ⟨max A B,hA.trans_le (le_max_left A B),?_⟩
  intro β hβ c f T hP hκT hT e
  have hβA : A ≤ β := (le_max_left A B).trans hβ
  have hβB : B ≤ β := (le_max_right A B).trans hβ
  have hm := outputError_mean_bound G T hT β r (hA.trans_le hβA) hr l e
  rw [hP] at hm
  have hn := hnoise β hβB c f T hκT
  have hp := hsmall β hβA
  nlinarith

omit S in
/-- The upstream existence theorem supplies one common viable kernel for all
patches at any prescribed positive penalty. Thus the normalized-kernel result
has actual witnesses; the arbitrary-kernel version still retains its contract. -/
theorem viable_kernel_mean_error (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : KernelChoices, C.penalty = κ ∧ (∀ P : Patch, P.Branches C G) ∧
      ∀ (P : Patch) (ε : ℝ), 0 < ε →
      ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B ≤ β → ∀ (c f : Side) (T : StepData c f),
        T.patch = P → T.kernel = C → ∀ e : Edge (Site c),
        (∫ U, outputError G T β U e ∂law G f β) < ε := by
  obtain ⟨C,hC,hbranches⟩ := YM.Axial.viable G κ hκ
  refine ⟨C,hC,hbranches,?_⟩
  intro P ε hε
  obtain ⟨B,hB,hsmall⟩ := kernel_mean_error_uniform_small G P 1 κ hκ ε hε
  refine ⟨B,hB,?_⟩
  intro β hβ c f T hP hTC e
  have hκT : κ ≤ T.kernel.penalty := by rw [hTC,hC]
  have hT : T.patch.Branches T.kernel G := by rw [hTC]; exact hbranches T.patch
  exact hsmall β hβ c f T hP hκT hT e

end UnifiedTheory.Clay.YangMills.ExternalWilsonKernelNoise
