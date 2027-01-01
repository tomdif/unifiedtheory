import LocalCovarianceIteration

/- Quadratic, displacement-sensitive comparison of the actual normalized
noise laws. No exponential moment of the Wilson field or covariance-decay
estimate is assumed to follow from this comparison. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalQuadraticNoiseComparison
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory Set Filter
open ExternalFrameAlignment ExternalWilsonKernelNoise ExternalLocalKernelNoise
open scoped Matrix.Norms.Frobenius BigOperators

variable (G : Gauge)

/-- A unitary matrix cannot increase the real trace pairing with A A*. -/
theorem unitary_trace_square_le (v : G.El) (A : G.Mat) :
    (G.mat v*A*star A).trace.re ≤ (A*star A).trace.re := by
  have he : (G.mat v*A-A)*star (G.mat v*A-A) =
      G.mat v*(A*star A)*star (G.mat v) - G.mat v*A*star A -
        star (G.mat v*A*star A) + A*star A := by
    simp only [star_sub, star_mul, star_star]
    noncomm_ring
  have hc : (G.mat v*(A*star A)*star (G.mat v)).trace = (A*star A).trace := by
    rw [Matrix.trace_mul_cycle, G.mat_star_mul, one_mul]
  have hs : (star (G.mat v*A*star A)).trace.re = (G.mat v*A*star A).trace.re := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have hn := sq_nonneg ‖G.mat v*A-A‖
  rw [Gauge.frob_sq, he, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Complex.sub_re, hc, hs] at hn
  linarith

/-- The symmetric price increment has a quadratic chord bound, independent
of representation dimension. -/
theorem price_second_difference (v u : G.El) :
    G.price (v*u)+G.price (v*u⁻¹)-2*G.price v ≤ G.chord u^2 := by
  have hh := unitary_trace_square_le G v (1-G.mat u)
  have he : (1-G.mat u)*star (1-G.mat u) = 1+1-G.mat u-star (G.mat u) := by
    simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, G.mat_mul_star]
    abel
  have he' : G.mat v*(1-G.mat u)*star (1-G.mat u) =
      G.mat v+G.mat v-G.mat (v*u)-G.mat (v*u⁻¹) := by
    rw [mul_assoc, he]
    simp only [mul_sub, mul_add, mul_one, G.mat_mul, G.mat_inv]
  rw [he', he] at hh
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def,
    Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.natCast_re] at hh
  rw [G.chord_price]
  unfold Gauge.price
  have hd : (0 : ℝ) < G.repDim := Nat.cast_pos.mpr G.dimPos
  have ht := div_le_div_of_nonneg_right hh hd.le
  simp only [add_div, sub_div, div_self hd.ne'] at ht
  linarith

variable {c f : Side} (S : StepData c f)
local instance : IsFiniteMeasure G.probHaar := ⟨by simp⟩
local instance : IsFiniteMeasureOnCompacts G.probHaar := ⟨fun {_} _ => measure_lt_top _ _⟩
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasure (productPrior G ι) := ⟨by simp⟩
local instance (ι : Type*) [Fintype ι] : IsFiniteMeasureOnCompacts (productPrior G ι) :=
  ⟨fun {_} _ => measure_lt_top _ _⟩

/-- The comparison point is reflected inside the same compact group. -/
theorem penalty_density_square_compare (β : ℝ) (hβ : 0 ≤ β) (q r v : G.El) :
    (penaltyDensity G S β (v*q⁻¹))^2 / penaltyDensity G S β (v*r⁻¹) ≤
      Real.exp ((β*S.kernel.penalty)*distance G q r^2)*
        penaltyDensity G S β (v*(q*r⁻¹*q)⁻¹) := by
  have hh := price_second_difference G (v*q⁻¹) (q*r⁻¹)
  have h1 : (v*q⁻¹)*(q*r⁻¹)=v*r⁻¹ := by group
  have h2 : (v*q⁻¹)*(q*r⁻¹)⁻¹=v*(q*r⁻¹*q)⁻¹ := by group
  rw [h1,h2] at hh
  have hα : 0 ≤ β*S.kernel.penalty := mul_nonneg hβ S.kernel.penalty_pos.le
  have he : Real.exp (-2*(β*S.kernel.penalty)*G.price (v*q⁻¹)+
      (β*S.kernel.penalty)*G.price (v*r⁻¹)) ≤
      Real.exp ((β*S.kernel.penalty)*distance G q r^2-
        (β*S.kernel.penalty)*G.price (v*(q*r⁻¹*q)⁻¹)) := by
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul_of_nonneg_left hh hα
    change _ ≤ (β*S.kernel.penalty)*distance G q r^2 at hp
    nlinarith
  have hz := (S.penaltyZ_pos (G := G) β).ne'
  calc
    _ = Real.exp (-2*(β*S.kernel.penalty)*G.price (v*q⁻¹)+
        (β*S.kernel.penalty)*G.price (v*r⁻¹)) / S.penaltyZ β G := by
      have heq : -2*(β*S.kernel.penalty)*G.price (v*q⁻¹)+
          (β*S.kernel.penalty)*G.price (v*r⁻¹) =
          (2 : ℝ)*(-β*S.kernel.penalty*G.price (v*q⁻¹))-(-β*S.kernel.penalty*G.price (v*r⁻¹)) := by ring
      rw [heq, Real.exp_sub, two_mul, Real.exp_add]
      unfold penaltyDensity StepData.penaltyWeight
      field_simp [hz, Real.exp_ne_zero]
    _ ≤ _ := div_le_div_of_nonneg_right he (S.penaltyZ_pos β).le
    _ = _ := by
      rw [show (β*S.kernel.penalty)*distance G q r^2-
          (β*S.kernel.penalty)*G.price (v*(q*r⁻¹*q)⁻¹) =
          (β*S.kernel.penalty)*distance G q r^2+(-β*S.kernel.penalty*G.price (v*(q*r⁻¹*q)⁻¹)) by ring,
        Real.exp_add]
      unfold penaltyDensity StepData.penaltyWeight
      ring

theorem penalty_density_chi_bound (β : ℝ) (hβ : 0 ≤ β) (q r : G.El) :
    (∫ v, (penaltyDensity G S β (v*q⁻¹))^2 / penaltyDensity G S β (v*r⁻¹) ∂G.probHaar) ≤
      Real.exp ((β*S.kernel.penalty)*distance G q r^2) := by
  have hc (a : G.El) : Continuous (fun v => penaltyDensity G S β (v*a⁻¹)) := by
    exact (penaltyDensity_continuous G S β).comp (by fun_prop)
  have hi : Integrable (fun v => (penaltyDensity G S β (v*q⁻¹))^2 /
      penaltyDensity G S β (v*r⁻¹)) G.probHaar :=
    ((hc q).pow 2 |>.div (hc r) (fun v => (penaltyDensity_pos G S β _).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj := ((hc (q*r⁻¹*q)).const_mul (Real.exp ((β*S.kernel.penalty)*distance G q r^2))).integrable_of_hasCompactSupport
    (μ := G.probHaar) (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono hi hj (penalty_density_square_compare G S β hβ q r)
  rw [integral_const_mul, shiftedDensity_mass, mul_one] at hh
  exact hh

section Product
variable {ι : Type*} [Fintype ι]

omit S in
def shiftEnergy (Q R : ι → G.El) : ℝ := ∑ i, distance G (Q i) (R i)^2

omit S in
theorem shiftEnergy_nonneg (Q R : ι → G.El) : 0 ≤ shiftEnergy G Q R :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem productNoise_pos (β : ℝ) (Q V : ι → G.El) : 0 < productNoise G S β Q V :=
  Finset.prod_pos (fun _ _ => penaltyDensity_pos G S β _)

theorem product_density_square_compare (β : ℝ) (hβ : 0 ≤ β) (Q R V : ι → G.El) :
    productNoise G S β Q V^2 / productNoise G S β R V ≤
      Real.exp ((β*S.kernel.penalty)*shiftEnergy G Q R)*
        productNoise G S β (fun i => Q i*(R i)⁻¹*Q i) V := by
  calc
    _ = ∏ i, (penaltyDensity G S β (V i*(Q i)⁻¹))^2 / penaltyDensity G S β (V i*(R i)⁻¹) := by
      simp only [productNoise, Finset.prod_div_distrib, Finset.prod_pow]
    _ ≤ ∏ i, Real.exp ((β*S.kernel.penalty)*distance G (Q i) (R i)^2)*
        penaltyDensity G S β (V i*(Q i*(R i)⁻¹*Q i)⁻¹) := by
      apply Finset.prod_le_prod
      · intro i _
        exact div_nonneg (sq_nonneg _) (penaltyDensity_pos G S β _).le
      intro i _
      exact penalty_density_square_compare G S β hβ _ _ _
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp only [shiftEnergy, Finset.mul_sum, productNoise]

theorem productNoise_right_continuous (β : ℝ) (Q : ι → G.El) :
    Continuous (fun V => productNoise G S β Q V) := by
  unfold productNoise penaltyDensity StepData.penaltyWeight
  fun_prop

theorem product_ratio_integrable (β : ℝ) (Q R : ι → G.El) :
    Integrable (fun V => productNoise G S β Q V^2 / productNoise G S β R V) (productPrior G ι) := by
  have hc (P : ι → G.El) : Continuous (fun V => productNoise G S β P V) :=
    productNoise_right_continuous G S β P
  exact ((hc Q).pow 2 |>.div (hc R) (fun V => (productNoise_pos G S β R V).ne')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem product_density_chi_bound (β : ℝ) (hβ : 0 ≤ β) (Q R : ι → G.El) :
    (∫ V, productNoise G S β Q V^2 / productNoise G S β R V ∂productPrior G ι) ≤
      Real.exp ((β*S.kernel.penalty)*shiftEnergy G Q R) := by
  have hc : Continuous (fun V => productNoise G S β (fun i => Q i*(R i)⁻¹*Q i) V) :=
    productNoise_right_continuous G S β (fun i => Q i*(R i)⁻¹*Q i)
  have hj := (hc.const_mul (Real.exp ((β*S.kernel.penalty)*shiftEnergy G Q R))).integrable_of_hasCompactSupport
    (μ := productPrior G ι) (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono (product_ratio_integrable G S β Q R) hj (product_density_square_compare G S β hβ Q R)
  rw [integral_const_mul, productNoise_mass, mul_one] at hh
  exact hh

def chiSquare (β : ℝ) (Q R : ι → G.El) : ℝ :=
  ∫ V, (productNoise G S β Q V-productNoise G S β R V)^2 / productNoise G S β R V ∂productPrior G ι

theorem chiSquare_nonneg (β : ℝ) (Q R : ι → G.El) : 0 ≤ chiSquare G S β Q R :=
  integral_nonneg (fun V => div_nonneg (sq_nonneg _) (productNoise_pos G S β R V).le)

theorem chiSquare_identity (β : ℝ) (Q R : ι → G.El) :
    chiSquare G S β Q R =
      (∫ V, productNoise G S β Q V^2 / productNoise G S β R V ∂productPrior G ι)-1 := by
  have hi (P : ι → G.El) : Integrable (fun V => productNoise G S β P V) (productPrior G ι) :=
    (productNoise_right_continuous G S β P).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (V : ι → G.El) : (productNoise G S β Q V-productNoise G S β R V)^2 / productNoise G S β R V =
      productNoise G S β Q V^2 / productNoise G S β R V-2*productNoise G S β Q V+productNoise G S β R V := by
    field_simp [(productNoise_pos G S β R V).ne']
    ring
  unfold chiSquare
  simp_rw [he]
  have hsub : Integrable (fun V => productNoise G S β Q V^2 / productNoise G S β R V-2*productNoise G S β Q V)
      (productPrior G ι) := (product_ratio_integrable G S β Q R).sub ((hi Q).const_mul 2)
  rw [integral_add hsub (hi R),
    integral_sub (product_ratio_integrable G S β Q R) ((hi Q).const_mul 2), integral_const_mul,
    productNoise_mass, productNoise_mass]
  ring

theorem chiSquare_bound (β : ℝ) (hβ : 0 ≤ β) (Q R : ι → G.El) :
    chiSquare G S β Q R ≤ Real.exp ((β*S.kernel.penalty)*shiftEnergy G Q R)-1 := by
  rw [chiSquare_identity]
  exact sub_le_sub_right (product_density_chi_bound G S β hβ Q R) 1

end Product

section Mixture

/-- Finite normalized tag mixtures do not increase squared density ratios. -/
theorem weighted_square {τ : Type*} [Fintype τ] (w x : τ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hm : ∑ t, w t = 1) :
    (∑ t, w t*x t)^2 ≤ ∑ t, w t*(x t)^2 := by
  let m := ∑ t, w t*x t
  have hn : 0 ≤ ∑ t, w t*(x t-m)^2 := Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (sq_nonneg _))
  have he (t : τ) : w t*(x t-m)^2 = w t*(x t)^2-2*m*(w t*x t)+m^2*w t := by ring
  simp_rw [he] at hn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm] at hn
  change m^2 ≤ _
  change 0 ≤ (∑ t, w t*x t^2)-2*m*m+m^2*1 at hn
  nlinarith

def localChiSquare (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f) (R : A → G.El) : ℝ :=
  ∫ v, (localDensity G S A β U v-productNoise G S β R v)^2 / productNoise G S β R v ∂productPrior G A

theorem local_ratio_integrable (A : Finset (Edge (Site c))) (β : ℝ) (U : Config G f) (R : A → G.El) :
    Integrable (fun v => localDensity G S A β U v^2 / productNoise G S β R v) (productPrior G A) := by
  have hr : Continuous (fun v => productNoise G S β R v) :=
    productNoise_right_continuous G S β R
  exact ((localDensity_continuous G S A β U).pow 2 |>.div hr
    (fun v => (productNoise_pos G S β R v).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem localChiSquare_identity (A : Finset (Edge (Site c))) (β : ℝ)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (R : A → G.El) :
    localChiSquare G S A β U R =
      (∫ v, localDensity G S A β U v^2 / productNoise G S β R v ∂productPrior G A)-1 := by
  have hi := (localDensity_continuous G S A β U).integrable_of_hasCompactSupport
    (μ := productPrior G A) (HasCompactSupport.of_compactSpace _)
  have hr : Continuous (fun v => productNoise G S β R v) :=
    productNoise_right_continuous G S β R
  have hj := hr.integrable_of_hasCompactSupport (μ := productPrior G A) (HasCompactSupport.of_compactSpace _)
  have he (v : A → G.El) : (localDensity G S A β U v-productNoise G S β R v)^2 / productNoise G S β R v =
      localDensity G S A β U v^2 / productNoise G S β R v-2*localDensity G S A β U v+productNoise G S β R v := by
    field_simp [(productNoise_pos G S β R v).ne']
    ring
  unfold localChiSquare
  simp_rw [he]
  have hsub : Integrable (fun v => localDensity G S A β U v^2 / productNoise G S β R v-2*localDensity G S A β U v)
      (productPrior G A) := (local_ratio_integrable G S A β U R).sub (hi.const_mul 2)
  rw [integral_add hsub hj,
    integral_sub (local_ratio_integrable G S A β U R) (hi.const_mul 2), integral_const_mul,
    localDensity_mass G S A β h U, productNoise_mass]
  ring

theorem local_ratio_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (R : A → G.El) :
    (∫ v, localDensity G S A β U v^2 / productNoise G S β R v ∂productPrior G A) ≤
      ∑ t, S.likelihood U t*Real.exp ((β*S.kernel.penalty)*shiftEnergy G (fun i : A => S.prediction U t i) R) := by
  have hi (t : S.Choices) : Integrable (fun v => S.likelihood U t*
      (productNoise G S β (fun i : A => S.prediction U t i) v^2 / productNoise G S β R v)) (productPrior G A) :=
    (product_ratio_integrable G S β (fun i : A => S.prediction U t i) R).const_mul _
  have hp (v : A → G.El) : localDensity G S A β U v^2 / productNoise G S β R v ≤
      ∑ t, S.likelihood U t*(productNoise G S β (fun i : A => S.prediction U t i) v^2 / productNoise G S β R v) := by
    have hh := weighted_square (S.likelihood U) (fun t => productNoise G S β (fun i : A => S.prediction U t i) v)
      (S.likelihood_pos U) (S.chosen h U)
    have hd := div_le_div_of_nonneg_right hh (productNoise_pos G S β R v).le
    simpa only [localDensity, Finset.sum_div, mul_div_assoc] using hd
  have hh := integral_mono (local_ratio_integrable G S A β U R) (integrable_finsetSum _ (fun t _ => hi t)) hp
  rw [integral_finsetSum _ (fun t _ => hi t)] at hh
  simp_rw [integral_const_mul] at hh
  apply hh.trans
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (product_density_chi_bound G S β hβ (fun i : A => S.prediction U t i) R)
    (S.likelihood_pos U t)

theorem localChiSquare_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (R : A → G.El) :
    localChiSquare G S A β U R ≤
      (∑ t, S.likelihood U t*Real.exp ((β*S.kernel.penalty)*shiftEnergy G (fun i : A => S.prediction U t i) R))-1 := by
  rw [localChiSquare_identity G S A β h U R]
  exact sub_le_sub_right (local_ratio_bound G S A β hβ h U R) 1

end Mixture

section Geometry
open ExternalWilsonConnectorMoments

theorem prediction_shift_energy_bound (A : Finset (Edge (Site c))) (U : Config G f)
    (l : Lattice.Order) (t : S.Choices) (R : A → G.El) :
    shiftEnergy G (fun i : A => S.prediction U t i) R ≤
      2*(∑ i : A, predictionCost G S U l i)+
        2*shiftEnergy G (fun i : A => centerTransport G S U i) R := by
  have hp (i : A) : distance G (S.prediction U t i) (R i)^2 ≤
      2*predictionCost G S U l i+2*distance G (centerTransport G S U i) (R i)^2 := by
    have hi := distance_sq_triangle G (S.prediction U t i) (centerTransport G S U i) (R i)
    have hc := prediction_squared_le_cost G S U l i t
    linarith
  unfold shiftEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => hp i)

theorem localChiSquare_geometric_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (l : Lattice.Order) (R : A → G.El) :
    localChiSquare G S A β U R ≤ Real.exp ((β*S.kernel.penalty)*
      (2*(∑ i : A, predictionCost G S U l i)+
        2*shiftEnergy G (fun i : A => centerTransport G S U i) R))-1 := by
  apply (localChiSquare_bound G S A β hβ h U R).trans
  apply sub_le_sub_right
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (prediction_shift_energy_bound G S A U l t R) (mul_nonneg hβ S.kernel.penalty_pos.le)))
      (S.likelihood_pos U t))
  rw [← Finset.sum_mul, S.chosen h, one_mul] at hh
  exact hh

theorem localChiSquare_center_bound (A : Finset (Edge (Site c))) (β : ℝ) (hβ : 0 ≤ β)
    (h : S.patch.Branches S.kernel G) (U : Config G f) (l : Lattice.Order) :
    localChiSquare G S A β U (fun i : A => centerTransport G S U i) ≤
      Real.exp ((β*S.kernel.penalty)*(∑ i : A, predictionCost G S U l i))-1 := by
  apply (localChiSquare_bound G S A β hβ h U _).trans
  apply sub_le_sub_right
  have he (t : S.Choices) : shiftEnergy G (fun i : A => S.prediction U t i)
      (fun i : A => centerTransport G S U i) ≤ ∑ i : A, predictionCost G S U l i :=
    Finset.sum_le_sum (fun (i : A) _ => prediction_squared_le_cost G S U l i t)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun (t : S.Choices) _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (he t) (mul_nonneg hβ S.kernel.penalty_pos.le))) (S.likelihood_pos U t))
  rw [← Finset.sum_mul, S.chosen h, one_mul] at hh
  exact hh
end Geometry

end UnifiedTheory.Clay.YangMills.ExternalQuadraticNoiseComparison
