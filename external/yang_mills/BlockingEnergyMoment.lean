import CappedDispersionMoment

/- Exact exponential energy accounting through the original product-noise
kernel. Partition ratios, shared-edge multiplicities and the entire tag
mixture are retained. No uniform evolving-law estimate is assumed. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalBlockingEnergyMoment
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalFrameAlignment ExternalWilsonKernelNoise ExternalLocalKernelNoise
open ExternalPushedLaw ExternalPushedPlaquetteMoments ExternalCoarsePlaquetteGeometry
open ExternalPredictionLoopBound

variable (G : Gauge) {c f : Side} (S : StepData c f)

def noiseTilt (β a : ℝ) : ℝ :=
  S.penaltyZ (β-2*a/S.kernel.penalty) G / S.penaltyZ β G

theorem noiseTilt_pos (β a : ℝ) : 0 < noiseTilt G S β a :=
  div_pos (S.penaltyZ_pos _) (S.penaltyZ_pos _)

theorem noiseTilt_zero (β : ℝ) : noiseTilt G S β 0 = 1 := by
  simp [noiseTilt,(S.penaltyZ_pos (G := G) β).ne']

theorem noise_chord_tilt (β a : ℝ) :
    (∫ v,Real.exp (a*G.chord v^2) ∂penaltyLaw G S β) = noiseTilt G S β a := by
  rw [penalty_integral_formula]
  have he (v : G.El) : penaltyDensity G S β v*Real.exp (a*G.chord v^2) =
      S.penaltyWeight (β-2*a/S.kernel.penalty) v / S.penaltyZ β G := by
    unfold penaltyDensity StepData.penaltyWeight
    rw [div_mul_eq_mul_div,← Real.exp_add,G.chord_price]
    congr 2
    field_simp [S.kernel.penalty_pos.ne']
    ring
  simp_rw [he]
  rw [integral_div]
  rfl

theorem shifted_noise_tilt (β a : ℝ) (q : G.El) :
    (∫ v,penaltyDensity G S β (v*q⁻¹)*Real.exp (a*distance G v q^2) ∂G.probHaar)
      = noiseTilt G S β a := by
  have hh := (measurePreserving_mul_right G.probHaar q⁻¹).integral_comp
    ((Homeomorph.mulRight q⁻¹).measurableEmbedding)
    (fun v => penaltyDensity G S β v*Real.exp (a*G.chord v^2))
  rw [← penalty_integral_formula,noise_chord_tilt] at hh
  exact hh

theorem product_noise_tilt {ι : Type*} [Fintype ι] (β : ℝ) (a : ι → ℝ) (Q : ι → G.El) :
    (∫ V,productNoise G S β Q V*Real.exp (∑ i,a i*distance G (V i) (Q i)^2)
      ∂productPrior G ι) = ∏ i,noiseTilt G S β (a i) := by
  simp_rw [Real.exp_sum,productNoise,← Finset.prod_mul_distrib]
  rw [productPrior,integral_fintype_prod_eq_prod (fun (i : ι) (v : G.El) =>
    penaltyDensity G S β (v*(Q i)⁻¹)*Real.exp (a i*distance G v (Q i)^2))]
  simp_rw [shifted_noise_tilt]

theorem noise_tilt (β : ℝ) (a : Edge (Site c) → ℝ) (Q : Config G c) :
    (∫ V,S.noise β Q V*Real.exp (∑ e,a e*distance G (V e) (Q e)^2) ∂prior G c)
      = ∏ e,noiseTilt G S β (a e) := by
  simp_rw [noise_eq_productNoise G S]
  exact product_noise_tilt G S β a Q

theorem noise_exp_envelope (β B : ℝ) (a : Edge (Site c) → ℝ) (Q : Config G c)
    (F : Config G c → ℝ) (hF : Continuous F)
    (hbound : ∀ V,F V ≤ B+∑ e,a e*distance G (V e) (Q e)^2) :
    (∫ V,S.noise β Q V*Real.exp (F V) ∂prior G c) ≤
      Real.exp B*(∏ e,noiseTilt G S β (a e)) := by
  have hh := integral_mono (noise_weighted_integrable G S β Q _ (Real.continuous_exp.comp hF))
    (noise_weighted_integrable G S β Q _ (show Continuous (fun V : Config G c =>
      Real.exp (B+∑ e,a e*distance G (V e) (Q e)^2)) by unfold distance; fun_prop))
    (fun V => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbound V)) (noise_nonneg G S β Q V))
  simp_rw [Real.exp_add,show ∀ V : Config G c,S.noise β Q V*
      (Real.exp B*Real.exp (∑ e,a e*distance G (V e) (Q e)^2)) =
      Real.exp B*(S.noise β Q V*Real.exp (∑ e,a e*distance G (V e) (Q e)^2))
      from fun V => by ring] at hh
  rwa [integral_const_mul,noise_tilt] at hh

theorem density_exp_envelope (β : ℝ) (a : Edge (Site c) → ℝ)
    (U : Config G f) (B : S.Choices → ℝ) (F : Config G c → ℝ) (hF : Continuous F)
    (hbound : ∀ t V,F V ≤ B t+∑ e,a e*distance G (V e) (S.prediction U t e)^2) :
    (∫ V,S.density β U V*Real.exp (F V) ∂prior G c) ≤
      (∏ e,noiseTilt G S β (a e))*(∑ t,S.likelihood U t*Real.exp (B t)) := by
  have hi (t : S.Choices) : Integrable (fun V => S.likelihood U t*
      (S.noise β (S.prediction U t) V*Real.exp (F V))) (prior G c) :=
    (noise_weighted_integrable G S β (S.prediction U t)
      _ (Real.continuous_exp.comp hF)).const_mul (S.likelihood U t)
  simp_rw [StepData.density,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun t _ => hi t)]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ t,S.likelihood U t*(Real.exp (B t)*(∏ e,noiseTilt G S β (a e))) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
        (noise_exp_envelope G S β (B t) a (S.prediction U t) F hF (hbound t)) (S.likelihood_pos U t))
    _ = _ := by simp_rw [← mul_assoc,← Finset.sum_mul]; ring

def localEnergy (A : Finset (Face (Per c))) (V : Config G c) : ℝ :=
  ∑ p∈A,G.chord (faceValue V p)^2

def edgeLoad (A : Finset (Face (Per c))) (e : Edge (Site c)) : ℝ :=
  ∑ p∈A,faceSum p (fun b => if b=e then 1 else 0)

theorem edgeLoad_nonneg (A : Finset (Face (Per c))) (e : Edge (Site c)) : 0 ≤ edgeLoad A e := by
  apply Finset.sum_nonneg
  intro p _
  exact faceSum_nonneg p _ (fun b => by split_ifs <;> norm_num)

theorem edgeLoad_sum (A : Finset (Face (Per c))) (F : Edge (Site c) → ℝ) :
    (∑ e,edgeLoad A e*F e) = ∑ p∈A,faceSum p F := by
  classical
  unfold edgeLoad
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  unfold faceSum
  simp only [add_mul,Finset.sum_add_distrib]
  simp

theorem localEnergy_continuous (A : Finset (Face (Per c))) : Continuous (localEnergy G A) := by
  unfold localEnergy faceValue
  fun_prop

theorem localEnergy_comparison (A : Finset (Face (Per c))) (V Q : Config G c) :
    localEnergy G A V ≤ 2*localEnergy G A Q+
      8*∑ e,edgeLoad A e*distance G (V e) (Q e)^2 := by
  have hh := Finset.sum_le_sum (s := A) (fun p _ => chord_face_control G V Q p)
  rw [edgeLoad_sum]
  simpa only [localEnergy,Finset.sum_add_distrib,← Finset.mul_sum,faceError,faceSum] using hh

theorem density_energy_moment (β σ : ℝ) (hσ : 0 ≤ σ) (A : Finset (Face (Per c)))
    (U : Config G f) :
    (∫ V,S.density β U V*Real.exp (σ*localEnergy G A V) ∂prior G c) ≤
      (∏ e,noiseTilt G S β (8*σ*edgeLoad A e))*
      (∑ t,S.likelihood U t*Real.exp (2*σ*localEnergy G A (S.prediction U t))) := by
  apply density_exp_envelope G S β (fun e => 8*σ*edgeLoad A e) U
    (fun t => 2*σ*localEnergy G A (S.prediction U t)) _
    ((localEnergy_continuous G A).const_mul σ)
  intro t V
  have hh := mul_le_mul_of_nonneg_left (localEnergy_comparison G A V (S.prediction U t)) hσ
  simp only [mul_add,Finset.mul_sum] at hh
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

variable (μ : Measure (Config G f)) [IsProbabilityMeasure μ]

theorem pushed_energy_moment (β σ M : ℝ) (hσ : 0 ≤ σ)
    (h : S.patch.Branches S.kernel G) (A : Finset (Face (Per c)))
    (H : Config G f → ℝ) (hH : Integrable H μ) (hM : (∫ U,H U ∂μ) ≤ M)
    (hsource : ∀ U,(∑ t,S.likelihood U t*
      Real.exp (2*σ*localEnergy G A (S.prediction U t))) ≤ H U) :
    (∫ V,Real.exp (σ*localEnergy G A V) ∂pushedLaw G S μ β) ≤
      (∏ e,noiseTilt G S β (8*σ*edgeLoad A e))*M := by
  let R := ∏ e,noiseTilt G S β (8*σ*edgeLoad A e)
  have hR : 0 ≤ R := Finset.prod_nonneg (fun e _ => (noiseTilt_pos G S β _).le)
  have hF : Continuous (fun V : Config G c => Real.exp (σ*localEnergy G A V)) :=
    Real.continuous_exp.comp ((localEnergy_continuous G A).const_mul σ)
  rw [pushedLaw_integral G S μ β (S.isKernel h β) _ hF]
  have hi := (joint_observable_integrable G S μ β (S.isKernel h β) _ hF).integral_prod_left
  have hh := integral_mono hi (hH.const_mul R) (fun U =>
    (density_energy_moment G S β σ hσ A U).trans
      (mul_le_mul_of_nonneg_left (hsource U) hR))
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hM hR)

end UnifiedTheory.Clay.YangMills.ExternalBlockingEnergyMoment
