/- Small-rotation control for the actual Wilson action after arbitrary
finite elimination. The cost is proportional to the rotation distance,
not to the volume or the number of eliminated coordinates. This controls
the law; it supplies no lower bound on a nonlinear response's variation. -/
import UnifiedTheory.Clay.YangMills.WilsonRetainedLawComparison
import UnifiedTheory.Clay.YangMills.WilsonSingleLinkStaples
import UnifiedTheory.Clay.YangMills.QuaternionRotationFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonRetainedSmallRotation
noncomputable section
open MeasureTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open WilsonSingleLinkStaples WilsonBlockMarginal WilsonRetainedLawComparison
open scoped Quaternion RealInnerProductSpace

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance edgeDecidableEq : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- The exact six-staple formula gives the chord cost of changing one link. -/
theorem action_chord (β : ℝ) (x : Vertex n) (μ : Fin 4)
    (U W : Configuration (Vertex n) Q)
    (hUW : ∀ e, e ≠ selectedLink n x μ → U e = W e) :
    |orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 U -
      orientedWilsonAction (Vertex n) Q character (base n) (loops n) β 2 W| ≤
      12 * |β| * ‖(U (selectedLink n x μ) : ℍ) - (W (selectedLink n x μ) : ℍ)‖ := by
  have hu : replaceLink n Q U x μ (U (selectedLink n x μ)) = U := by
    simp [replaceLink]
  have hw : replaceLink n Q U x μ (W (selectedLink n x μ)) = W := by
    funext e
    by_cases he : e = selectedLink n x μ
    · subst e; simp [replaceLink]
    · simpa [replaceLink, Function.update_of_ne he] using hUW e he
  have h1 := action_replace n U x μ β (U (selectedLink n x μ))
  have h2 := action_replace n U x μ β (W (selectedLink n x μ))
  rw [hu] at h1
  rw [hw] at h2
  rw [h1, h2]
  have he : (β * sourceConstant n U x μ (fun _ => 1) -
      2 * β * ⟪(U (selectedLink n x μ) : ℍ), stapleSum n U x μ⟫) -
      (β * sourceConstant n U x μ (fun _ => 1) -
      2 * β * ⟪(W (selectedLink n x μ) : ℍ), stapleSum n U x μ⟫) =
      -(2 * β) * ⟪(U (selectedLink n x μ) : ℍ) -
        (W (selectedLink n x μ) : ℍ), stapleSum n U x μ⟫ := by
    rw [inner_sub_left]; ring
  rw [he, abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hi := abs_real_inner_le_norm
    ((U (selectedLink n x μ) : ℍ) - (W (selectedLink n x μ) : ℍ)) (stapleSum n U x μ)
  have hs := mul_le_mul_of_nonneg_left (stapleSum_norm_le_six n U x μ)
    (norm_nonneg ((U (selectedLink n x μ) : ℍ) - (W (selectedLink n x μ) : ℍ)))
  have hc := mul_le_mul_of_nonneg_left (hi.trans hs) (show 0 ≤ 2 * |β| by positivity)
  nlinarith

theorem splitAction_chord (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S}) (b b' : Outside (G := Q) S)
    (hb : ∀ j, j ≠ e → b j = b' j) (z : Inside (G := Q) S) :
    |WilsonBlockMarginal.splitAction n Q character β 2 S (b,z) -
      WilsonBlockMarginal.splitAction n Q character β 2 S (b',z)| ≤
      12 * |β| * ‖(b e : ℍ) - (b' e : ℍ)‖ := by
  have h := action_chord n β (WilsonIndependentBlocks.edgeCoord n e.val).1
    (WilsonIndependentBlocks.edgeCoord n e.val).2 (assemble S (b,z)) (assemble S (b',z)) (by
      intro j hj
      rw [WilsonIndependentBlocks.selected_edgeCoord] at hj
      by_cases hjs : j ∈ S
      · simp only [assemble_inside S _ j hjs]
      · simp only [assemble_outside S _ j hjs]
        exact hb ⟨j,hjs⟩ (fun he => hj (congrArg Subtype.val he)))
  simpa only [WilsonIndependentBlocks.selected_edgeCoord,
    assemble_outside S _ e.val e.property] using h

/-- Integration preserves the distance-sensitive comparison without an extra cost. -/
theorem integratedWeight_chord (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S}) (b b' : Outside (G := Q) S)
    (hb : ∀ j, j ≠ e → b j = b' j) :
    integratedWeight n Q character β 2 S b ≤
      Real.exp (12 * |β| * ‖(b e : ℍ) - (b' e : ℍ)‖) *
        integratedWeight n Q character β 2 S b' := by
  have hi (w : Outside (G := Q) S) :
      Integrable (fun z => Real.exp (-WilsonBlockMarginal.splitAction n Q character β 2 S (w,z)))
        (insideMeasure S (compactHaar Q)) :=
    (Real.continuous_exp.comp
      ((splitAction_continuous n Q character character_continuous β 2 S).comp
      (continuous_const.prodMk continuous_id)).neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hi b) ((hi b').const_mul
      (Real.exp (12 * |β| * ‖(b e : ℍ) - (b' e : ℍ)‖))) (fun z => by
    have hs := splitAction_chord n β S e b b' hb z
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl := (abs_le.mp hs).1
    linarith)
  rw [integral_const_mul] at h
  exact h

theorem evolvedAction_chord (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S}) (b b' : Outside (G := Q) S)
    (hb : ∀ j, j ≠ e → b j = b' j) :
    |evolvedAction n Q character β 2 S b - evolvedAction n Q character β 2 S b'| ≤
      12 * |β| * ‖(b e : ℍ) - (b' e : ℍ)‖ := by
  have h1 := Real.log_le_log (integratedWeight_positive n Q character character_continuous β 2 S b)
    (integratedWeight_chord n β S e b b' hb)
  have h2 := Real.log_le_log (integratedWeight_positive n Q character character_continuous β 2 S b')
    (integratedWeight_chord n β S e b' b (fun j hj => (hb j hj).symm))
  rw [norm_sub_rev (b' e : ℍ)] at h2
  rw [Real.log_mul (Real.exp_ne_zero _)
    (integratedWeight_positive n Q character character_continuous β 2 S b').ne', Real.log_exp] at h1
  rw [Real.log_mul (Real.exp_ne_zero _)
    (integratedWeight_positive n Q character character_continuous β 2 S b).ne', Real.log_exp] at h2
  change |-Real.log (integratedWeight n Q character β 2 S b) -
    -Real.log (integratedWeight n Q character β 2 S b')| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem linkAction_chord (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e) (q q' : Q) :
    |linkSplitAction n Q character β 2 S e (r,q) -
      linkSplitAction n Q character β 2 S e (r,q')| ≤ 12 * |β| * ‖(q : ℍ) - (q' : ℍ)‖ := by
  have h := evolvedAction_chord n β S e (SingleCoordinateProduct.assemble e (r,q))
    (SingleCoordinateProduct.assemble e (r,q')) (by
      intro j hj; simp only [SingleCoordinateProduct.assemble_other e j hj])
  simpa only [SingleCoordinateProduct.assemble_self] using h

/-- The same conditional normalizer occurs on both sides, so it cancels. -/
theorem linkDensity_chord (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e) (q q' : Q) :
    linkDensity n Q character β 2 S e r q ≤
      Real.exp (12 * |β| * ‖(q : ℍ) - (q' : ℍ)‖) * linkDensity n Q character β 2 S e r q' := by
  have hz := CompactGibbsContinuity.partition_positive (compactHaar Q)
    (fun q => linkSplitAction n Q character β 2 S e (r,q))
    ((linkSplitAction_continuous n Q character character_continuous β 2 S e).comp
      (continuous_const.prodMk continuous_id))
  unfold linkDensity
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hz.le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (abs_le.mp (linkAction_chord n β S e r q q')).1
  linarith

omit n [NeZero n] [Fact (1 < n)] in
theorem rotation_chord (q u : Q) : ‖((q*u : Q) : ℍ) - (u : ℍ)‖ = ‖(q : ℍ)-1‖ := by
  change ‖(q : ℍ)*(u : ℍ)-(u : ℍ)‖ = _
  rw [show (q : ℍ)*(u : ℍ)-(u : ℍ) = ((q : ℍ)-1)*(u : ℍ) by noncomm_ring,
    norm_mul, CStarRing.norm_of_mem_unitary u.property, mul_one]

/-- At angular scale 1/(1+beta), the comparison constant is independent of beta. -/
theorem linkDensity_small_rotation (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e)
    (t : ℝ) (ht : |β| * |t| ≤ 1) (a : Fin 3) (q : Q) :
    linkDensity n Q character β 2 S e r (QuaternionRotationFrame.rotation t a * q) ≤
      Real.exp 24 * linkDensity n Q character β 2 S e r q := by
  have h := linkDensity_chord n β S e r (QuaternionRotationFrame.rotation t a * q) q
  rw [rotation_chord] at h
  have hd := mul_le_mul_of_nonneg_left (QuaternionRotationFrame.distance_le t a) (abs_nonneg β)
  have he : Real.exp (12 * |β| * ‖((QuaternionRotationFrame.rotation t a : Q) : ℍ)-1‖) ≤
      Real.exp 24 := Real.exp_le_exp.mpr (by nlinarith)
  have hz := CompactGibbsContinuity.partition_positive (compactHaar Q)
    (fun q => linkSplitAction n Q character β 2 S e (r,q))
    ((linkSplitAction_continuous n Q character character_continuous β 2 S e).comp
      (continuous_const.prodMk continuous_id))
  exact h.trans (mul_le_mul_of_nonneg_right he (div_nonneg (Real.exp_pos _).le hz.le))

omit [Fact (1 < n)] in
theorem linkLaw_integral (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e) (F : Q → ℝ) :
    (∫ q, F q ∂linkLaw n Q character β 2 S e r) =
      ∫ q, linkDensity n Q character β 2 S e r q * F q ∂compactHaar Q := by
  have hA : Continuous (fun q : Q => linkSplitAction n Q character β 2 S e (r,q)) :=
    (linkSplitAction_continuous n Q character character_continuous β 2 S e).comp
      (continuous_const.prodMk continuous_id)
  have hp : Continuous (linkDensity n Q character β 2 S e r) :=
    (Real.continuous_exp.comp hA.neg).div_const _
  rw [linkLaw_eq_withDensity n Q character character_continuous β 2 S e r,
    integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hz := CompactGibbsContinuity.partition_positive (compactHaar Q) _ hA
  have hpn (q : Q) : 0 ≤ linkDensity n Q character β 2 S e r q :=
    div_nonneg (Real.exp_pos _).le hz.le
  simp only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul]

/-- Quasi-invariance under the true conditional retained-link law. -/
theorem rotated_integral_le (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e) (g : Q)
    (F : Q → ℝ) (hF : Continuous F) (hF0 : ∀ q, 0 ≤ F q) :
    (∫ q, F (g*q) ∂linkLaw n Q character β 2 S e r) ≤
      Real.exp (12 * |β| * ‖(g : ℍ)-1‖) * (∫ q, F q ∂linkLaw n Q character β 2 S e r) := by
  let p := linkDensity n Q character β 2 S e r
  have hp : Continuous p :=
    (Real.continuous_exp.comp
      (((linkSplitAction_continuous n Q character character_continuous β 2 S e).comp
        (continuous_const.prodMk continuous_id)).neg)).div_const _
  have he := integral_mul_left_eq_self (μ := compactHaar Q) (fun q => p (g⁻¹*q)*F q) g
  simp only [inv_mul_cancel_left] at he
  rw [linkLaw_integral, linkLaw_integral, ← integral_const_mul]
  change (∫ q, p q * F (g*q) ∂compactHaar Q) ≤ _
  rw [he]
  apply integral_mono
    (CompactDensityEntropy.continuous_integrable _ _
      ((hp.comp (continuous_const.mul continuous_id)).mul hF))
    (CompactDensityEntropy.continuous_integrable _ _ (continuous_const.mul (hp.mul hF)))
  intro q
  have h := linkDensity_chord n β S e r (g⁻¹*q) q
  rw [rotation_chord] at h
  have hi : ‖((g⁻¹ : Q) : ℍ)-1‖ = ‖(g : ℍ)-1‖ := by
    change ‖star (g : ℍ)-(1 : ℍ)‖ = _
    simpa only [star_sub, star_one] using norm_star ((g : ℍ)-1)
  rw [hi] at h
  have hm := mul_le_mul_of_nonneg_right h (hF0 q)
  dsimp only [p] at *
  simpa only [mul_assoc] using hm

/-- The finite difference of any continuous, possibly nonlinear response is
paid for by its variance under the actual evolved conditional law. -/
theorem rotation_energy_le_variance (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e) (g : Q)
    (f : Q → ℝ) (hf : Continuous f) :
    (∫ q, (f (g*q)-f q)^2 ∂linkLaw n Q character β 2 S e r) ≤
      2*(Real.exp (12 * |β| * ‖(g : ℍ)-1‖)+1)*
        ProbabilityTheory.variance f (linkLaw n Q character β 2 S e r) := by
  let μ := linkLaw n Q character β 2 S e r
  letI : IsProbabilityMeasure μ := linkLaw_probability n Q character character_continuous β 2 S e r
  let m := ∫ q, f q ∂μ
  let F := fun q => (f q-m)^2
  have hF : Continuous F := (hf.sub continuous_const).pow 2
  have hv : (∫ q, F q ∂μ) = ProbabilityTheory.variance f μ := by
    rw [ProbabilityTheory.variance_eq_integral hf.measurable.aemeasurable]
  have hs := rotated_integral_le n β S e r g F hF (fun q => sq_nonneg (f q-m))
  have hi1 := CompactDensityEntropy.continuous_integrable μ (fun q => 2*F (g*q))
    (continuous_const.mul (hF.comp (continuous_const.mul continuous_id)))
  have hi2 := CompactDensityEntropy.continuous_integrable μ (fun q => 2*F q)
    (continuous_const.mul hF)
  have hc := integral_mono
    (CompactDensityEntropy.continuous_integrable μ _
      (((hf.comp (continuous_const.mul continuous_id)).sub hf).pow 2))
    (hi1.add hi2) (fun q => show (f (g*q)-f q)^2 ≤ 2*F (g*q)+2*F q by
      dsimp only [F]; nlinarith [sq_nonneg (f (g*q)+f q-2*m)])
  have he := integral_add hi1 hi2
  simp only [Pi.add_apply] at he hc
  rw [he, integral_const_mul, integral_const_mul, hv] at hc
  change (∫ q, F (g*q) ∂μ) ≤ _ at hs
  rw [hv] at hs
  simp only [Function.comp_apply, Pi.mul_apply, id_eq] at hc
  change (∫ q, (f (g*q)-f q)^2 ∂μ) ≤ 2*(Real.exp (12 * |β| * ‖(g : ℍ)-1‖)+1)*
    ProbabilityTheory.variance f μ
  nlinarith

theorem small_rotation_energy (β : ℝ) (S : Finset (Edge (Vertex n)))
    (e : {e : Edge (Vertex n) // e ∉ S})
    (r : SingleCoordinateProduct.Outside (G := Q) e)
    (t : ℝ) (ht : |β| * |t| ≤ 1) (a : Fin 3) (f : Q → ℝ) (hf : Continuous f) :
    (∫ q, (f (QuaternionRotationFrame.rotation t a*q)-f q)^2 ∂linkLaw n Q character β 2 S e r) ≤
      2*(Real.exp 24+1)*ProbabilityTheory.variance f (linkLaw n Q character β 2 S e r) := by
  have hd := mul_le_mul_of_nonneg_left (QuaternionRotationFrame.distance_le t a) (abs_nonneg β)
  have he : Real.exp (12 * |β| * ‖((QuaternionRotationFrame.rotation t a : Q) : ℍ)-1‖) ≤
      Real.exp 24 := Real.exp_le_exp.mpr (by nlinarith)
  exact (rotation_energy_le_variance n β S e r _ f hf).trans
    (mul_le_mul_of_nonneg_right (by linarith :
      2*(Real.exp (12 * |β| * ‖((QuaternionRotationFrame.rotation t a : Q) : ℍ)-1‖)+1) ≤
        2*(Real.exp 24+1)) (ProbabilityTheory.variance_nonneg _ _))

end
end UnifiedTheory.Clay.YangMills.WilsonRetainedSmallRotation
