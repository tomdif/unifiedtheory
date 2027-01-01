/-
At fixed volume the `SU(2)` gap closes at weak coupling.

If `T` has ground state `ω` with eigenvalue `Λ` and `F` is odd under a symmetry, then `F ω` is
orthogonal to `ω`, and `Λ F ω - T (F ω) = ∫ K(x,y) (F x - F y) ω y dy` is small as soon as one
step hardly moves `F`. So `T` has a second eigenvalue close to `Λ`, unless `F ω` itself is small.
For `SU(2)` three trace readings cannot all be small, which rules out the last case.
-/
import UnifiedTheory.Audit.WilsonOneBoxWeak

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace ComplexConjugate

section closing
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

local notation "τ" => CompactKernelOperator.operator μ K
local notation "σ" => CompactKernelOperator.smoothing μ K

/-- Class of a continuous function in `L²`. -/
def emb (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℂ)) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ f

lemma emb_ae (f : C(X, ℂ)) : emb μ f =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ f

lemma emb_inner (f h : C(X, ℂ)) : inner ℂ (emb μ f) (emb μ h) = ∫ x, h x * conj (f x) ∂μ :=
  ContinuousMap.inner_toLp μ f h

lemma emb_norm_sq (f : C(X, ℂ)) : ‖emb μ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (emb μ f)
  rw [emb_inner] at h
  have h2 : ∀ x, f x * conj (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h2] at h
  rw [integral_complex_ofReal] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact h.symm

lemma emb_mono {f h : C(X, ℂ)} (H : ∀ x, ‖f x‖ ≤ ‖h x‖) : ‖emb μ f‖ ≤ ‖emb μ h‖ :=
  Lp.norm_le_norm_of_ae_le (by
    filter_upwards [emb_ae (μ := μ) f, emb_ae (μ := μ) h] with x h1 h2
    rw [h1, h2]; exact H x)

lemma emb_const (c : ℂ) : ‖emb μ (ContinuousMap.const X c)‖ ≤ ‖c‖ := by
  have h := emb_norm_sq (μ := μ) (ContinuousMap.const X c)
  simp only [ContinuousMap.const_apply, integral_const, probReal_univ, one_smul] at h
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h)

lemma op_emb (f : C(X, ℂ)) : τ (emb μ f) = emb μ (σ (emb μ f)) := rfl

lemma smooth_emb (f : C(X, ℂ)) (x : X) : σ (emb μ f) x = ∫ y, (K (x, y) : ℂ) * f y ∂μ :=
  CompactKernelOperator.smoothing_continuous_input μ K f x

lemma int_c {f : X → ℂ} (hf : Continuous f) : Integrable f μ := integrable_of_cont μ hf
lemma int_r {f : X → ℝ} (hf : Continuous f) : Integrable f μ := integrable_of_cont μ hf

lemma row_cont (x : X) : Continuous fun y => K (x, y) :=
  K.continuous.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1600000 in
/-- **A gap forces the readings to be small or to move.** -/
theorem gap_obstruction (h0 : ∀ p, 0 ≤ K p) {F : Fin 3 → X → ℝ} (hF : ∀ i, Continuous (F i))
    {m δ₀ δ θ D ε : ℝ} (hm : 0 < m) (hδ₀ : 0 < δ₀) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hD0 : 0 ≤ D)
    (hε : 0 ≤ ε)
    (hD : ∀ i u v, |F i u - F i v| ≤ D)
    (hεI : ε ≤ θ * ∫ x, ∫ y, K (x, y) ∂μ ∂μ)
    (hfar : ∀ i u v, δ ≤ |F i u - F i v| → K (u, v) ≤ ε)
    (hnear : ∀ u, (∀ i, |F i u| < δ₀) → ∀ v, K (u, v) ≤ ε)
    (hflip : ∀ i, ∃ C : X → X, Continuous C ∧ MeasurePreserving C μ μ ∧
      (∀ u v, K (C u, C v) = K (u, v)) ∧ ∀ u, F i (C u) = - F i u)
    (hgap : HasGap τ m) :
    δ₀ ^ 2 * (1 - (3 * θ) ^ 2) ≤ 3 * ((3 * δ + 3 * D * θ) / (1 - Real.exp (-m))) ^ 2 := by
  obtain ⟨Ω, hΩ, Λ, hΛ, hT, hg⟩ := hgap
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by simpa [hq] using hm
  have hΛc : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  -- continuous ground state
  set ω : C(X, ℂ) := (Λ : ℂ)⁻¹ • σ Ω with hωd
  have hω : emb μ ω = Ω := by
    have h1 : emb μ ω = (Λ : ℂ)⁻¹ • τ Ω := by
      rw [hωd]; exact map_smul (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) _ _
    rw [h1, hT, inv_smul_smul₀ hΛc]
  have eig : ∀ x, ∫ y, (K (x, y) : ℂ) * ω y ∂μ = Λ * ω x := fun x => by
    rw [← smooth_emb, hω, hωd, ContinuousMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hΛc]
  have hω1 : ∫ x, ‖ω x‖ ^ 2 ∂μ = 1 := by rw [← emb_norm_sq, hω, hΩ, one_pow]
  have hωn : Continuous fun x => ‖ω x‖ := ω.continuous.norm
  have hωL : ∫ x, ‖ω x‖ ∂μ ≤ 1 := by
    have h1 : ∫ x, ‖ω x‖ ∂μ ≤ ∫ x, (1/2 + 1/2 * ‖ω x‖ ^ 2) ∂μ :=
      integral_mono (int_r hωn) (int_r (by fun_prop))
        fun x => by simp only; nlinarith [sq_nonneg (‖ω x‖ - 1)]
    rw [integral_add (integrable_const _) (int_r (by fun_prop)), integral_const_mul, hω1] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  -- crude operator bound
  have hop : ∀ f, ‖τ f‖ ≤ 3 * Λ * ‖f‖ := fun f => by
    set c := inner ℂ Ω f with hc
    have hcf : ‖c‖ ≤ ‖f‖ := by simpa [hΩ] using norm_inner_le_norm (𝕜 := ℂ) Ω f
    have horth : inner ℂ Ω (f - c • Ω) = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]; simp [hc]
    have h1 := hg _ horth
    have h2 : ‖f - c • Ω‖ ≤ 2 * ‖f‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hΩ]; linarith
    have h3 : τ f = c • (Λ : ℂ) • Ω + τ (f - c • Ω) := by rw [map_sub, map_smul, hT]; abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hΩ, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
    have h4 : q * Λ * ‖f - c • Ω‖ ≤ 1 * Λ * (2 * ‖f‖) := by gcongr
    have h5 : ‖c‖ * (Λ * 1) ≤ ‖f‖ * (Λ * 1) := by gcongr
    linarith
  -- lower bound for the eigenvalue
  have hI : ∫ x, ∫ y, K (x, y) ∂μ ∂μ ≤ 3 * Λ := by
    set e : C(X, ℂ) := ContinuousMap.const X 1 with he
    have h1 : inner ℂ (emb μ e) (τ (emb μ e)) = ((∫ x, ∫ y, K (x, y) ∂μ ∂μ : ℝ) : ℂ) := by
      rw [op_emb, emb_inner, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smooth_emb, he, ContinuousMap.const_apply, map_one, mul_one]
      exact integral_complex_ofReal
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (emb μ e) (τ (emb μ e))
    rw [h1, Complex.norm_real] at h2
    have h3 : ‖emb μ e‖ ≤ 1 := by simpa using emb_const (μ := μ) (1 : ℂ)
    have h4 := hop (emb μ e)
    have h5 : ‖emb μ e‖ * ‖τ (emb μ e)‖ ≤ 1 * (3 * Λ * 1) := by
      gcongr
      exact h4.trans (by gcongr)
    linarith [le_abs_self (∫ x, ∫ y, K (x, y) ∂μ ∂μ), Real.norm_eq_abs (∫ x, ∫ y, K (x, y) ∂μ ∂μ)]
  have hεΛ : ε ≤ 3 * θ * Λ := by nlinarith
  -- odd readings are orthogonal to the ground state
  let f : Fin 3 → C(X, ℂ) := fun i =>
    ⟨fun x => (F i x : ℂ) * ω x, (Complex.continuous_ofReal.comp (hF i)).mul ω.continuous⟩
  have hodd : ∀ i, inner ℂ Ω (emb μ (f i)) = 0 := fun i => by
    obtain ⟨C, hC, hCm, hCK, hCF⟩ := hflip i
    have hpre : ∀ {G : X → ℂ}, Continuous G → ∫ y, G (C y) ∂μ = ∫ y, G y ∂μ := fun {G} hG => by
      conv_rhs => rw [← hCm.map_eq]
      rw [integral_map hCm.measurable.aemeasurable hG.aestronglyMeasurable]
    let ω' : C(X, ℂ) := ω.comp ⟨C, hC⟩
    have hT' : τ (emb μ ω') = (Λ : ℂ) • emb μ ω' := by
      have h1 : σ (emb μ ω') = (Λ : ℂ) • ω' := by
        ext x
        rw [smooth_emb, ContinuousMap.smul_apply, smul_eq_mul]
        change _ = Λ * ω (C x)
        rw [← eig, ← hpre (G := fun y => (K (C x, y) : ℂ) * ω y)
          ((Complex.continuous_ofReal.comp (row_cont _)).mul ω.continuous)]
        simp only [hCK]; rfl
      rw [op_emb, h1]
      exact map_smul (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) _ _
    set c := inner ℂ Ω (emb μ ω') with hc
    have horth : inner ℂ Ω (emb μ ω' - c • Ω) = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]; simp [hc]
    have h2 := hg _ horth
    have h3 : τ (emb μ ω' - c • Ω) = (Λ : ℂ) • (emb μ ω' - c • Ω) := by
      rw [map_sub, map_smul, hT, hT', smul_sub, smul_comm c]
    rw [h3, norm_smul, Complex.norm_real, Real.norm_of_nonneg hΛ.le] at h2
    have h4 : ‖emb μ ω' - c • Ω‖ = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith [mul_pos (mul_pos hΛ (sub_pos.mpr hq1)) hpos]
    have h5 : emb μ ω' = emb μ (c • ω) := by
      rw [sub_eq_zero.mp (norm_eq_zero.mp h4), ← hω]
      exact (map_smul (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) _ _).symm
    have h6 : ω' =ᵐ[μ] (c • ω : C(X, ℂ)) := by
      have a1 := emb_ae (μ := μ) ω'
      rw [h5] at a1
      exact a1.symm.trans (emb_ae _)
    rw [← hω, emb_inner]
    set J := ∫ x, f i x * conj (ω x) ∂μ with hJ
    have h7 : J = - ((Complex.normSq c : ℝ) : ℂ) * J := by
      calc J = ∫ x, f i (C x) * conj (ω (C x)) ∂μ :=
            (hpre (G := fun x => f i x * conj (ω x))
              ((f i).continuous.mul (Complex.continuous_conj.comp ω.continuous))).symm
        _ = ∫ x, - ((Complex.normSq c : ℝ) : ℂ) * (f i x * conj (ω x)) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [h6] with x hx
            have hx' : ω (C x) = c * ω x := hx
            change ((F i (C x) : ℝ) : ℂ) * ω (C x) * conj (ω (C x)) =
              _ * ((F i x : ℂ) * ω x * conj (ω x))
            rw [hx', hCF, map_mul, Complex.normSq_eq_conj_mul_self]
            push_cast; ring
        _ = _ := integral_const_mul _ _
    have h8 : ((1 + Complex.normSq c : ℝ) : ℂ) * J = 0 := by push_cast; linear_combination h7
    refine (mul_eq_zero.mp h8).resolve_left ?_
    have := Complex.normSq_nonneg c
    exact_mod_cast (by linarith : (0:ℝ) < 1 + Complex.normSq c).ne'
  -- one step hardly moves the readings
  have hsmall : ∀ i, ‖emb μ (f i)‖ ≤ (3 * δ + 3 * D * θ) / (1 - q) := fun i => by
    let a : C(X, ℂ) := ⟨fun x => ((‖ω x‖ : ℝ) : ℂ), Complex.continuous_ofReal.comp hωn⟩
    let h : C(X, ℂ) := (Λ : ℂ) • f i - σ (emb μ (f i))
    let b : C(X, ℂ) := (δ : ℂ) • σ (emb μ a) + ContinuousMap.const X ((D * ε : ℝ) : ℂ)
    have ha : ‖emb μ a‖ ≤ 1 := by
      rw [← hΩ, ← hω]; exact emb_mono fun x => by simp [a]
    have hb : ∀ x, ‖h x‖ ≤ ‖b x‖ := fun x => by
      have hS : σ (emb μ a) x = ((∫ y, K (x, y) * ‖ω y‖ ∂μ : ℝ) : ℂ) := by
        rw [smooth_emb, ← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [a]
      have hS0 : 0 ≤ ∫ y, K (x, y) * ‖ω y‖ ∂μ :=
        integral_nonneg fun y => mul_nonneg (h0 _) (norm_nonneg _)
      have hbx : ‖b x‖ = δ * (∫ y, K (x, y) * ‖ω y‖ ∂μ) + D * ε := by
        have : b x = ((δ * (∫ y, K (x, y) * ‖ω y‖ ∂μ) + D * ε : ℝ) : ℂ) := by
          change (δ : ℂ) * σ (emb μ a) x + ((D * ε : ℝ) : ℂ) = _
          rw [hS]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have c1 : Continuous fun y => (K (x, y) : ℂ) := Complex.continuous_ofReal.comp (row_cont x)
      have c2 : Continuous fun y => (F i y : ℂ) := Complex.continuous_ofReal.comp (hF i)
      have hhx : h x = ∫ y, (K (x, y) : ℂ) * ((F i x : ℂ) - F i y) * ω y ∂μ := by
        change (Λ : ℂ) * ((F i x : ℂ) * ω x) - σ (emb μ (f i)) x = _
        rw [smooth_emb, show (Λ : ℂ) * ((F i x : ℂ) * ω x) = (F i x : ℂ) * (Λ * ω x) by ring,
          ← eig, ← integral_const_mul]
        refine (integral_sub (μ := μ) (f := fun y => (F i x : ℂ) * ((K (x, y) : ℂ) * ω y))
          (g := fun y => (K (x, y) : ℂ) * ((F i y : ℂ) * ω y))
          (int_c (by fun_prop)) (int_c (by fun_prop))).symm.trans ?_
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only; ring
      rw [hbx, hhx]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ y, ‖(K (x, y) : ℂ) * ((F i x : ℂ) - F i y) * ω y‖
          ≤ δ * (K (x, y) * ‖ω y‖) + D * ε * ‖ω y‖ := fun y => by
        rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (h0 _), Real.norm_eq_abs]
        have hK := h0 (x, y)
        have key : K (x, y) * |F i x - F i y| ≤ δ * K (x, y) + D * ε := by
          rcases le_or_gt δ |F i x - F i y| with hc | hc
          · have := mul_le_mul (hfar i x y hc) (hD i x y) (abs_nonneg _) hε
            nlinarith [mul_nonneg hδ hK]
          · nlinarith [mul_le_mul_of_nonneg_left hc.le hK, mul_nonneg hD0 hε]
        nlinarith [mul_le_mul_of_nonneg_right key (norm_nonneg (ω y))]
      have ck := row_cont (K := K) x
      refine (integral_mono (int_r (by fun_prop)) (int_r (by fun_prop)) hpt).trans ?_
      rw [integral_add (int_r (by fun_prop)) (int_r (by fun_prop)), integral_const_mul,
        integral_const_mul]
      have := mul_le_mul_of_nonneg_left hωL (mul_nonneg hD0 hε)
      linarith
    have hh : ‖emb μ h‖ ≤ δ * (3 * Λ) + D * ε := by
      refine (emb_mono hb).trans ?_
      have h1 : emb μ b = (δ : ℂ) • τ (emb μ a) + emb μ (ContinuousMap.const X ((D * ε : ℝ) : ℂ)) := by
        change ContinuousMap.toLp (E := ℂ) 2 μ ℂ _ = _
        rw [map_add, map_smul]; rfl
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have h2 := emb_const (μ := μ) ((D * ε : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hD0 hε)] at h2
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
      have h3 : ‖τ (emb μ a)‖ ≤ 3 * Λ :=
        (hop _).trans (by nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3 * Λ)])
      have := mul_le_mul_of_nonneg_left h3 hδ
      linarith
    have h1 : (Λ : ℂ) • emb μ (f i) = emb μ h + τ (emb μ (f i)) := by
      have : emb μ h = (Λ : ℂ) • emb μ (f i) - τ (emb μ (f i)) := by
        change ContinuousMap.toLp (E := ℂ) 2 μ ℂ _ = _
        rw [map_sub, map_smul]; rfl
      rw [this, sub_add_cancel]
    have h2 := norm_add_le (emb μ h) (τ (emb μ (f i)))
    rw [← h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg hΛ.le] at h2
    have h3 := hg _ (hodd i)
    rw [le_div_iff₀ (by linarith)]
    refine le_of_mul_le_mul_left ?_ hΛ
    have h4 := mul_le_mul_of_nonneg_left hεΛ hD0
    nlinarith
  -- the readings are not all small
  have hpt : ∀ x, δ₀ ^ 2 * ‖ω x‖ ^ 2 ≤ ∑ i, ‖f i x‖ ^ 2 + δ₀ ^ 2 * (3 * θ) ^ 2 := fun x => by
    have hfi : ∀ i, ‖f i x‖ ^ 2 = |F i x| ^ 2 * ‖ω x‖ ^ 2 := fun i => by
      change ‖(F i x : ℂ) * ω x‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hx : ∀ i, |F i x| < δ₀
    · have h1 : ‖ω x‖ ≤ 3 * θ := by
        have h2 : Λ * ‖ω x‖ ≤ ε := by
          have h3 : Λ * ‖ω x‖ = ‖∫ y, (K (x, y) : ℂ) * ω y ∂μ‖ := by
            rw [eig, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
          rw [h3]
          refine (norm_integral_le_integral_norm _).trans ?_
          have c1 : Continuous fun y => (K (x, y) : ℂ) :=
            Complex.continuous_ofReal.comp (row_cont x)
          have h4 := integral_mono (μ := μ) (f := fun y => ‖(K (x, y) : ℂ) * ω y‖)
            (g := fun y => ε * ‖ω y‖) (int_r (by fun_prop)) (int_r (by fun_prop)) (fun y => by
              simp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 _)]
              exact mul_le_mul_of_nonneg_right (hnear x hx y) (norm_nonneg _))
          rw [integral_const_mul] at h4
          exact h4.trans (mul_le_of_le_one_right hε hωL)
        refine le_of_mul_le_mul_left ?_ hΛ
        linarith
      have h5 : ‖ω x‖ ^ 2 ≤ (3 * θ) ^ 2 := by gcongr
      have h6 : 0 ≤ ∑ i, ‖f i x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg δ₀)]
    · push_neg at hx
      obtain ⟨i, hi⟩ := hx
      have h1 : δ₀ ^ 2 * ‖ω x‖ ^ 2 ≤ ‖f i x‖ ^ 2 := by rw [hfi]; gcongr
      have h2 := Finset.single_le_sum (f := fun i => ‖f i x‖ ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
      simp only at h2
      nlinarith [mul_nonneg (sq_nonneg δ₀) (sq_nonneg (3 * θ))]
  have cf : ∀ i, Continuous fun x => ‖f i x‖ ^ 2 := fun i => (f i).continuous.norm.pow 2
  have csum : Continuous fun x => ∑ i, ‖f i x‖ ^ 2 := continuous_finset_sum _ fun i _ => cf i
  have hint := integral_mono (μ := μ) (f := fun x => δ₀ ^ 2 * ‖ω x‖ ^ 2)
    (g := fun x => ∑ i, ‖f i x‖ ^ 2 + δ₀ ^ 2 * (3 * θ) ^ 2) (int_r (by fun_prop))
    (int_r (csum.add continuous_const)) hpt
  rw [integral_const_mul, hω1, integral_add (int_r csum)
    (integrable_const _), integral_finset_sum _ fun i _ => int_r (cf i)] at hint
  simp_rw [← emb_norm_sq] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hs : ∑ i, ‖emb μ (f i)‖ ^ 2 ≤ ∑ _i : Fin 3, ((3 * δ + 3 * D * θ) / (1 - q)) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have := hsmall i
      gcongr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  linarith

end closing

lemma HasGap.mono {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    {m m' : ℝ} (h : HasGap T m) (hm : m' ≤ m) : HasGap T m' := by
  obtain ⟨Ω, h1, Λ, h2, h3, h4⟩ := h
  refine ⟨Ω, h1, Λ, h2, h3, fun f hf => (h4 f hf).trans ?_⟩
  have := Real.exp_le_exp.mpr (neg_le_neg hm)
  gcongr

namespace SU2
open SU2QuaternionEquivalence
section slice
variable (a : ℕ)

lemma chi_ge (A : SU2) : -2 ≤ chi defining A := by
  have := chi_le (z * A)
  rw [chi_z_mul] at this
  linarith

lemma F_diff (i : Fin 3) (u v : Slice a) : |F a i u - F a i v| ≤ 4 := by
  have key : ∀ A B : SU2, |chi defining A - chi defining B| ≤ 4 := fun A B => by
    rw [abs_le]
    constructor <;> linarith [chi_le A, chi_le B, chi_ge A, chi_ge B]
  fin_cases i
  · exact key _ _
  · exact key _ _
  · exact key _ _

lemma flip_continuous (c : Sp a a a × Fin 3 → SU2) : Continuous (flip a c) := by
  unfold flip; fun_prop

/-- Total mass of the normalized kernel. -/
lemma mass_lower {η : ℝ} (hη : 0 < η) : ∃ c > 0, ∀ β, 0 ≤ β → c * Real.exp (-(β * η)) ≤
    ∫ u, ∫ v, nK a β (u, v) ∂(sliceMeasure (Sp a a a) SU2) ∂(sliceMeasure (Sp a a a) SU2) := by
  obtain ⟨c, hc, h⟩ := cyc_lower a 0 hη
  refine ⟨c, hc, fun β hβ => (h β hβ).trans ?_⟩
  rw [cyc_eq (sliceMeasure (Sp a a a) SU2) (nK_symm a hβ) 0]
  have hKc := (nK a β).continuous
  have hc2 : Continuous fun u => ∫ v, nK a β (u, v) ∂(sliceMeasure (Sp a a a) SU2) :=
    continuous_parametric_integral_of_continuous (f := fun u v => nK a β (u, v))
      (by simpa [Function.uncurry_def] using hKc) isCompact_univ |> fun h => by simpa using h
  have key : ∀ u, steps (sliceMeasure (Sp a a a) SU2) (nK a β) 0 u u
      ≤ ∫ v, nK a β (u, v) ∂(sliceMeasure (Sp a a a) SU2) := fun u => by
    have hr := row_cont (K := nK a β) u
    rw [← integral_preserving (measurePreserving_eval
      (fun _ : Fin (0+1) => sliceMeasure (Sp a a a) SU2) 0) hr]
    unfold steps
    refine integral_mono (integrable_of_cont _ (stepF_continuous _ 0 u u))
      (integrable_of_cont _ (hr.comp (continuous_apply 0))) fun x => ?_
    simp only [stepF, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact mul_le_of_le_one_right (nK_nonneg a β _) (nK_le_one a hβ _)
  refine integral_mono_of_nonneg (Eventually.of_forall fun u => ?_)
    (integrable_of_cont _ hc2) (Eventually.of_forall key)
  exact integral_nonneg fun x => stepF_nonneg (nK_nonneg a β) (nK_le_one a hβ) 0 u u x

/-- **At fixed volume the gap closes at weak coupling.** -/
theorem slice_gap_closes {m : ℝ} (hm : 0 < m) : ∀ᶠ β in atTop,
    ¬ HasGap (transfer defining chi_defining_continuous β (st a)) m := by
  set q := 1 - Real.exp (-m) with hq
  have hq0 : 0 < q := by rw [hq, sub_pos]; simpa using hm
  have hq1 : q < 1 := by rw [hq]; linarith [Real.exp_pos (-m)]
  obtain ⟨δ₀, hδ₀, η₁, hη₁, near⟩ := near_floor a
  set δ := δ₀ * q / 40 with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨η₂, hη₂, far⟩ := far_floor a hδp
  set θ := min (1/6) (δ / 4) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  set η := min η₁ η₂ with hη
  have hη0 : 0 < η := lt_min hη₁ hη₂
  obtain ⟨c, hc, low⟩ := mass_lower a (half_pos hη0)
  have hlim : Tendsto (fun β : ℝ => Real.exp (-(β * (η/2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (half_pos hη0))
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < θ * c by positivity)),
    eventually_ge_atTop (0:ℝ)] with β hβ1 hβ hgap
  set E := Real.exp (12 * β * nl a) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hkn : ∀ p, kernC defining chi_defining_continuous β (st a) p = E * nK a β p := fun p => by
    change kern defining β (st a) p.1 p.2 = E * (Real.exp (-(12 * β * nl a)) * _)
    rw [← mul_assoc, hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  set e := Real.exp (-(β * η)) with he
  have hle : ∀ (u v : Slice a), (∀ k, η ≤ step1 a ((u, v), k)) →
      kernC defining chi_defining_continuous β (st a) (u, v) ≤ E * e := fun u v h => by
    rw [hkn]; exact mul_le_mul_of_nonneg_left (nK_le a hβ h) hE0.le
  have hratio : E * e ≤ θ * ∫ u, ∫ v, kernC defining chi_defining_continuous β (st a) (u, v)
      ∂(sliceMeasure (Sp a a a) SU2) ∂(sliceMeasure (Sp a a a) SU2) := by
    simp_rw [hkn, integral_const_mul]
    have h1 := low β hβ
    have h2 : e = Real.exp (-(β * (η/2))) * Real.exp (-(β * (η/2))) := by
      rw [he, ← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right hβ1.le (Real.exp_pos (-(β * (η/2)))).le
    rw [← h2] at h3
    have h4 : e ≤ θ * ∫ u, ∫ v, nK a β (u, v) ∂(sliceMeasure (Sp a a a) SU2)
        ∂(sliceMeasure (Sp a a a) SU2) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hθ0.le]
    nlinarith [mul_le_mul_of_nonneg_left h4 hE0.le]
  have hb := gap_obstruction (μ := sliceMeasure (Sp a a a) SU2)
    (K := kernC defining chi_defining_continuous β (st a))
    (fun p => by rw [hkn]; exact mul_nonneg hE0.le (nK_nonneg a β p))
    (F := F a) (F_continuous a) hm hδ₀ hδp.le hθ0.le (by norm_num : (0:ℝ) ≤ 4)
    (by positivity) (F_diff a) hratio
    (fun i u v h => hle u v fun k => (min_le_right _ _).trans (far i u v k h))
    (fun u h v => hle u v fun k => (min_le_left _ _).trans (near u v k h))
    (fun i => by
      fin_cases i
      · exact ⟨flip a (c1 a), flip_continuous a _, flip_preserving a _,
          kern_flip (c1_central a) (c1_flat a) β,
          fun u => by change chi defining (P a _) = - chi defining (P a u); rw [P_c1, chi_z_mul]⟩
      · exact ⟨flip a (c2 a), flip_continuous a _, flip_preserving a _,
          kern_flip (c2_central a) (c2_flat a) β,
          fun u => by change chi defining (Q a _) = - chi defining (Q a u); rw [Q_c2, chi_z_mul]⟩
      · exact ⟨flip a (c1 a), flip_continuous a _, flip_preserving a _,
          kern_flip (c1_central a) (c1_flat a) β, fun u => by
            change chi defining (P a _ * Q a _) = - chi defining (P a u * Q a u)
            rw [P_c1, Q_c1, mul_assoc, chi_z_mul]⟩)
    hgap
  rw [← hq] at hb
  have h1 : (3 * δ + 3 * 4 * θ) / q ≤ 6 * δ₀ / 40 := by
    rw [div_le_iff₀ hq0]
    have := min_le_right (1/6 : ℝ) (δ / 4)
    rw [← hθ] at this
    have h2 : 6 * δ₀ / 40 * q = 6 * δ := by rw [hδ]; ring
    rw [h2]; linarith
  have h2 : ((3 * δ + 3 * 4 * θ) / q) ^ 2 ≤ (6 * δ₀ / 40) ^ 2 := by gcongr
  have h3 : (3 * θ) ^ 2 ≤ 1/4 := by
    have := min_le_left (1/6 : ℝ) (δ / 4)
    rw [← hθ] at this
    nlinarith
  nlinarith [sq_pos_of_pos hδ₀, mul_le_mul_of_nonneg_left h3 (sq_nonneg δ₀)]

end slice

/-- **Fixed volume, weak coupling:** for every `L` and `m > 0` the `SU(2)` Wilson transfer operator
on the cube of side `L` has no gap `m` once `β` is large. -/
theorem fixed_volume_gap_closes (L : ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ β in atTop, ¬ HasGap (boxTransfer defining chi_defining_continuous β L) m :=
  slice_gap_closes (L-1) hm

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.fixed_volume_gap_closes
