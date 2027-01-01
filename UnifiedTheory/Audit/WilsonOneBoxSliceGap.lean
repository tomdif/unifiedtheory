/-
A transfer-matrix gap `m` bounds one-step correlations of slice observables on long tori:
`Cov(f₀, f₁) ≤ e^{-m} Var(f₀) + ε` once the time extent is large.
-/
import UnifiedTheory.Audit.WilsonOneBoxPlaquette
import UnifiedTheory.Audit.WilsonOneBoxClosing

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Filter Topology
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace ComplexConjugate

section abstract
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

local notation "τ" => CompactKernelOperator.operator μ K
local notation "κ" => CompactKernelOperator.row μ K

/-- Unnormalized two-slice expectation on a cycle of `n+3` slices. -/
def pairI (μ : Measure X) [IsProbabilityMeasure μ] (K : C(X × X, ℝ)) (n : ℕ)
    (H : X × X → ℝ) : ℝ := ∫ p, H p * K p * steps μ K n p.2 p.1 ∂(μ.prod μ)

set_option maxHeartbeats 1600000 in
/-- Long cycles converge to the ground state. -/
theorem pair_gap (hKs : ∀ x y, K (x, y) = K (y, x)) (hsym : (τ).toLinearMap.IsSymmetric) {m : ℝ} (hm : 0 < m) (hgap : HasGap τ m)
    {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    0 < pairI μ K n (fun _ => 1) ∧
    pairI μ K n (fun p => f p.1 * f p.2) / pairI μ K n (fun _ => 1)
      - (pairI μ K n (fun p => f p.1) / pairI μ K n (fun _ => 1)) ^ 2
    ≤ Real.exp (-m) * (pairI μ K n (fun p => f p.1 ^ 2) / pairI μ K n (fun _ => 1)
      - (pairI μ K n (fun p => f p.1) / pairI μ K n (fun _ => 1)) ^ 2) + ε := by
  obtain ⟨Ω, hΩ, Λ, hΛ, hT, hg⟩ := hgap
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by simpa [hq] using hm
  set s : C(X, ℂ) := CompactKernelOperator.smoothing μ K Ω with hs
  have hsΩ : emb μ s = (Λ : ℂ) • Ω := hT
  have hsx : ∀ x, s x = inner ℂ (κ x) Ω := fun x => rfl
  have hTs : ∀ x, ∫ y, (K (x, y) : ℂ) * s y ∂μ = Λ * s x := fun x => by
    rw [← smooth_emb, hsΩ]
    exact inner_smul_right (𝕜 := ℂ) (κ x) Ω (Λ : ℂ)
  -- powers on the orthogonal complement
  have hpow : ∀ n (r : Lp ℂ 2 μ), inner ℂ Ω r = 0 →
      inner ℂ Ω ((τ ^ n) r) = 0 ∧ ‖(τ ^ n) r‖ ≤ (q * Λ) ^ n * ‖r‖ := by
    intro n r hr
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      constructor
      · have := hsym Ω ((τ ^ n) r)
        change inner ℂ (τ Ω) _ = inner ℂ Ω (τ _) at this
        rw [← this, hT, inner_smul_left, ih.1, mul_zero]
      · refine (hg _ ih.1).trans ?_
        have h3 := mul_le_mul_of_nonneg_left ih.2 (mul_pos hq0 hΛ).le
        rw [pow_succ', mul_assoc (q * Λ)]
        exact h3
  have hpowΩ : ∀ n, (τ ^ n) Ω = ((Λ ^ n : ℝ) : ℂ) • Ω := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hT, smul_smul]
      push_cast; ring_nf
  -- uniform convergence of the multi-step kernel
  have hst : ∀ n x y, |steps μ K n y x - Λ ^ n * (s y * conj (s x)).re|
      ≤ (q * Λ) ^ n * (2 * ‖K‖ ^ 2) := by
    intro n x y
    set c := inner ℂ Ω (κ x) with hc
    have hcs : c = conj (s x) := by rw [hsx, inner_conj_symm]
    have horth : inner ℂ Ω (κ x - c • Ω) = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]; simp [hc]
    have h1 : ((steps μ K n y x : ℝ) : ℂ) = ((Λ ^ n : ℝ) : ℂ) * (s y * conj (s x))
        + inner ℂ (κ y) ((τ ^ n) (κ x - c • Ω)) := by
      rw [steps_eq]
      conv_lhs => rw [show κ x = c • Ω + (κ x - c • Ω) by abel, map_add, map_smul, hpowΩ,
        inner_add_right, inner_smul_right, inner_smul_right, ← hsx, hcs]
      rw [← hcs]; ring
    have h2 : steps μ K n y x - Λ ^ n * (s y * conj (s x)).re
        = (inner ℂ (κ y) ((τ ^ n) (κ x - c • Ω))).re := by
      have := congrArg Complex.re h1
      rw [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul] at this
      linarith
    rw [h2]
    have hk : ∀ z, ‖κ z‖ ≤ ‖K‖ := CompactKernelOperator.row_norm_le μ K
    have h3 : ‖κ x - c • Ω‖ ≤ 2 * ‖K‖ := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖c‖ ≤ ‖κ x‖ := by simpa [hΩ] using norm_inner_le_norm (𝕜 := ℂ) Ω (κ x)
      rw [norm_smul, hΩ]; linarith [hk x]
    calc _ ≤ ‖inner ℂ (κ y) ((τ ^ n) (κ x - c • Ω))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖κ y‖ * ‖(τ ^ n) (κ x - c • Ω)‖ := norm_inner_le_norm _ _
      _ ≤ ‖K‖ * ((q * Λ) ^ n * (2 * ‖K‖)) := by
          gcongr
          · exact hk y
          · exact ((hpow n _ horth).2).trans (by gcongr)
      _ = _ := by ring
  -- limits
  let Lim : (X × X → ℝ) → ℝ := fun H => ∫ p, H p * K p * (s p.2 * conj (s p.1)).re ∂(μ.prod μ)
  have hsc := steps_continuous μ K
  have hlc : Continuous fun p : X × X => (s p.2 * conj (s p.1)).re :=
    Complex.continuous_re.comp ((s.continuous.comp continuous_snd).mul
      (Complex.continuous_conj.comp (s.continuous.comp continuous_fst)))
  have hlim : ∀ {H : X × X → ℝ}, Continuous H →
      Tendsto (fun n => pairI μ K n H / Λ ^ n) atTop (𝓝 (Lim H)) := by
    intro H hH
    have hHK : Continuous fun p => H p * K p := hH.mul K.continuous
    set M := ∫ p, |H p * K p| * (2 * ‖K‖ ^ 2) ∂(μ.prod μ) with hM
    have hb : ∀ n, |pairI μ K n H / Λ ^ n - Lim H| ≤ q ^ n * M := by
      intro n
      have hΛn : 0 < Λ ^ n := pow_pos hΛ n
      have e : pairI μ K n H - Λ ^ n * Lim H
          = ∫ p, H p * K p * (steps μ K n p.2 p.1 - Λ ^ n * (s p.2 * conj (s p.1)).re)
            ∂(μ.prod μ) := by
        simp only [Lim, pairI]
        have j1 : Integrable (fun p : X × X => H p * K p * steps μ K n p.2 p.1) (μ.prod μ) :=
          integrable_of_cont _ (hHK.mul (steps_swap n))
        have j2 : Integrable (fun p : X × X => Λ ^ n * (H p * K p *
            (s p.2 * conj (s p.1)).re)) (μ.prod μ) :=
          integrable_of_cont _ (continuous_const.mul (hHK.mul hlc))
        rw [← integral_const_mul, ← integral_sub j1 j2]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only; ring
      have h1 : |pairI μ K n H - Λ ^ n * Lim H| ≤ (q * Λ) ^ n * M := by
        rw [e, hM, ← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono
          (integrable_of_cont _ (hHK.mul ((steps_swap n).sub (continuous_const.mul hlc))).abs)
          (integrable_of_cont _ (continuous_const.mul (hHK.abs.mul continuous_const))) fun p => ?_)
        simp only [abs_mul (H p * K p)]
        have := mul_le_mul_of_nonneg_left (hst n p.1 p.2) (abs_nonneg (H p * K p))
        linarith
      have h2 : pairI μ K n H / Λ ^ n - Lim H = (pairI μ K n H - Λ ^ n * Lim H) / Λ ^ n := by
        field_simp
      rw [h2, abs_div, abs_of_pos hΛn, div_le_iff₀ hΛn]
      rw [mul_pow] at h1
      linarith
    have h0 : Tendsto (fun n => q ^ n * M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const M
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) (fun n => hb n) h0)
  -- the limit form
  have hLim : ∀ {a b : X → ℝ}, Continuous a → Continuous b →
      Lim (fun p => a p.1 * b p.2) = (∫ x, ((a x : ℂ) * conj (s x)) *
        ∫ y, (K (x, y) : ℂ) * ((b y : ℂ) * s y) ∂μ ∂μ).re := by
    intro a b ha hb
    have hac : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ha
    have hbc : Continuous fun x => (b x : ℂ) := Complex.continuous_ofReal.comp hb
    have hKc : Continuous fun p : X × X => (K p : ℂ) := Complex.continuous_ofReal.comp K.continuous
    have hc : Continuous fun p : X × X => ((a p.1 : ℂ) * conj (s p.1)) *
        ((K p : ℂ) * ((b p.2 : ℂ) * s p.2)) := by fun_prop
    have e1 : (∫ x, ((a x : ℂ) * conj (s x)) * ∫ y, (K (x, y) : ℂ) * ((b y : ℂ) * s y) ∂μ ∂μ)
        = ∫ p : X × X, ((a p.1 : ℂ) * conj (s p.1)) * ((K p : ℂ) * ((b p.2 : ℂ) * s p.2))
          ∂(μ.prod μ) := by
      rw [integral_prod _ (integrable_of_cont _ hc)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact (integral_const_mul _ _).symm
    have e2 := integral_re (μ := μ.prod μ) (integrable_of_cont (μ.prod μ) hc)
    rw [e1]
    refine Eq.trans ?_ e2
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change a p.1 * b p.2 * K p * (s p.2 * conj (s p.1)).re
      = (((a p.1 : ℂ) * conj (s p.1)) * ((K p : ℂ) * ((b p.2 : ℂ) * s p.2))).re
    have : ((a p.1 : ℂ) * conj (s p.1)) * ((K p : ℂ) * ((b p.2 : ℂ) * s p.2))
        = ((a p.1 * b p.2 * K p : ℝ) : ℂ) * (s p.2 * conj (s p.1)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  set W : (X → ℝ) → ℝ := fun a => ∫ x, a x * ‖s x‖ ^ 2 ∂μ with hW
  have hsn : Continuous fun x => ‖s x‖ ^ 2 := s.continuous.norm.pow 2
  have hLimW : ∀ {a : X → ℝ}, Continuous a → Lim (fun p => a p.1) = Λ * W a := by
    intro a ha
    have h1 := hLim ha (continuous_const (y := (1:ℝ)))
    simp only [mul_one, Complex.ofReal_one, one_mul, hTs] at h1
    rw [h1, hW]
    have : ∀ x, (a x : ℂ) * conj (s x) * (Λ * s x) = ((Λ * (a x * ‖s x‖ ^ 2) : ℝ) : ℂ) := by
      intro x
      have := Complex.mul_conj (s x)
      rw [Complex.normSq_eq_norm_sq] at this
      push_cast
      push_cast at this
      linear_combination (Λ : ℂ) * (a x) * this
    simp_rw [this]
    rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul]
  have hW1 : 0 < W (fun _ => 1) := by
    have : W (fun _ => 1) = Λ ^ 2 := by
      simp only [hW, one_mul]
      rw [← emb_norm_sq, hsΩ, norm_smul, hΩ, Complex.norm_real, Real.norm_of_nonneg hΛ.le, mul_one]
    rw [this]; positivity
  set c := W f / W (fun _ => 1) with hc
  have hquad : Lim (fun p => f p.1 * f p.2) - Λ * (c ^ 2 * W (fun _ => 1))
      ≤ q * (Λ * W (fun x => f x ^ 2) - Λ * (c ^ 2 * W (fun _ => 1))) := by
    let ψ : C(X, ℂ) := ⟨fun x => ((f x - c : ℝ) : ℂ) * s x,
      (Complex.continuous_ofReal.comp (hf.sub continuous_const)).mul s.continuous⟩
    have hWs : ∀ {a b : X → ℝ}, Continuous a → Continuous b → ∀ u v : ℝ,
        W (fun x => u * a x + v * b x) = u * W a + v * W b := by
      intro a b ha hb u v
      simp only [hW]
      have j1 : Integrable (fun x => u * (a x * ‖s x‖ ^ 2)) μ :=
        integrable_of_cont _ (continuous_const.mul (ha.mul hsn))
      have j2 : Integrable (fun x => v * (b x * ‖s x‖ ^ 2)) μ :=
        integrable_of_cont _ (continuous_const.mul (hb.mul hsn))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    have horth : inner ℂ Ω (emb μ ψ) = 0 := by
      have h1 : inner ℂ (emb μ s) (emb μ ψ) = ((W (fun x => 1 * f x + (-c) * 1) : ℝ) : ℂ) := by
        rw [emb_inner]; simp only [hW]
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have := Complex.mul_conj (s x)
        rw [Complex.normSq_eq_norm_sq] at this
        change ((f x - c : ℝ) : ℂ) * s x * conj (s x) = _
        rw [mul_assoc, this]; push_cast; ring
      rw [hWs hf continuous_const, hsΩ, inner_smul_left] at h1
      have h2 : 1 * W f + (-c) * W (fun _ => 1) = 0 := by rw [hc]; field_simp; ring
      rw [h2, Complex.ofReal_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by simpa using hΛ.ne')
    have h1 := hg _ horth
    have hf' : Continuous fun x => f x - c := hf.sub continuous_const
    have h2 : Lim (fun p => (f p.1 - c) * (f p.2 - c)) = (inner ℂ (emb μ ψ) (τ (emb μ ψ))).re := by
      rw [hLim hf' hf', op_emb, emb_inner]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [smooth_emb]
      change _ = (∫ y, (K (x, y) : ℂ) * (((f y - c : ℝ) : ℂ) * s y) ∂μ)
        * conj (((f x - c : ℝ) : ℂ) * s x)
      rw [map_mul, Complex.conj_ofReal]; ring
    have h3 : ‖emb μ ψ‖ ^ 2 = W (fun x => (f x - c) ^ 2) := by
      rw [emb_norm_sq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change ‖((f x - c : ℝ) : ℂ) * s x‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 : (inner ℂ (emb μ ψ) (τ (emb μ ψ))).re ≤ q * Λ * W (fun x => (f x - c) ^ 2) := by
      rw [← h3]
      calc _ ≤ ‖inner ℂ (emb μ ψ) (τ (emb μ ψ))‖ := Complex.re_le_norm _
        _ ≤ ‖emb μ ψ‖ * ‖τ (emb μ ψ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖emb μ ψ‖ * (q * Λ * ‖emb μ ψ‖) := by gcongr
        _ = _ := by ring
    have h5 : W (fun x => (f x - c) ^ 2) = W (fun x => f x ^ 2) - c ^ 2 * W (fun _ => 1) := by
      have e1 := hWs (hf.pow 2) (show Continuous fun x => -2*c*f x + c^2*1 by fun_prop) 1 1
      have e2 := hWs hf (continuous_const (y := (1:ℝ))) (-2*c) (c^2)
      have e3 : (fun x => (f x - c) ^ 2) = fun x => 1 * f x ^ 2 + 1 * (-2*c*f x + c^2*1) := by
        funext x; ring
      rw [e3, e1, e2, show W f = c * W (fun _ => 1) by rw [hc]; field_simp]; ring
    have h6 : Lim (fun p => (f p.1 - c) * (f p.2 - c))
        = Lim (fun p => f p.1 * f p.2) - Λ * (c ^ 2 * W (fun _ => 1)) := by
      have i : ∀ {H : X × X → ℝ}, Continuous H →
          Integrable (fun p => H p * K p * (s p.2 * conj (s p.1)).re) (μ.prod μ) := fun hH =>
        integrable_of_cont _ ((hH.mul K.continuous).mul hlc)
      have c1 : Continuous fun p : X × X => f p.1 := hf.comp continuous_fst
      have c2 : Continuous fun p : X × X => f p.2 := hf.comp continuous_snd
      have e1 : Lim (fun p => (f p.1 - c) * (f p.2 - c)) = Lim (fun p => f p.1 * f p.2)
          - c * Lim (fun p => f p.1) - c * Lim (fun p => f p.2) + c ^ 2 * Lim (fun _ => 1) := by
        simp only [Lim]
        rw [← int_lin4 c c (c^2) (i (H := fun p => f p.1 * f p.2) (c1.mul c2))
          (i (H := fun p => f p.1) c1) (i (H := fun p => f p.2) c2)
          (i (H := fun _ => 1) continuous_const)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only; ring
      have e2 : Lim (fun p => f p.2) = Lim (fun p => f p.1) := by
        have hKs' : ∀ p : X × X, K p.swap = K p := fun p => hKs p.2 p.1
        change ∫ p, _ ∂(μ.prod μ) = ∫ p, _ ∂(μ.prod μ)
        rw [← integral_prod_swap]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [Prod.fst_swap, Prod.snd_swap, hKs']
        congr 1
        rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
      rw [e1, e2, hLimW hf, hLimW (continuous_const (y := (1:ℝ))),
        show W f = c * W (fun _ => 1) by rw [hc]; field_simp]
      ring
    rw [← h6, h2]
    refine h4.trans (le_of_eq ?_)
    rw [h5]; ring
  -- pass to the limit
  have l1 := hlim (H := fun _ => 1) continuous_const
  have l2 := hlim (hf.comp continuous_fst)
  have l3 := hlim ((hf.comp continuous_fst).mul (hf.comp continuous_snd))
  have l4 := hlim ((hf.comp continuous_fst).pow 2)
  have hL1 : Lim (fun _ => 1) = Λ * W (fun _ => 1) := hLimW (continuous_const (y := (1:ℝ)))
  have hL1p : 0 < Lim (fun _ => 1) := by rw [hL1]; positivity
  have hr : ∀ {H : X × X → ℝ} {n : ℕ}, pairI μ K n H / pairI μ K n (fun _ => 1)
      = (pairI μ K n H / Λ ^ n) / (pairI μ K n (fun _ => 1) / Λ ^ n) := by
    intro H n
    rw [div_div_div_cancel_right₀ (pow_pos hΛ n).ne']
  have m2 := l2.div l1 hL1p.ne'
  have m3 := l3.div l1 hL1p.ne'
  have m4 := l4.div l1 hL1p.ne'
  have hfin := (m3.sub (m2.pow 2)).sub ((m4.sub (m2.pow 2)).const_mul q)
  have hneg : Lim (fun p => f p.1 * f p.2) / Lim (fun _ => 1)
      - (Lim (fun p => f p.1) / Lim (fun _ => 1)) ^ 2
      - q * (Lim (fun p => f p.1 ^ 2) / Lim (fun _ => 1)
        - (Lim (fun p => f p.1) / Lim (fun _ => 1)) ^ 2) ≤ 0 := by
    have e1 : Lim (fun p => f p.1) / Lim (fun _ => 1) = c := by
      rw [hLimW hf, hL1, hc]; field_simp
    have e2 : Lim (fun p => f p.1 ^ 2) = Λ * W (fun x => f x ^ 2) := hLimW (hf.pow 2)
    rw [e1, e2]
    have e3 : Lim (fun p => f p.1 * f p.2) / Lim (fun _ => 1) - c ^ 2
        - q * (Λ * W (fun x => f x ^ 2) / Lim (fun _ => 1) - c ^ 2)
        = ((Lim (fun p => f p.1 * f p.2) - Λ * (c ^ 2 * W (fun _ => 1)))
          - q * (Λ * W (fun x => f x ^ 2) - Λ * (c ^ 2 * W (fun _ => 1)))) / Lim (fun _ => 1) := by
      rw [eq_div_iff hL1p.ne']
      have : Λ * W (fun x => f x ^ 2) / Lim (fun _ => 1) * Lim (fun _ => 1)
        = Λ * W (fun x => f x ^ 2) := div_mul_cancel₀ _ hL1p.ne'
      have h7 : Lim (fun p => f p.1 * f p.2) / Lim (fun _ => 1) * Lim (fun _ => 1)
        = Lim (fun p => f p.1 * f p.2) := div_mul_cancel₀ _ hL1p.ne'
      linear_combination h7 - q * this + (q * c ^ 2 - c ^ 2) * hL1
    rw [e3]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL1p.le
  filter_upwards [l1.eventually (lt_mem_nhds hL1p),
    hfin.eventually (gt_mem_nhds (lt_of_le_of_lt hneg hε))] with n h1 h2
  refine ⟨?_, ?_⟩
  · have := mul_pos h1 (pow_pos hΛ n)
    rwa [div_mul_cancel₀ _ (pow_pos hΛ n).ne'] at this
  · rw [hr, hr (H := fun p => f p.1), hr (H := fun p => f p.1 ^ 2)]
    have h3 : (pairI μ K n (fun p => f p.1 * f p.2) / Λ ^ n) / (pairI μ K n (fun _ => 1) / Λ ^ n)
      - ((pairI μ K n (fun p => f p.1) / Λ ^ n) / (pairI μ K n (fun _ => 1) / Λ ^ n)) ^ 2
      - q * ((pairI μ K n (fun p => f p.1 ^ 2) / Λ ^ n) / (pairI μ K n (fun _ => 1) / Λ ^ n)
      - ((pairI μ K n (fun p => f p.1) / Λ ^ n) / (pairI μ K n (fun _ => 1) / Λ ^ n)) ^ 2) < ε := h2
    linarith

end abstract
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.pair_gap
