/-
  LayerA/AbelianCurvatureHeatL2.lean — L² initial trace and uniqueness for
  the continuum heat limit of the Abelian curvature model.

  `AbelianCurvatureHeatPDE` proves that the Fourier series (13) of
  ABELIAN_CURVATURE_HEAT_LIMIT.md solves the heat equation at positive time.
  This file supplies the two remaining statements of Section 4 of that note:

  * the L² initial trace: the heat flow of `f` converges to `f` in L² as
    `t ↓ 0` (Parseval + dominated convergence of the coefficient series);
  * uniqueness in `C([0,T]; L²)`: any norm-continuous curve whose Fourier
    coefficients satisfy the mode-by-mode heat ODE on `(0,T)` and which starts
    at `f` is the heat flow of `f`.

  Both are proved for an arbitrary Hilbert basis with nonnegative eigenvalues
  and then specialised to the Fourier basis of `L²(𝕋²)` with eigenvalues
  `4π²|n|²`, which is `continuumEigenvalue`.

  Scope: this is linear U(1) heat flow. It is classical mathematics and makes
  no claim about nonabelian dynamics or a physical continuum limit.
-/
import UnifiedTheory.LayerA.AbelianCurvatureHeatPDE
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.AbelianCurvatureHeatL2

open UnifiedTheory.LayerA.AbelianCurvatureHeatContinuum
open Filter Set
open scoped Topology InnerProductSpace ENNReal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## Hilbert-basis preliminaries -/

/-- Parseval for a Hilbert basis, in squared-norm form. -/
theorem hasSum_norm_sq_coeff (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := RCLike.hasSum_re ℂ (b.hasSum_inner_mul_inner x x)
  have e : ∀ i, RCLike.re (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    intro i
    rw [← inner_conj_symm x (b i), RCLike.conj_mul]
    norm_cast
  have e2 : RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := inner_self_eq_norm_sq x
  simp only [e, e2] at h
  exact h

/-- A vector is determined by its coefficients. -/
theorem eq_of_coeff_eq (b : HilbertBasis ι ℂ E) {x y : E}
    (h : ∀ i, ⟪b i, x⟫_ℂ = ⟪b i, y⟫_ℂ) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h i]

/-- A contractive Fourier multiplier acts on the Hilbert space. -/
theorem exists_of_multiplier (b : HilbertBasis ι ℂ E) (m : ι → ℂ)
    (hm : ∀ i, ‖m i‖ ≤ 1) (f : E) :
    ∃ g : E, ∀ i, ⟪b i, g⟫_ℂ = m i * ⟪b i, f⟫_ℂ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (memℓp_gen_iff hp).1 (lp.memℓp (b.repr f))
  have hmem : Memℓp (fun i => m i * b.repr f i) 2 := by
    refine memℓp_gen (hs.of_nonneg_of_le (fun i => by positivity) (fun i => ?_))
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    rw [norm_mul]
    calc ‖m i‖ * ‖b.repr f i‖ ≤ 1 * ‖b.repr f i‖ :=
          mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
      _ = ‖b.repr f i‖ := one_mul _
  refine ⟨b.repr.symm ⟨_, hmem⟩, fun i => ?_⟩
  rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply, ← b.repr_apply_apply]

/-! ## Spectral heat flow -/

/-- `u` carries the heat coefficients of `f`:
`⟪b i, u t⟫ = e^{-λ_i t} ⟪b i, f⟫` for every `t ≥ 0`. -/
def IsSpectralHeatFlow (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (f : E) (u : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, ⟪b i, u t⟫_ℂ = (Real.exp (-lam i * t) : ℂ) * ⟪b i, f⟫_ℂ

theorem exp_neg_mul_le_one {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : Real.exp (-l * t) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := mul_nonneg hl ht
  linarith

theorem norm_exp_ofReal_le_one {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) :
    ‖(Real.exp (-l * t) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_mul_le_one hl ht

theorem norm_exp_ofReal_sub_one_le_one {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) :
    ‖(Real.exp (-l * t) : ℂ) - 1‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.exp_pos (-l * t), exp_neg_mul_le_one hl ht]

/-- Existence: the heat flow of any `f` exists for nonnegative eigenvalues. -/
theorem exists_spectralHeatFlow (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (f : E) : ∃ u : ℝ → E, IsSpectralHeatFlow b lam f u := by
  classical
  have hex : ∀ t : ℝ, 0 ≤ t →
      ∃ g : E, ∀ i, ⟪b i, g⟫_ℂ = (Real.exp (-lam i * t) : ℂ) * ⟪b i, f⟫_ℂ :=
    fun t ht => exists_of_multiplier b _ (fun i => norm_exp_ofReal_le_one (hlam i) ht) f
  refine ⟨fun t => if h : 0 ≤ t then Classical.choose (hex t h) else f, fun t ht i => ?_⟩
  simp only [dif_pos ht]
  exact Classical.choose_spec (hex t ht) i

/-- The flow is an L² contraction. -/
theorem spectralHeatFlow_norm_le (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (f : E) (u : ℝ → E) (hu : IsSpectralHeatFlow b lam f u)
    (t : ℝ) (ht : 0 ≤ t) : ‖u t‖ ≤ ‖f‖ := by
  have h1 := hasSum_norm_sq_coeff b (u t)
  have h2 := hasSum_norm_sq_coeff b f
  have hle : ‖u t‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) h1 h2
    rw [hu t ht i, norm_mul]
    have hm := norm_exp_ofReal_le_one (hlam i) ht
    have hc := norm_nonneg (⟪b i, f⟫_ℂ)
    have : ‖(Real.exp (-lam i * t) : ℂ)‖ * ‖⟪b i, f⟫_ℂ‖ ≤ ‖⟪b i, f⟫_ℂ‖ := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle

/-- **L² initial trace.** The heat flow of `f` converges to `f` in norm as
`t ↓ 0`. No decay or regularity of the coefficients is assumed beyond `f`
lying in the Hilbert space. -/
theorem spectralHeatFlow_tendsto_initial (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (f : E) (u : ℝ → E) (hu : IsSpectralHeatFlow b lam f u) :
    Tendsto u (𝓝[≥] 0) (𝓝 f) := by
  set c : ι → ℂ := fun i => ⟪b i, f⟫_ℂ with hc
  set F : ℝ → ι → ℝ := fun t i => ‖((Real.exp (-lam i * t) : ℂ) - 1) * c i‖ ^ 2 with hF
  have hsum : Summable (fun i => ‖c i‖ ^ 2) := (hasSum_norm_sq_coeff b f).summable
  -- termwise limits
  have hterm : ∀ i, Tendsto (F · i) (𝓝[≥] 0) (𝓝 0) := by
    intro i
    have hcont : Continuous (fun t : ℝ => F t i) := by
      simp only [hF]
      fun_prop
    have h0 : F 0 i = 0 := by simp [hF]
    have := hcont.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i, ‖F t i‖ ≤ ‖c i‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht i
    have ht' : (0 : ℝ) ≤ t := ht
    simp only [hF]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
    have hm := norm_exp_ofReal_sub_one_le_one (hlam i) ht'
    have hn := norm_nonneg (c i)
    have hn' := norm_nonneg ((Real.exp (-lam i * t) : ℂ) - 1)
    have : ‖(Real.exp (-lam i * t) : ℂ) - 1‖ * ‖c i‖ ≤ ‖c i‖ := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have htsum := tendsto_tsum_of_dominated_convergence hsum hterm hbound
  simp only [tsum_zero] at htsum
  -- identify the series with the squared distance
  have hid : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∑' i, F t i = ‖u t - f‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) ≤ t := ht
    rw [← (hasSum_norm_sq_coeff b (u t - f)).tsum_eq]
    congr 1
    funext i
    simp only [hF, hc]
    rw [inner_sub_right, hu t ht' i]
    congr 2
    ring
  have hsq : Tendsto (fun t => ‖u t - f‖ ^ 2) (𝓝[≥] 0) (𝓝 0) := htsum.congr' hid
  have hnorm : Tendsto (fun t => ‖u t - f‖) (𝓝[≥] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at h
    refine h.congr (fun t => ?_)
    simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

/-! ## Uniqueness -/

/-- The scalar decay ODE on `(0,T)` with continuity on `[0,T]` has only the
exponential solution. -/
theorem scalar_decay_unique (lam T : ℝ) (a : ℝ → ℂ) (hc : ContinuousOn a (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt a (-(lam : ℂ) * a t) t) :
    ∀ t ∈ Icc 0 T, a t = (Real.exp (-lam * t) : ℂ) * a 0 := by
  intro t ht
  rcases le_or_gt T 0 with hT | hT
  · have : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    subst this
    simp
  set g : ℝ → ℂ := fun s => (Real.exp (lam * s) : ℂ) * a s with hg
  have hexp : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (Real.exp (lam * x) : ℂ))
      ((Real.exp (lam * s) * (lam * 1) : ℝ) : ℂ) s := fun s =>
    (((hasDerivAt_id s).const_mul lam).exp).ofReal_comp
  have hgd : ∀ s ∈ Ioo 0 T, HasDerivAt g 0 s := by
    intro s hs
    have h := (hexp s).mul (hd s hs)
    have hz : ((Real.exp (lam * s) * (lam * 1) : ℝ) : ℂ) * a s
        + (Real.exp (lam * s) : ℂ) * (-(lam : ℂ) * a s) = 0 := by
      push_cast; ring
    rw [hz] at h
    exact h
  have hgdiff : DifferentiableOn ℝ g (Ioo 0 T) := fun s hs =>
    (hgd s hs).differentiableAt.differentiableWithinAt
  have hgderiv : (Ioo 0 T).EqOn (deriv g) 0 := fun s hs => (hgd s hs).deriv
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hconstIoo : (Ioo 0 T).EqOn g (fun _ => g (T / 2)) := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hgdiff hgderiv hs hmid
  have hgcont : ContinuousOn g (Icc 0 T) := by
    apply ContinuousOn.mul _ hc
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hconst : (Icc 0 T).EqOn g (fun _ => g (T / 2)) :=
    hconstIoo.of_subset_closure hgcont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  have h0 : g 0 = a 0 := by simp [hg]
  have hgt : g t = a 0 := by
    rw [hconst ht, ← hconst ⟨le_rfl, hT.le⟩, h0]
  have hinv : (Real.exp (-lam * t) : ℂ) * (Real.exp (lam * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  calc a t = ((Real.exp (-lam * t) : ℂ) * (Real.exp (lam * t) : ℂ)) * a t := by
        rw [hinv, one_mul]
    _ = (Real.exp (-lam * t) : ℂ) * g t := by simp only [hg]; ring
    _ = (Real.exp (-lam * t) : ℂ) * a 0 := by rw [hgt]

/-- **Uniqueness in `C([0,T]; H)`.** A norm-continuous curve starting at `f`
whose coefficients satisfy the mode-by-mode heat ODE on `(0,T)` — the weak
formulation tested against each basis vector — is the spectral heat flow. -/
theorem spectralHeatFlow_unique (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (f : E) (T : ℝ)
    (v : ℝ → E) (hv : ContinuousOn v (Icc 0 T)) (h0 : v 0 = f)
    (hweak : ∀ i, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪b i, v s⟫_ℂ) (-(lam i : ℂ) * ⟪b i, v t⟫_ℂ) t)
    (u : ℝ → E) (hu : IsSpectralHeatFlow b lam f u) :
    ∀ t ∈ Icc 0 T, v t = u t := by
  intro t ht
  apply eq_of_coeff_eq b
  intro i
  have hc : ContinuousOn (fun s => ⟪b i, v s⟫_ℂ) (Icc 0 T) :=
    ContinuousOn.inner continuousOn_const hv
  have h := scalar_decay_unique (lam i) T (fun s => ⟪b i, v s⟫_ℂ) hc (hweak i) t ht
  simp only at h
  rw [h, h0, hu t ht.1 i]

/-- Two weak solutions in `C([0,T]; H)` with the same initial value agree. -/
theorem weak_heat_solution_unique (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (T : ℝ)
    (v w : ℝ → E) (hv : ContinuousOn v (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (h0 : v 0 = w 0)
    (hvweak : ∀ i, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪b i, v s⟫_ℂ) (-(lam i : ℂ) * ⟪b i, v t⟫_ℂ) t)
    (hwweak : ∀ i, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪b i, w s⟫_ℂ) (-(lam i : ℂ) * ⟪b i, w t⟫_ℂ) t) :
    ∀ t ∈ Icc 0 T, v t = w t := by
  intro t ht
  apply eq_of_coeff_eq b
  intro i
  have hcv : ContinuousOn (fun s => ⟪b i, v s⟫_ℂ) (Icc 0 T) :=
    ContinuousOn.inner continuousOn_const hv
  have hcw : ContinuousOn (fun s => ⟪b i, w s⟫_ℂ) (Icc 0 T) :=
    ContinuousOn.inner continuousOn_const hw
  have h1 := scalar_decay_unique (lam i) T (fun s => ⟪b i, v s⟫_ℂ) hcv (hvweak i) t ht
  have h2 := scalar_decay_unique (lam i) T (fun s => ⟪b i, w s⟫_ℂ) hcw (hwweak i) t ht
  simp only at h1 h2
  rw [h1, h2, h0]

/-! ## The two-torus -/

section Torus

open MeasureTheory UnitAddTorus

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, the circle `ℝ/ℤ` carries its
Haar probability measure, so the torus has total area one. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- `L²(𝕋²)` with the probability Haar measure. -/
abbrev TorusL2 : Type := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- Laplace eigenvalue of the Fourier mode `n` on the unit two-torus. -/
noncomputable def torusEigenvalue (n : Fin 2 → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2)

/-- The Fourier Hilbert basis of `L²(𝕋²)`. -/
noncomputable def torusBasis : HilbertBasis (Fin 2 → ℤ) ℂ TorusL2 :=
  mFourierBasis (d := Fin 2)

theorem torusBasis_coeff (f : TorusL2) (n : Fin 2 → ℤ) :
    ⟪torusBasis n, f⟫_ℂ = mFourierCoeff f n := by
  rw [← HilbertBasis.repr_apply_apply]
  exact mFourierBasis_repr f n

theorem torusEigenvalue_nonneg (n : Fin 2 → ℤ) : 0 ≤ torusEigenvalue n := by
  unfold torusEigenvalue; positivity

/-- It is the eigenvalue used in the series (13). -/
theorem torusEigenvalue_eq_continuumEigenvalue (n : Fin 2 → ℤ) :
    torusEigenvalue n = continuumEigenvalue (n 0, n 1) := by
  simp [torusEigenvalue, continuumEigenvalue, radiusSq]

/-- `u` has the heat Fourier coefficients of `f` on `𝕋²`. -/
def IsTorusHeatFlow (f : TorusL2) (u : ℝ → TorusL2) : Prop :=
  ∀ t, 0 ≤ t → ∀ n : Fin 2 → ℤ,
    mFourierCoeff (u t) n = (Real.exp (-torusEigenvalue n * t) : ℂ) * mFourierCoeff f n

theorem isTorusHeatFlow_iff (f : TorusL2) (u : ℝ → TorusL2) :
    IsTorusHeatFlow f u ↔ IsSpectralHeatFlow torusBasis torusEigenvalue f u := by
  unfold IsTorusHeatFlow IsSpectralHeatFlow
  simp only [torusBasis_coeff]

/-- Existence of the `L²(𝕋²)` heat flow for every `L²` initial datum. -/
theorem exists_torusHeatFlow (f : TorusL2) : ∃ u : ℝ → TorusL2, IsTorusHeatFlow f u := by
  obtain ⟨u, hu⟩ := exists_spectralHeatFlow torusBasis torusEigenvalue
    torusEigenvalue_nonneg f
  exact ⟨u, (isTorusHeatFlow_iff f u).2 hu⟩

/-- **L² initial trace on `𝕋²`**: `u(t) → f` in `L²` as `t ↓ 0`. -/
theorem torusHeatFlow_tendsto_initial (f : TorusL2) (u : ℝ → TorusL2)
    (hu : IsTorusHeatFlow f u) : Tendsto u (𝓝[≥] 0) (𝓝 f) :=
  spectralHeatFlow_tendsto_initial torusBasis torusEigenvalue torusEigenvalue_nonneg f u
    ((isTorusHeatFlow_iff f u).1 hu)

/-- `L²(𝕋²)` contraction. -/
theorem torusHeatFlow_norm_le (f : TorusL2) (u : ℝ → TorusL2) (hu : IsTorusHeatFlow f u)
    (t : ℝ) (ht : 0 ≤ t) : ‖u t‖ ≤ ‖f‖ :=
  spectralHeatFlow_norm_le torusBasis torusEigenvalue torusEigenvalue_nonneg f u
    ((isTorusHeatFlow_iff f u).1 hu) t ht

/-- **Continuum uniqueness on `𝕋²`.** Any `v ∈ C([0,T]; L²(𝕋²))` with
`v(0) = f` whose Fourier coefficients satisfy
`d/dt ĉ_n(t) = -4π²|n|² ĉ_n(t)` on `(0,T)` equals the heat flow of `f`. -/
theorem torusHeatFlow_unique (f : TorusL2) (T : ℝ) (v : ℝ → TorusL2)
    (hv : ContinuousOn v (Icc 0 T)) (h0 : v 0 = f)
    (hweak : ∀ n : Fin 2 → ℤ, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => mFourierCoeff (v s) n)
        (-(torusEigenvalue n : ℂ) * mFourierCoeff (v t) n) t)
    (u : ℝ → TorusL2) (hu : IsTorusHeatFlow f u) :
    ∀ t ∈ Icc 0 T, v t = u t := by
  refine spectralHeatFlow_unique torusBasis torusEigenvalue f T v hv h0 ?_ u
    ((isTorusHeatFlow_iff f u).1 hu)
  intro n t ht
  simpa only [torusBasis_coeff] using hweak n t ht

end Torus

end UnifiedTheory.LayerA.AbelianCurvatureHeatL2
