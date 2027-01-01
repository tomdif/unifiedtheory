/-
Eigenbasis of positive compact operators, and the trace formula for cyclic integrals of a
continuous kernel with a continuous Hilbert feature.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import UnifiedTheory.Clay.YangMills.CompactKernelOperatorPositivity
import UnifiedTheory.Clay.YangMills.PositiveKernelGroundState

set_option autoImplicit false
set_option linter.style.whitespace false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory Module.End
open UnifiedTheory.Clay.YangMills
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

section basis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma exists_top (T : H →L[ℂ] H) (hpos : T.IsPositive) (hc : IsCompactOperator T) (h : T ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ ∃ z : ℂ, T v = z • v := by
  obtain ⟨_, v, hv1, hv⟩ := PositiveKernelGroundState.positive_compact_top_eigenvector T hpos hc h
  refine ⟨v, fun h0 => ?_, (‖T‖ : ℂ), by rw [hv]; simp⟩
  rw [h0, norm_zero] at hv1; exact zero_ne_one hv1

/-- Eigenvectors of a positive compact operator span. -/
theorem eigenspaces_total (T : H →L[ℂ] H) (hpos : T.IsPositive) (hc : IsCompactOperator T) :
    (⨆ z : ℂ, eigenspace (T : H →ₗ[ℂ] H) z)ᗮ = ⊥ := by
  have hsym : (T : H →ₗ[ℂ] H).IsSymmetric := hpos.isSymmetric
  set W := (⨆ z : ℂ, eigenspace (T : H →ₗ[ℂ] H) z)ᗮ with hW
  have hinv : ∀ v ∈ W, T v ∈ W := fun v hv =>
    hsym.orthogonalComplement_iSup_eigenspaces_invariant hv
  have hout : ∀ v ∈ W, ∀ z : ℂ, T v = z • v → v = 0 := by
    intro v hv z hz
    have h1 : v ∈ ⨆ z : ℂ, eigenspace (T : H →ₗ[ℂ] H) z :=
      Submodule.mem_iSup_of_mem z (mem_eigenspace_iff.mpr hz)
    exact inner_self_eq_zero.mp (hv v h1)
  have hWc : IsClosed (W : Set H) := Submodule.isClosed_orthogonal _
  haveI : CompleteSpace W := hWc.completeSpace_coe
  let S : W →L[ℂ] W := (T.comp W.subtypeL).codRestrict W (fun v => hinv v v.2)
  have hS : ∀ v : W, ((S v : W) : H) = T v := fun v => rfl
  have hSc : IsCompactOperator S := by
    have h := (hc.comp_clm W.subtypeL).codRestrict (V := W) (fun v => hinv v v.2) hWc
    exact h
  have hSp : S.IsPositive := by
    refine ⟨fun v w => hsym v w, fun v => ?_⟩
    exact hpos.2 v
  by_contra hne
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hne
  by_cases hS0 : S = 0
  · refine hw0 (hout w hw 0 ?_)
    have : ((S ⟨w, hw⟩ : W) : H) = 0 := by rw [hS0]; rfl
    rw [zero_smul]; exact this
  · obtain ⟨v, hv0, z, hv⟩ := exists_top S hSp hSc hS0
    exact hv0 (Subtype.ext (hout v v.2 z (congrArg Subtype.val hv)))

/-- A positive compact operator is diagonal in a Hilbert basis, with nonnegative eigenvalues. -/
theorem exists_eigenbasis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hpos : T.IsPositive) (hc : IsCompactOperator T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧ ∀ i, T (b i) = (lam i : ℂ) • b i := by
  have hsym : (T : H →ₗ[ℂ] H).IsSymmetric := hpos.isSymmetric
  let E : ℂ → Submodule ℂ H := fun z => eigenspace (T : H →ₗ[ℂ] H) z
  have hEmem : ∀ z v, v ∈ E z ↔ T v = z • v := fun z v => mem_eigenspace_iff
  haveI hEc : ∀ z, CompleteSpace (E z) := fun z => by
    have : IsClosed (E z : Set H) := by
      have : (E z : Set H) = {v | T v = z • v} := by ext v; exact hEmem z v
      rw [this]; exact isClosed_eq T.continuous (continuous_const_smul z)
    exact this.completeSpace_coe
  choose w b hb using fun z => exists_hilbertBasis ℂ (E z)
  let v : (Σ z : ℂ, w z) → H := fun a => (b a.1 a.2 : H)
  have hv : Orthonormal ℂ v :=
    hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun z => (b z).orthonormal)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← eigenspaces_total T hpos hc]
    intro x hx
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro z u hu
    let L : E z →L[ℂ] ℂ := (innerSL ℂ x).comp (E z).subtypeL
    have hker : (Submodule.span ℂ (Set.range (b z))).topologicalClosure ≤ LinearMap.ker (L : E z →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h1 : inner ℂ (v ⟨z, j⟩) x = 0 := hx _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
      change inner ℂ x (v ⟨z, j⟩) = 0
      rw [← inner_conj_symm, h1, map_zero]
    rw [(b z).dense_span] at hker
    have h2 : inner ℂ x u = 0 := hker (Submodule.mem_top (x := (⟨u, hu⟩ : E z)))
    rw [← inner_conj_symm, h2, map_zero]
  let B := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  have hB : ∀ a, B a = v a := fun a => by
    simp only [B, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have heig : ∀ a : Σ z : ℂ, w z, T (v a) = a.1 • v a := fun a =>
    (hEmem a.1 _).mp (b a.1 a.2).2
  have hval : ∀ a : Σ z : ℂ, w z, 0 ≤ a.1 := fun a => by
    have h := hpos.inner_nonneg_right (v a)
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 a] at h
    simpa using h
  refine ⟨_, B, fun a => a.1.re, fun a => (Complex.nonneg_iff.mp (hval a)).1, fun a => ?_⟩
  rw [hB, heig]
  congr 1
  exact Complex.ext rfl (by simpa using ((Complex.nonneg_iff.mp (hval a)).2).symm)

end basis

section trace
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
  (K : C(X × X, ℝ))

local notation "τ" => CompactKernelOperator.operator μ K

lemma integrable_of_cont {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Y E]
    (ν : Measure Y) [IsFiniteMeasure ν] {f : Y → E} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Continuous representative of the `n`-th iterate. -/
def rep (g : C(X, ℂ)) : ℕ → C(X, ℂ)
  | 0 => g
  | n + 1 => CompactKernelOperator.smoothing μ K (ContinuousMap.toLp 2 μ ℂ (rep g n))

omit [SecondCountableTopology X] in
lemma toLp_rep (g : C(X, ℂ)) (n : ℕ) :
    ContinuousMap.toLp 2 μ ℂ (rep μ K g n) = (τ ^ n) (ContinuousMap.toLp 2 μ ℂ g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ← ih]; rfl

/-- Integrals over open paths are iterates of the kernel operator. -/
lemma path_integral (n : ℕ) : ∀ h g : C(X, ℂ),
    ∫ x : Fin (n+1) → X, h (x 0) * (∏ i : Fin n, (K (x i.castSucc, x i.succ) : ℂ))
        * g (x (Fin.last n)) ∂(Measure.pi fun _ => μ)
      = ∫ x, h x * rep μ K g n x ∂μ := by
  induction n with
  | zero =>
    intro h g
    have hp := measurePreserving_funUnique μ (Fin 1)
    rw [← hp.integral_comp']
    simp [rep, MeasurableEquiv.funUnique]
  | succ n ih =>
    intro h g
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) 0
    let F : X × (Fin (n+1) → X) → ℂ := fun p =>
      h p.1 * (((K (p.1, p.2 0) : ℂ)) * (∏ i : Fin n, (K (p.2 i.castSucc, p.2 i.succ) : ℂ))
        * g (p.2 (Fin.last n)))
    have hF : Continuous F := by fun_prop
    have e1 : ∀ x : Fin (n+2) → X, h (x 0) *
        (∏ i : Fin (n+1), (K (x i.castSucc, x i.succ) : ℂ)) * g (x (Fin.last (n+1)))
        = F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => X) 0 x) := by
      intro x
      rw [Fin.prod_univ_succ]
      simp only [F, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth_apply, Fin.zero_succAbove, Fin.castSucc_zero, Fin.succ_castSucc,
        Fin.succ_last]
      ring
    simp_rw [e1]
    rw [hp.integral_comp', integral_prod _ (integrable_of_cont _ hF)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F]
    rw [integral_const_mul]
    congr 1
    have := ih (CompactKernelOperator.rowContinuous K x) g
    simp only [CompactKernelOperator.rowContinuous, ContinuousMap.coe_mk] at this
    rw [this]
    exact (CompactKernelOperator.smoothing_continuous_input μ K (rep μ K g n) x).symm

/-- The closed path integral is the integral of the diagonal of an iterate. -/
lemma cyclic_integral (hK : ∀ x y, K (x, y) = K (y, x)) (n : ℕ) :
    ∫ x : Fin (n+2) → X, ∏ i : Fin (n+2), (K (x i, x (i+1)) : ℂ) ∂(Measure.pi fun _ => μ)
      = ∫ x, inner ℂ (CompactKernelOperator.row μ K x)
          ((τ ^ n) (CompactKernelOperator.row μ K x)) ∂μ := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) 0
  let F : X × (Fin (n+1) → X) → ℂ := fun p =>
    (K (p.1, p.2 0) : ℂ) * (∏ i : Fin n, (K (p.2 i.castSucc, p.2 i.succ) : ℂ))
      * (K (p.1, p.2 (Fin.last n)) : ℂ)
  have hF : Continuous F := by fun_prop
  have e1 : ∀ x : Fin (n+2) → X, ∏ i : Fin (n+2), (K (x i, x (i+1)) : ℂ)
      = F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => X) 0 x) := by
    intro x
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp only [F, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_apply, Fin.zero_succAbove, Fin.castSucc_zero, Fin.succ_castSucc,
      Fin.succ_last, Fin.coeSucc_eq_succ, Fin.last_add_one, zero_add]
    rw [hK (x (Fin.last (n+1))) (x 0)]
    rfl
  simp_rw [e1]
  rw [hp.integral_comp', integral_prod _ (integrable_of_cont _ hF)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 := path_integral μ K n (CompactKernelOperator.rowContinuous K x)
    (CompactKernelOperator.rowContinuous K x)
  simp only [CompactKernelOperator.rowContinuous, ContinuousMap.coe_mk] at h1
  simp only [F]
  rw [h1]
  have h2 := CompactKernelOperator.smoothing_continuous_input μ K
    (rep μ K (CompactKernelOperator.rowContinuous K x) n) x
  rw [toLp_rep] at h2
  exact h2.symm

variable {μ K}

/-- **Trace formula.** Closed path integrals of at least three steps are power sums of the
eigenvalues of the kernel operator. -/
theorem trace_formula (hK : ∀ x y, K (x, y) = K (y, x)) {ι : Type}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (heig : ∀ i, τ (b i) = (lam i : ℂ) • b i) (hsym : (τ).toLinearMap.IsSymmetric) (n : ℕ) :
    HasSum (fun i => lam i ^ (n+3))
      (∫ x : Fin (n+3) → X, ∏ i : Fin (n+3), K (x i, x (i+1)) ∂(Measure.pi fun _ => μ)) := by
  let φ : ι → C(X, ℂ) := fun i => CompactKernelOperator.smoothing μ K (b i)
  have hφ : ∀ i x, φ i x = inner ℂ (CompactKernelOperator.row μ K x) (b i) := fun _ _ => rfl
  have hφL : ∀ i, ContinuousMap.toLp 2 μ ℂ (φ i) = (lam i : ℂ) • b i := fun i => heig i
  have hφ2 : ∀ i, ∫ x, ‖φ i x‖ ^ 2 ∂μ = lam i ^ 2 := by
    intro i
    have h1 := MeasureTheory.ContinuousMap.inner_toLp μ (φ i) (φ i)
    rw [hφL, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i] at h1
    have h2 : ∀ x, φ i x * conj (φ i x) = ((‖φ i x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h2] at h1
    rw [integral_complex_ofReal] at h1
    have h3 : ((lam i ^ 2 : ℝ) : ℂ) = ((∫ x, ‖φ i x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← h1]; push_cast; simp [sq]
    exact (Complex.ofReal_injective h3).symm
  have hpow : ∀ m i, (τ ^ m) (b i) = ((lam i : ℂ) ^ m) • b i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, heig, smul_smul,
        pow_succ]
  have hpowsym : ∀ m (f g : Lp ℂ 2 μ), inner ℂ ((τ ^ m) f) g = inner ℂ f ((τ ^ m) g) := by
    intro m
    induction m with
    | zero => intro f g; rfl
    | succ m ih =>
      intro f g
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      refine (hsym _ _).trans ?_
      rw [ih, ← pow_succ', pow_succ]
      rfl
  -- pointwise expansion
  have hpt : ∀ m x, HasSum (fun i => lam i ^ m * ‖φ i x‖ ^ 2)
      (inner ℂ (CompactKernelOperator.row μ K x)
        ((τ ^ m) (CompactKernelOperator.row μ K x))).re := by
    intro m x
    have h := b.hasSum_inner_mul_inner (CompactKernelOperator.row μ K x)
      ((τ ^ m) (CompactKernelOperator.row μ K x))
    have h2 := Complex.hasSum_re h
    have e : (fun i => (inner ℂ (CompactKernelOperator.row μ K x) (b i) *
        inner ℂ (b i) ((τ ^ m) (CompactKernelOperator.row μ K x))).re)
        = fun i => lam i ^ m * ‖φ i x‖ ^ 2 := by
      funext i
      rw [← hpowsym, hpow, inner_smul_left, ← hφ, ← inner_conj_symm, ← hφ, map_pow,
        Complex.conj_ofReal]
      have : φ i x * ((lam i : ℂ) ^ m * conj (φ i x))
          = ((lam i ^ m * ‖φ i x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [e] at h2
    exact h2
  -- the diagonal of the iterate is continuous
  set D : X → ℝ := fun x => (inner ℂ (CompactKernelOperator.row μ K x)
        ((τ ^ (n+1)) (CompactKernelOperator.row μ K x))).re with hD
  have hDc : Continuous D := by
    have hr := CompactKernelOperator.row_continuous μ K
    exact Complex.continuous_re.comp (hr.inner ((τ ^ (n+1)).continuous.comp hr))
  have hDi : Integrable D μ := integrable_of_cont μ hDc
  let f : ι → X → ℝ := fun i x => lam i ^ (n+1) * ‖φ i x‖ ^ 2
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x => mul_nonneg (pow_nonneg (hlam i) _) (sq_nonneg _)
  have hfi : ∀ i, Integrable (f i) μ := fun i =>
    integrable_of_cont μ (continuous_const.mul ((φ i).continuous.norm.pow 2))
  have hfI : ∀ i, ∫ x, f i x ∂μ = lam i ^ (n+3) := by
    intro i
    simp only [f]
    rw [integral_const_mul, hφ2]; ring
  have hsum : Summable (fun i => lam i ^ (n+3)) := by
    refine summable_of_sum_le (c := ∫ x, D x ∂μ) (fun i => pow_nonneg (hlam i) _) (fun F => ?_)
    simp_rw [← hfI]
    rw [← integral_finset_sum _ (fun i _ => hfi i)]
    refine integral_mono (integrable_finset_sum _ fun i _ => hfi i) hDi (fun x => ?_)
    exact sum_le_hasSum F (fun i _ => hf0 i x) (hpt (n+1) x)
  -- only countably many eigenvalues are nonzero
  let A : Set ι := Function.support (fun i => lam i ^ (n+3))
  have hA : A.Countable := hsum.countable_support
  haveI : Countable A := hA.to_subtype
  have hz : ∀ i, i ∉ A → lam i = 0 := fun i hi => by
    simpa [A, Function.mem_support] using hi
  have hptA : ∀ x, HasSum (fun i : A => f i x) (D x) := fun x => by
    refine (hasSum_subtype_iff_of_support_subset (f := fun i => f i x) (fun i hi => ?_)).mpr
      (hpt (n+1) x)
    by_contra hn
    exact hi (by simp [f, hz i hn])
  have hint := hasSum_integral_of_summable_integral_norm (μ := μ) (F := fun (i : A) x => f i x)
    (fun i => hfi i) (by
      have : (fun i : A => ∫ x, ‖f i x‖ ∂μ) = fun i : A => lam i ^ (n+3) := by
        funext i
        simp_rw [Real.norm_of_nonneg (hf0 _ _)]
        exact hfI i
      rw [this]
      exact hsum.subtype A)
  simp_rw [hfI, (hptA _).tsum_eq] at hint
  have hint2 := (hasSum_subtype_iff_of_support_subset
    (f := fun i => lam i ^ (n+3)) (s := A) subset_rfl).mp hint
  have hcyc := cyclic_integral μ K hK (n+1)
  have hreal : ∫ x : Fin (n+3) → X, ∏ i : Fin (n+3), K (x i, x (i+1)) ∂(Measure.pi fun _ => μ)
      = ∫ x, D x ∂μ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    push_cast
    refine hcyc.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    -- the diagonal is real
    have hc := (inner_conj_symm (𝕜 := ℂ) ((τ ^ (n+1)) (CompactKernelOperator.row μ K x))
      (CompactKernelOperator.row μ K x))
    rw [hpowsym] at hc
    exact (Complex.conj_eq_iff_re.mp hc).symm
  rw [hreal]
  exact hint2

end trace
end UnifiedTheory.Audit.WilsonOneBoxGap

#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.trace_formula
