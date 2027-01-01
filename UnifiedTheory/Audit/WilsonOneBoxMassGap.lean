/-
# One box controls the lattice Yang–Mills mass gap in every larger volume

Final statements, with no abstract interface: the hypothesis is a single inequality between two
Wilson partition functions, the conclusion is a spectral gap of the actual Wilson transfer
operator on every spatial torus of side at least `2t`.

* `one_box_mass_gap`      : any compact group, any continuous unitary representation.
* `continuum_mass_gap_of_boxes` : along any sequence of couplings and spacings, boxes of bounded
  physical size give one physical gap for all cutoffs and volumes.
* `strong_coupling_mass_gap`    : the hypothesis is satisfiable (unconditional small-`β` gap).
* `SU2.one_box_mass_gap`        : the `SU(2)` instance.

The hypothesis is NOT proved here at weak coupling. That is the open problem.
-/
import UnifiedTheory.Audit.WilsonOneBoxTransfer

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace

section operator
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` has a normalized ground state, and contracts its orthogonal complement by `exp (-m)`
relative to the ground-state eigenvalue. For a transfer matrix this is a mass gap `≥ m`. -/
def HasGap (T : H →L[ℂ] H) (m : ℝ) : Prop :=
  ∃ Ω : H, ‖Ω‖ = 1 ∧ ∃ Λ : ℝ, 0 < Λ ∧ T Ω = (Λ : ℂ) • Ω ∧
    ∀ f : H, inner ℂ Ω f = 0 → ‖T f‖ ≤ Real.exp (-m) * Λ * ‖f‖

lemma parseval {ι : Type} (b : HilbertBasis ι ℂ H) (v : H) :
    HasSum (fun i => ‖inner ℂ (b i) v‖ ^ 2) (‖v‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner v v)
  have e : (fun i => (inner ℂ v (b i) * inner ℂ (b i) v).re)
      = fun i => ‖inner ℂ (b i) v‖ ^ 2 := by
    funext i
    rw [← inner_conj_symm v (b i), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [e] at h
  have e2 : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rwa [e2] at h

lemma hasGap_of_eigen (T : H →L[ℂ] H) (D : EigenData T)
    (hsym : (T : H →ₗ[ℂ] H).IsSymmetric) (k : D.ι) (m : ℝ) (hk : 0 < D.lam k)
    (h : ∀ i, i ≠ k → D.lam i ≤ Real.exp (-m) * D.lam k) : HasGap T m := by
  refine ⟨D.b k, D.b.orthonormal.1 k, D.lam k, hk, D.eig k, fun f hf => ?_⟩
  set q := Real.exp (-m) * D.lam k with hq
  have hq0 : 0 ≤ q := (mul_pos (Real.exp_pos _) hk).le
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq0 (norm_nonneg _))).mp ?_
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (parseval D.b (T f)) ((parseval D.b f).mul_left (q ^ 2))
  have e : inner ℂ (D.b i) (T f) = (D.lam i : ℂ) * inner ℂ (D.b i) f := by
    have h1 : inner ℂ (T (D.b i)) f = inner ℂ (D.b i) (T f) := hsym (D.b i) f
    rw [← h1, D.eig, inner_smul_left, Complex.conj_ofReal]
  rw [e]
  by_cases hik : i = k
  · rw [hik, hf]; simp
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (D.nonneg i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (D.nonneg i) (h i hik) 2) (sq_nonneg _)

end operator

section general
variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : G →* Matrix.unitaryGroup d ℂ) (hρ : Continuous (chi ρ)) (β : ℝ)

/-- The Wilson transfer operator on the cubic spatial torus of side `L`. -/
abbrev boxTransfer (L : ℕ) := transfer ρ hρ β (boxStep (L-1) (L-1) (L-1))

/-- The one-box test: on the `t × (2t)³` torus, doubling Euclidean time costs at most
`h₂(x) = 2 log(1+e^{-x}) - log(1+e^{-2x})` in log partition function. -/
def OneBox (t : ℕ) (x : ℝ) : Prop :=
  g x * torusZ ρ β t (2*t) (2*t) (2*t) ^ 2 ≤ torusZ ρ β (2*t) (2*t) (2*t) (2*t)

/-- **One box controls all larger volumes.** -/
theorem one_box_mass_gap (hβ : 0 ≤ β) {t : ℕ} {x : ℝ} (ht : 1000 ≤ t) (hx : 11 ≤ x)
    (h : OneBox ρ β t x) (L : ℕ) (hL : 2 * t ≤ L) :
    HasGap (boxTransfer ρ hρ β L) ((x - 301/100) / t) := by
  obtain ⟨k, hk, hi⟩ :=
    IsoTorus.one_box_gap (S := wilsonTorus ρ hρ β hβ) ht hx h L hL
  exact hasGap_of_eigen _ (eigenData ρ hρ β (boxStep (L-1) (L-1) (L-1)) hβ)
    (transfer_positive ρ hρ β _ hβ).isSymmetric k _ hk hi

/-- **Boxes of bounded physical size give a cutoff- and volume-uniform physical gap.** With
lattice spacing `a n` at coupling `β n`, the lattice gap is at least `a n * (x-3.01)/R`. -/
theorem continuum_mass_gap_of_boxes (β a : ℕ → ℝ) (t : ℕ → ℕ) {x R : ℝ}
    (hβ : ∀ n, 0 ≤ β n) (ha : ∀ n, 0 < a n) (ht : ∀ n, 1000 ≤ t n)
    (hR : ∀ n, a n * t n ≤ R) (hx : 11 ≤ x) (h : ∀ n, OneBox ρ (β n) (t n) x) :
    ∀ n L, 2 * t n ≤ L → HasGap (boxTransfer ρ hρ (β n) L) (a n * ((x - 301/100) / R)) := by
  intro n L hL
  obtain ⟨k, hk, hi⟩ := IsoTorus.uniform_physical_gap
    (fun n => wilsonTorus ρ hρ (β n) (hβ n)) a t ha ht hR hx h n L hL
  exact hasGap_of_eigen _ (eigenData ρ hρ (β n) (boxStep (L-1) (L-1) (L-1)) (hβ n))
    (transfer_positive ρ hρ (β n) _ (hβ n)).isSymmetric k _ hk hi

lemma g_lt_one (x : ℝ) : g x < 1 := by
  have h := Real.exp_pos (-x)
  unfold g
  rw [div_lt_one (by positivity)]
  nlinarith

include hρ in
lemma torusZ_continuous (t a b c : ℕ) : Continuous (fun β => torusZ ρ β t a b c) := by
  have hA := action_continuous ρ hρ (tstep (boxStep (a-1) (b-1) (c-1)) (t-1))
  have hj : Continuous (Function.uncurry fun (β : ℝ)
      (U : (Fin (t-1+1) × Sp (a-1) (b-1) (c-1)) × Fin 4 → G) =>
        Real.exp (β * action ρ (tstep (boxStep (a-1) (b-1) (c-1)) (t-1)) U)) :=
    Real.continuous_exp.comp (continuous_fst.mul (hA.comp continuous_snd))
  have := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : (Fin (t-1+1) × Sp (a-1) (b-1) (c-1)) × Fin 4 => compactHaar G)
    hj isCompact_univ
  simpa only [Measure.restrict_univ] using this

lemma torusZ_zero (t a b c : ℕ) : torusZ ρ 0 t a b c = 1 := by
  simp [torusZ, partition]

/-- **Non-vacuity**: for small `β` the test holds, giving an unconditional volume-uniform gap.
(Strong coupling only; `β₀` is not quantified and this says nothing about the continuum.) -/
theorem strong_coupling_mass_gap {x : ℝ} (hx : 11 ≤ x) :
    ∃ β₀ > 0, ∀ β, 0 ≤ β → β < β₀ → ∀ L, 2000 ≤ L →
      HasGap (boxTransfer ρ hρ β L) ((x - 301/100) / 1000) := by
  have hc : Continuous fun β => torusZ ρ β 2000 2000 2000 2000
      - g x * torusZ ρ β 1000 2000 2000 2000 ^ 2 :=
    (torusZ_continuous ρ hρ _ _ _ _).sub
      (continuous_const.mul ((torusZ_continuous ρ hρ _ _ _ _).pow 2))
  have h0 : 0 < torusZ ρ 0 2000 2000 2000 2000 - g x * torusZ ρ 0 1000 2000 2000 2000 ^ 2 := by
    rw [torusZ_zero, torusZ_zero]; linarith [g_lt_one x]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds h0)
  refine ⟨ε, hε, fun β hβ hlt L hL => ?_⟩
  have hmem : β ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hβ]; exact hlt
  have h1 : 0 < torusZ ρ β 2000 2000 2000 2000 - g x * torusZ ρ β 1000 2000 2000 2000 ^ 2 :=
    hball hmem
  have h2 : OneBox ρ β 1000 x := by unfold OneBox; norm_num; linarith
  exact_mod_cast one_box_mass_gap ρ hρ β hβ (le_refl 1000) hx h2 L (by omega)

end general

namespace SU2
open SU2QuaternionEquivalence

/-- The defining representation. -/
def defining : SU2 →* Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup

lemma chi_defining (A : SU2) : chi defining A = (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)).re :=
  rfl

lemma chi_defining_continuous : Continuous (chi defining) :=
  Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)

/-- The `SU(2)` Wilson theory with weight `exp (β Σ_p Re tr U_p)` (standard `β_W = 2β`). -/
theorem one_box_mass_gap {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} {x : ℝ} (ht : 1000 ≤ t) (hx : 11 ≤ x)
    (h : OneBox defining β t x) (L : ℕ) (hL : 2 * t ≤ L) :
    HasGap (boxTransfer defining chi_defining_continuous β L) ((x - 301/100) / t) :=
  WilsonOneBoxGap.one_box_mass_gap defining chi_defining_continuous β hβ ht hx h L hL

theorem strong_coupling_mass_gap {x : ℝ} (hx : 11 ≤ x) :
    ∃ β₀ > 0, ∀ β, 0 ≤ β → β < β₀ → ∀ L, 2000 ≤ L →
      HasGap (boxTransfer defining chi_defining_continuous β L) ((x - 301/100) / 1000) :=
  WilsonOneBoxGap.strong_coupling_mass_gap defining chi_defining_continuous hx

end SU2
end UnifiedTheory.Audit.WilsonOneBoxGap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.one_box_mass_gap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.continuum_mass_gap_of_boxes
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.one_box_mass_gap
#print axioms UnifiedTheory.Audit.WilsonOneBoxGap.SU2.strong_coupling_mass_gap
