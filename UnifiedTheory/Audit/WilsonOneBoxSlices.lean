/-
The SU(2) (more generally: any compact group with a unitary representation) Wilson partition
function on `t × a × b × c` tori is an `IsoTorus`: axis exchange and the trace formula are theorems.
-/
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import UnifiedTheory.Audit.WilsonOneBoxTrace
import UnifiedTheory.Clay.YangMills.WilsonSlabPositivity
import UnifiedTheory.Clay.YangMills.WilsonEnergyDensity

set_option autoImplicit false
set_option linter.style.whitespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnifiedTheory.Audit.WilsonOneBoxGap
open MeasureTheory
open UnifiedTheory.Clay.YangMills
open UnifiedTheory.Clay.YangMills.WilsonCrossingKernel
open UnifiedTheory.Clay.YangMills.PositiveKernelForm
open UnifiedTheory.Clay.YangMills.KernelHilbertCompletion
open UnifiedTheory.Clay.YangMills.CountableCorrelationCompactness
open UnifiedTheory.Clay.YangMills.RegulatedGauge
open scoped ENNReal InnerProductSpace

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d]

/-- `Re tr ρ(g)`. -/
def chi (ρ : G →* Matrix.unitaryGroup d ℂ) (g : G) : ℝ := (unitaryCharacter ρ g).re

section algebra
variable (ρ : G →* Matrix.unitaryGroup d ℂ)

lemma chi_conj (g h : G) : chi ρ (g * h * g⁻¹) = chi ρ h :=
  congrArg Complex.re (UnitaryCharacterObservables.unitaryCharacter_class ρ g h)

lemma chi_inv (g : G) : chi ρ g⁻¹ = chi ρ g :=
  by simp only [chi, unitaryCharacter, map_inv, Matrix.UnitaryGroup.inv_val,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

lemma chi_comm (g h : G) : chi ρ (g * h) = chi ρ (h * g) := by
  rw [← chi_conj ρ h (g * h)]; congr 1; group

variable {A : Type} [Fintype A] (step : Fin 4 → A → A)

/-- Plaquette holonomy at `x` in the `(m,k)` plane. -/
def plaq (U : A × Fin 4 → G) (x : A) (m k : Fin 4) : G :=
  U (x, m) * U (step m x, k) * (U (step k x, m))⁻¹ * (U (x, k))⁻¹

/-- Wilson action: sum over all sites and all six planes of `Re tr` of the plaquette. -/
def action (U : A × Fin 4 → G) : ℝ :=
  ∑ x, ∑ m, ∑ k, if m < k then chi ρ (plaq step U x m k) else 0

lemma plaq_symm (U : A × Fin 4 → G) (x : A) (m k : Fin 4) :
    chi ρ (plaq step U x k m) = chi ρ (plaq step U x m k) := by
  rw [← chi_inv ρ (plaq step U x m k)]; congr 1; unfold plaq; group

lemma plaq_diag (U : A × Fin 4 → G) (x : A) (m : Fin 4) : plaq step U x m m = 1 := by
  unfold plaq; group

lemma planes_eq (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ m k, F k m = F m k) (c : ℝ)
    (hc : ∀ m, F m m = c) :
    (∑ m, ∑ k, if m < k then F m k else 0) = ((∑ m, ∑ k, F m k) - 4 * c) / 2 := by
  simp only [Fin.sum_univ_four, hc]
  rw [hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3]
  norm_num [Fin.lt_def]
  ring

lemma action_eq (U : A × Fin 4 → G) : action ρ step U =
    ∑ x, ((∑ m, ∑ k, chi ρ (plaq step U x m k)) - 4 * chi ρ 1) / 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  exact planes_eq _ (fun m k => plaq_symm ρ step U x m k) _
    (fun m => by rw [plaq_diag])

/-- Relabelling sites and directions compatibly preserves the action. -/
lemma action_relabel {A' : Type} [Fintype A'] (step' : Fin 4 → A' → A') (e : A ≃ A')
    (σ : Equiv.Perm (Fin 4)) (h : ∀ m x, step' (σ m) (e x) = e (step m x))
    (U : A' × Fin 4 → G) :
    action ρ step (fun p => U (e p.1, σ p.2)) = action ρ step' U := by
  rw [action_eq, action_eq, ← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  rw [← Equiv.sum_comp σ (fun m => ∑ k, chi ρ (plaq step' U (e x) m k))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Equiv.sum_comp σ (fun k => chi ρ (plaq step' U (e x) (σ m) k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [plaq, h]

end algebra

section measure
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

lemma reindex_preserving {J J' : Type} [Fintype J] [Fintype J'] (E : J ≃ J') :
    MeasurePreserving (fun U : J' → G => fun j => U (E j))
      (Measure.pi fun _ => compactHaar G) (Measure.pi fun _ => compactHaar G) := by
  have hm : Measurable (fun U : J' → G => fun j => U (E j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun U : J' → G => fun j => U (E j)) ⁻¹' Set.pi Set.univ s
      = Set.pi Set.univ (fun j' => s (E.symm j')) := by
    ext U; simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j' => by simpa using h (E.symm j'), fun h j => by simpa using h (E j)⟩
  rw [this, Measure.pi_pi]
  exact E.symm.prod_comp (fun j => compactHaar G (s j))

lemma integral_preserving {Y Y' : Type} [TopologicalSpace Y'] [MeasurableSpace Y]
    [MeasurableSpace Y'] [OpensMeasurableSpace Y'] {μ : Measure Y} {ν : Measure Y'}
    {f : Y → Y'} (hf : MeasurePreserving f μ ν) {F : Y' → ℝ} (hF : Continuous F) :
    ∫ y, F (f y) ∂μ = ∫ y', F y' ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable]

variable (ρ : G →* Matrix.unitaryGroup d ℂ) (hρ : Continuous (chi ρ)) (β : ℝ)

/-- The Wilson partition function: normalized Haar measure on every link. -/
def partition {A : Type} [Fintype A] (step : Fin 4 → A → A) : ℝ :=
  ∫ U : A × Fin 4 → G, Real.exp (β * action ρ step U) ∂(Measure.pi fun _ => compactHaar G)

include hρ in
omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma action_continuous {A : Type} [Fintype A] (step : Fin 4 → A → A) :
    Continuous (action ρ step) := by
  unfold action plaq
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun m _ =>
    continuous_finset_sum _ fun k _ => ?_
  split_ifs
  · exact hρ.comp (by fun_prop)
  · exact continuous_const

include hρ in
lemma partition_pos {A : Type} [Fintype A] (step : Fin 4 → A → A) :
    0 < partition ρ β step :=
  integral_exp_pos (integrable_of_cont _
    (Real.continuous_exp.comp (continuous_const.mul (action_continuous ρ hρ step))))

include hρ in
lemma partition_relabel {A A' : Type} [Fintype A] [Fintype A'] (step : Fin 4 → A → A)
    (step' : Fin 4 → A' → A') (e : A ≃ A') (σ : Equiv.Perm (Fin 4))
    (h : ∀ m x, step' (σ m) (e x) = e (step m x)) :
    partition ρ β step' = partition ρ β step := by
  have hc : Continuous fun U => Real.exp (β * action ρ step U) :=
    Real.continuous_exp.comp (continuous_const.mul (action_continuous ρ hρ step))
  have := integral_preserving (reindex_preserving (G := G) (e.prodCongr σ)) hc
  unfold partition
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only
  rw [← action_relabel ρ step step' e σ h U]
  rfl

/-! ### Time slicing -/
section slicing
variable {Sl : Type} [Fintype Sl] (sstep : Fin 3 → Sl → Sl)

/-- Space-time step: direction 0 is periodic time. -/
def tstep (n : ℕ) : Fin 4 → Fin (n+1) × Sl → Fin (n+1) × Sl :=
  fun m p => Fin.cases (p.1 + 1, p.2) (fun e => (p.1, sstep e p.2)) m

/-- Spatial potential of a time slice. -/
def pot (u : Sl × Fin 3 → G) : ℝ :=
  ∑ s, ∑ e : Fin 3, ∑ f : Fin 3, if e < f then
    chi ρ (u (s, e) * u (sstep e s, f) * (u (sstep f s, e))⁻¹ * (u (s, f))⁻¹) else 0

/-- Gauge transformation of a slice. -/
def gs (h : Sl → G) (u : Sl × Fin 3 → G) : Sl × Fin 3 → G :=
  fun p => h p.1 * u p * (h (sstep p.2 p.1))⁻¹

/-- Kinetic exponent. -/
def kin {E : Type} [Fintype E] (u v : E → G) : ℝ := ∑ e, chi ρ ((u e)⁻¹ * v e)

/-- The Wilson transfer kernel, temporal links integrated with Haar measure. -/
def kern (u v : Sl × Fin 3 → G) : ℝ :=
  Real.exp (β / 2 * pot ρ sstep u) * Real.exp (β / 2 * pot ρ sstep v) *
    ∫ h : Sl → G, Real.exp (β * kin ρ u (gs sstep h v)) ∂(Measure.pi fun _ => compactHaar G)

/-- Assemble a space-time configuration from temporal links and slices. -/
def assemble (n : ℕ) (p : (Fin (n+1) → Sl → G) × (Fin (n+1) → Sl × Fin 3 → G)) :
    (Fin (n+1) × Sl) × Fin 4 → G :=
  fun l => Fin.cases (p.1 l.1.1 l.1.2) (fun e => p.2 l.1.1 (l.1.2, e)) l.2

lemma assemble_preserving (n : ℕ) :
    MeasurePreserving (assemble (G := G) (Sl := Sl) n)
      ((Measure.pi fun _ => Measure.pi fun _ => compactHaar G).prod
        (Measure.pi fun _ => Measure.pi fun _ => compactHaar G))
      (Measure.pi fun _ => compactHaar G) := by
  have hm : Measurable (assemble (G := G) (Sl := Sl) n) := by
    refine measurable_pi_lambda _ fun l => ?_
    obtain ⟨⟨τ, s⟩, m⟩ := l
    refine Fin.cases ?_ (fun e => ?_) m
    · exact (measurable_pi_apply s).comp ((measurable_pi_apply τ).comp measurable_fst)
    · exact (measurable_pi_apply (s, e)).comp ((measurable_pi_apply τ).comp measurable_snd)
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have : assemble (G := G) (Sl := Sl) n ⁻¹' Set.pi Set.univ S
      = (Set.pi Set.univ fun τ => Set.pi Set.univ fun s => S ((τ, s), 0)) ×ˢ
        (Set.pi Set.univ fun τ => Set.pi Set.univ fun p : Sl × Fin 3 =>
          S ((τ, p.1), p.2.succ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · exact fun h => ⟨fun τ s => h ((τ, s), 0), fun τ q => h ((τ, q.1), q.2.succ)⟩
    · rintro ⟨h1, h2⟩ ⟨⟨τ, s⟩, m⟩
      refine Fin.cases ?_ (fun e => ?_) m
      · exact h1 τ s
      · exact h2 τ (s, e)
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  exact (Fin.prod_univ_succ (fun m : Fin 4 => compactHaar G (S ((τ, s), m)))).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma action_assemble (n : ℕ) (V : Fin (n+1) → Sl → G) (u : Fin (n+1) → Sl × Fin 3 → G) :
    action ρ (tstep sstep n) (assemble n (V, u)) =
      ∑ τ, (pot ρ sstep (u τ) + kin ρ (u τ) (gs sstep (V τ) (u (τ+1)))) := by
  unfold action
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold pot kin
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_succ (n := 3), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fin.sum_univ_succ (n := 3), if_neg (by simp), zero_add]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.succ_lt_succ_iff]
    rfl
  · rw [Fin.sum_univ_succ (n := 3), if_neg (by simp), zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [if_pos (Fin.succ_pos e), chi_comm]
    rfl

omit [SecondCountableTopology G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
include hρ in
lemma pot_continuous : Continuous (pot (G := G) ρ sstep) := by
  unfold pot
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun m _ =>
    continuous_finset_sum _ fun k _ => ?_
  split_ifs
  · exact hρ.comp (by fun_prop)
  · exact continuous_const

omit [SecondCountableTopology G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
include hρ in
lemma kin_continuous {E : Type} [Fintype E] :
    Continuous (fun p : (E → G) × (E → G) => kin ρ p.1 p.2) := by
  unfold kin
  exact continuous_finset_sum _ fun x _ => hρ.comp (by fun_prop)

omit [SecondCountableTopology G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Fintype Sl] in
lemma gs_continuous :
    Continuous (fun p : (Sl → G) × (Sl × Fin 3 → G) => gs sstep p.1 p.2) := by
  unfold gs; fun_prop

include hρ in
/-- **Transfer-matrix form** of the Wilson partition function. -/
lemma partition_slices (n : ℕ) : partition ρ β (tstep sstep n) =
    ∫ u : Fin (n+1) → Sl × Fin 3 → G, ∏ τ, kern ρ β sstep (u τ) (u (τ+1))
      ∂(Measure.pi fun _ => Measure.pi fun _ => compactHaar G) := by
  have hexp : Continuous fun U => Real.exp (β * action ρ (tstep sstep n) U) :=
    Real.continuous_exp.comp (continuous_const.mul (action_continuous ρ hρ _))
  unfold partition
  rw [← integral_preserving (assemble_preserving (G := G) (Sl := Sl) n) hexp]
  have hac : Continuous (assemble (G := G) (Sl := Sl) n) := by
    refine continuous_pi fun l => ?_
    obtain ⟨⟨τ, s⟩, m⟩ := l
    refine Fin.cases ?_ (fun e => ?_) m
    · exact (continuous_apply s).comp ((continuous_apply τ).comp continuous_fst)
    · exact (continuous_apply (s, e)).comp ((continuous_apply τ).comp continuous_snd)
  refine (integral_prod_symm _ (integrable_of_cont _ (hexp.comp hac))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Function.comp]
  have e1 : ∀ V : Fin (n+1) → Sl → G,
      Real.exp (β * action ρ (tstep sstep n) (assemble n (V, u))) =
      (∏ τ, Real.exp (β / 2 * pot ρ sstep (u τ)) * Real.exp (β / 2 * pot ρ sstep (u (τ+1)))) *
        ∏ τ, Real.exp (β * kin ρ (u τ) (gs sstep (V τ) (u (τ+1)))) := by
    intro V
    rw [action_assemble, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hshift : ∑ τ : Fin (n+1), β / 2 * pot ρ sstep (u (τ+1))
        = ∑ τ, β / 2 * pot ρ sstep (u τ) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) fun τ => β / 2 * pot ρ sstep (u τ)
    rw [hshift, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [e1]
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (fun τ (h : Sl → G) =>
      Real.exp (β * kin ρ (u τ) (gs sstep h (u (τ+1))))), ← Finset.prod_mul_distrib]
  rfl

end slicing
end measure
end UnifiedTheory.Audit.WilsonOneBoxGap
