import PushedPlaquetteMoments

/- Finite chains of the actual coarse probability laws. The input and output
side lengths are carried by the chain, avoiding an impossible infinite chain
of strictly decreasing positive finite lattice periods. The moment budget
amplifies; its validity is not a decay or mass-gap statement. -/
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Clay.YangMills.ExternalPushedIteration
open YM YM.Lattice YM.Wilson YM.RG MeasureTheory
open ExternalWilsonKernelNoise ExternalPushedLaw ExternalPushedPlaquetteMoments
open ExternalWilsonPlaquetteMoments

inductive BlockingChain (f : Side) : Side → Type
  | nil : BlockingChain f f
  | snoc {c d : Side} (previous : BlockingChain f c) (step : StepData d c)
      (beta : ℝ) (order : Lattice.Order) : BlockingChain f d

namespace BlockingChain
variable (G : Gauge) {f c : Side}

def valid : {c : Side} → BlockingChain f c → Prop
  | _, .nil => True
  | _, .snoc T S _ _ => valid T ∧ S.patch.Branches S.kernel G

def output (μ : Measure (Config G f)) : {c : Side} → BlockingChain f c → Measure (Config G c)
  | _, .nil => μ
  | _, .snoc T S β _ => pushedLaw G S (output μ T) β

def budget (M : ℝ) : {c : Side} → BlockingChain f c → ℝ
  | _, .nil => M
  | _, .snoc T S β l => amplification S.patch l*budget M T + 64*penaltyMoment G S β

theorem output_probability (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (T : BlockingChain f c) (h : valid G T) : IsProbabilityMeasure (output G μ T) := by
  induction T with
  | nil => exact inferInstanceAs (IsProbabilityMeasure μ)
  | snoc T S β l ih =>
    letI := ih h.1
    exact pushedLaw_probability G S (output G μ T) β (S.isKernel h.2 β)

theorem budget_nonneg (M : ℝ) (hM : 0 ≤ M) (T : BlockingChain f c) : 0 ≤ budget G M T := by
  induction T with
  | nil => exact hM
  | snoc T S β l ih =>
    exact add_nonneg (mul_nonneg (le_trans zero_le_one (amplification_gt_one S.patch l).le) ih)
      (mul_nonneg (by norm_num) (penaltyMoment_nonneg G S β))

/-- The recursively propagated majorant never improves on its starting
value. This concerns the bound, not the actual plaquette moments. -/
theorem budget_ge_initial (M : ℝ) (hM : 0 ≤ M) (T : BlockingChain f c) : M ≤ budget G M T := by
  induction T with
  | nil => exact le_rfl
  | snoc T S β l ih =>
    have hn := budget_nonneg G M hM T
    have ha := mul_le_mul_of_nonneg_right (amplification_gt_one S.patch l).le hn
    have he := penaltyMoment_nonneg G S β
    change M ≤ amplification S.patch l*budget G M T + 64*penaltyMoment G S β
    linarith

/-- Every finite chain retains a genuine probability measure and the stated
plaquette bound, without assuming that intermediate laws have Wilson form. -/
theorem output_plaquette_moment (μ : Measure (Config G f)) [IsProbabilityMeasure μ]
    (T : BlockingChain f c) (h : valid G T) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p : Face (Per f), (∫ U, G.chord (faceValue U p)^2 ∂μ) ≤ M) :
    ∀ p : Face (Per c), (∫ V, G.chord (faceValue V p)^2 ∂output G μ T) ≤ budget G M T := by
  induction T with
  | nil => exact hM
  | snoc T S β l ih =>
    letI := output_probability G μ T h.1
    intro p
    exact pushed_plaquette_moment G S (output G μ T) h.2 β l p (budget G M T)
      (budget_nonneg G M hM0 T) (ih h.1)

theorem wilson_output_plaquette_moment (T : BlockingChain f c) (h : valid G T)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) :
    ∀ p : Face (Per c), (∫ V, G.chord (faceValue V p)^2 ∂output G (law G f β) T) ≤
      budget G (plaquetteEnvelope G β r) T :=
  output_plaquette_moment G (law G f β) T h _ (plaquetteEnvelope_nonneg G β r hβ hr)
    (plaquette_moment_bound G f β r hβ hr)

def usesKernel (C : KernelChoices) : {c : Side} → BlockingChain f c → Prop
  | _, .nil => True
  | _, .snoc T S _ _ => usesKernel C T ∧ S.kernel = C

theorem valid_of_common_kernel (C : KernelChoices) (hC : ∀ P : Patch, P.Branches C G)
    (T : BlockingChain f c) (h : usesKernel C T) : valid G T := by
  induction T with
  | nil => trivial
  | snoc T S β l ih =>
    refine ⟨ih h.1, ?_⟩
    rw [h.2]
    exact hC S.patch

/-- One actual kernel works for every finite chain using that kernel. Its
existence is discharged by the upstream viable-kernel theorem. -/
theorem viable_chain_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : KernelChoices, C.penalty = κ ∧
      ∀ (f c : Side) (T : BlockingChain f c), usesKernel C T →
      ∀ (β r : ℝ), 0 < β → 0 < r →
        IsProbabilityMeasure (output G (law G f β) T) ∧
        ∀ p : Face (Per c), (∫ V, G.chord (faceValue V p)^2 ∂output G (law G f β) T) ≤
          budget G (plaquetteEnvelope G β r) T := by
  obtain ⟨C,hC,hbranches⟩ := YM.Axial.viable G κ hκ
  refine ⟨C,hC,?_⟩
  intro f c T hT β r hβ hr
  have hv := valid_of_common_kernel G C hbranches T hT
  exact ⟨output_probability G (law G f β) T hv, wilson_output_plaquette_moment G T hv β r hβ hr⟩

end BlockingChain
end UnifiedTheory.Clay.YangMills.ExternalPushedIteration
