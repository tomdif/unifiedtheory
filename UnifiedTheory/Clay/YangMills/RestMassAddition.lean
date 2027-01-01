import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Spectral support on an energy/longitudinal-momentum plane. The inputs
are additivity of the joint support and the availability of relativistic
shells arbitrarily near the lower mass edge in a local vacuum phase. -/

namespace UnifiedTheory.Clay.YangMills.RestMassAddition

open Set

section Shells
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The full one-dimensional momentum section of a mass shell. -/
def ContainsShell (S : Set (ℝ × V)) (axis : V) (μ : ℝ) : Prop :=
  ∀ k : ℝ, (Real.sqrt (μ ^ 2 + k ^ 2), k • axis) ∈ S

/-- Opposite longitudinal momenta realize every rest mass above twice μ. -/
theorem rest_from_shell {S : Set (ℝ × V)} {axis : V} {μ R : ℝ}
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hshell : ContainsShell S axis μ) (hμ : 0 ≤ μ) (hR : 2 * μ ≤ R) :
    (R, 0) ∈ S := by
  let k := Real.sqrt ((R / 2) ^ 2 - μ ^ 2)
  have hdiff : 0 ≤ (R / 2) ^ 2 - μ ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ R / 2 - μ by linarith)
      (show 0 ≤ R / 2 + μ by linarith)]
  have hk : k ^ 2 = (R / 2) ^ 2 - μ ^ 2 := Real.sq_sqrt hdiff
  have henergy : Real.sqrt (μ ^ 2 + k ^ 2) = R / 2 := by
    rw [hk, show μ ^ 2 + ((R / 2) ^ 2 - μ ^ 2) = (R / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have h := hadd _ (hshell k) _ (hshell (-k))
  have heq : (Real.sqrt (μ ^ 2 + k ^ 2), k • axis) +
      (Real.sqrt (μ ^ 2 + (-k) ^ 2), (-k) • axis) = (R, 0) := by
    apply Prod.ext <;> simp [henergy]
  rwa [heq] at h

/-- Closedness includes the threshold even when the edge is only approached
by shells and carries no eigenvector. The null-shell case permits μ = 0. -/
theorem rest_above_twice_edge [TopologicalSpace V] {S : Set (ℝ × V)} {axis : V} {m : ℝ}
    (hclosed : IsClosed S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hedge : ∀ δ : ℝ, 0 < δ → ∃ μ, 0 ≤ μ ∧ μ < m + δ ∧ ContainsShell S axis μ)
    {R : ℝ} (hR : 2 * m ≤ R) : (R, 0) ∈ S := by
  have hpre : IsClosed ((fun r : ℝ => (r, (0 : V))) ⁻¹' S) :=
    hclosed.preimage (continuous_id.prodMk continuous_const)
  have hopen : Ioi (2 * m) ⊆ (fun r : ℝ => (r, (0 : V))) ⁻¹' S := by
    intro r hr
    change 2 * m < r at hr
    obtain ⟨μ, hμ, hnear, hshell⟩ := hedge ((r - 2 * m) / 4) (by linarith)
    exact rest_from_shell hadd hshell hμ (by linarith)
  have hfull := closure_minimal hopen hpre
  rw [closure_Ioi] at hfull
  exact hfull hR

end Shells

variable {V : Type*} [Zero V]

/-- A positive rest-clock floor excludes a trial mass and gives an explicit
lower bound on the edge. The analytic Yang--Mills input is the uniform floor. -/
theorem mass_lower_from_rest_clock {S : Set (ℝ × V)} {m M t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε)
    (hrest : ∀ r : ℝ, 2 * m ≤ r → (r, 0) ∈ S)
    (hfloor : ∀ r : ℝ, (r, 0) ∈ S →
      ε ≤ (Real.exp (-t * r) - Real.exp (-t * M)) ^ 2) :
    M / 2 < m ∧
    -Real.log (Real.exp (-t * M) - Real.sqrt ε) / (2 * t) ≤ m := by
  have hM : M < 2 * m := by
    by_contra! h
    have := hfloor M (hrest M h)
    simp at this
    linarith
  have he : Real.exp (-t * (2 * m)) ≤ Real.exp (-t * M) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos ht (sub_pos.mpr hM)])
  have hsquare := hfloor (2 * m) (hrest _ le_rfl)
  have hsqrt : Real.sqrt ε ≤ Real.exp (-t * M) - Real.exp (-t * (2 * m)) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith
  have hle : Real.exp (-t * (2 * m)) ≤ Real.exp (-t * M) - Real.sqrt ε := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  constructor
  · linarith
  · apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    linarith

end UnifiedTheory.Clay.YangMills.RestMassAddition
