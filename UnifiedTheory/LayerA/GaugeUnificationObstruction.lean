/-
  Exact one-loop obstruction to equal Standard Model gauge couplings at ANY
  scale and ANY common boundary value. Coefficients are those already defined
  in PrecisionEW (three generations, one Higgs doublet, GUT-normalized U(1)).

  The broad low-energy box is an explicit hypothesis, not a derived physical
  fact. It contains the repository's recorded electroweak inputs. This is a
  one-loop result; threshold and higher-loop effects are represented by
  explicit corrections, for which a necessary size bound is proved. No bound
  on those physical corrections and no all-orders impossibility are claimed.

  Convention: a_i = 1/alpha_i, T = log(M/mu)/(2*pi).
  PDG 2025, Grand Unified Theories, Eq. (92.4):
  https://pdg.lbl.gov/2025/reviews/rpp2025-rev-guts.pdf
-/
import UnifiedTheory.LayerA.PrecisionEW

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.LayerA.GaugeUnificationObstruction

/-- The linear combination annihilating both a common boundary and SM running. -/
def invariant (a₁ a₂ a₃ : ℝ) : ℝ := 115 * a₁ - 333 * a₂ + 218 * a₃

/-- One-loop equal-boundary running. Even negative scale parameters and boundary
values are permitted, making the impossibility stronger than the physical case. -/
def OneLoopCompatible (a₁ a₂ a₃ : ℝ) : Prop :=
  ∃ U T : ℝ, a₁ = U + (PrecisionEW.b₁ : ℝ) * T ∧
    a₂ = U + (PrecisionEW.b₂ : ℝ) * T ∧
    a₃ = U + (PrecisionEW.b₃ : ℝ) * T

/-- A scale-independent necessary and sufficient condition for the affine model. -/
theorem oneLoopCompatible_iff (a₁ a₂ a₃ : ℝ) :
    OneLoopCompatible a₁ a₂ a₃ ↔ invariant a₁ a₂ a₃ = 0 := by
  constructor
  · rintro ⟨U, T, h₁, h₂, h₃⟩
    norm_num [PrecisionEW.b₁, PrecisionEW.b₂, PrecisionEW.b₃] at h₁ h₂ h₃
    unfold invariant
    linarith
  · intro hi
    unfold invariant at hi
    refine ⟨a₂ + (19 / 6) * ((6 / 23) * (a₂ - a₃)),
      (6 / 23) * (a₂ - a₃), ?_, ?_, ?_⟩ <;>
      norm_num [PrecisionEW.b₁, PrecisionEW.b₂, PrecisionEW.b₃] <;> linarith

/-- Deliberately broad inverse-coupling intervals, not statistical confidence bounds. -/
def BroadEWBox (a₁ a₂ a₃ : ℝ) : Prop :=
  58 ≤ a₁ ∧ a₁ ≤ 60 ∧ 29 ≤ a₂ ∧ a₂ ≤ 30 ∧ 8 ≤ a₃ ∧ a₃ ≤ 9

theorem invariant_bounds {a₁ a₂ a₃ : ℝ} (h : BroadEWBox a₁ a₂ a₃) :
    -1576 ≤ invariant a₁ a₂ a₃ ∧ invariant a₁ a₂ a₃ ≤ -795 := by
  rcases h with ⟨h₁l, h₁u, h₂l, h₂u, h₃l, h₃u⟩
  unfold invariant
  constructor <;> linarith

/-- Changing the common boundary or unification scale cannot fit this box. -/
theorem no_oneLoop_unification {a₁ a₂ a₃ : ℝ} (h : BroadEWBox a₁ a₂ a₃) :
    ¬ OneLoopCompatible a₁ a₂ a₃ := by
  intro hc
  have hz := (oneLoopCompatible_iff a₁ a₂ a₃).mp hc
  have hb := (invariant_bounds h).2
  linarith

/-- Subtracting correction terms removes their invariant contribution exactly. -/
theorem invariant_sub (a₁ a₂ a₃ d₁ d₂ d₃ : ℝ) :
    invariant (a₁ - d₁) (a₂ - d₂) (a₃ - d₃) =
      invariant a₁ a₂ a₃ - invariant d₁ d₂ d₃ := by
  unfold invariant
  ring

/-- All effects beyond the equal-boundary one-loop model must supply this mismatch. -/
theorem correction_invariant {a₁ a₂ a₃ d₁ d₂ d₃ : ℝ}
    (h : BroadEWBox a₁ a₂ a₃)
    (hc : OneLoopCompatible (a₁ - d₁) (a₂ - d₂) (a₃ - d₃)) :
    -1576 ≤ invariant d₁ d₂ d₃ ∧ invariant d₁ d₂ d₃ ≤ -795 := by
  have hz := (oneLoopCompatible_iff _ _ _).mp hc
  rw [invariant_sub] at hz
  have hb := invariant_bounds h
  constructor <;> linarith [hb.1, hb.2]

/-- A uniform absolute correction budget must be at least 265/222, in units
of inverse alpha. This is a necessary bound, not a calculation of corrections. -/
theorem correction_budget_lower_bound {a₁ a₂ a₃ d₁ d₂ d₃ ε : ℝ}
    (h : BroadEWBox a₁ a₂ a₃)
    (hc : OneLoopCompatible (a₁ - d₁) (a₂ - d₂) (a₃ - d₃))
    (h₁ : |d₁| ≤ ε) (h₂ : |d₂| ≤ ε) (h₃ : |d₃| ≤ ε) :
    (265 / 222 : ℝ) ≤ ε := by
  have hb := (correction_invariant h hc).2
  unfold invariant at hb
  rcases abs_le.mp h₁ with ⟨h₁l, h₁u⟩
  rcases abs_le.mp h₂ with ⟨h₂l, h₂u⟩
  rcases abs_le.mp h₃ with ⟨h₃l, h₃u⟩
  linarith

/-- Corrections of at most one inverse-alpha unit per coupling cannot suffice. -/
theorem no_oneLoop_unification_with_unit_corrections {a₁ a₂ a₃ d₁ d₂ d₃ : ℝ}
    (h : BroadEWBox a₁ a₂ a₃) (h₁ : |d₁| ≤ 1) (h₂ : |d₂| ≤ 1) (h₃ : |d₃| ≤ 1) :
    ¬ OneLoopCompatible (a₁ - d₁) (a₂ - d₂) (a₃ - d₃) := by
  intro hc
  have hb := correction_budget_lower_bound h hc h₁ h₂ h₃
  norm_num at hb

/-- A common shift cannot repair the mismatch, however large it is. -/
theorem no_oneLoop_unification_with_common_correction {a₁ a₂ a₃ : ℝ}
    (h : BroadEWBox a₁ a₂ a₃) (d : ℝ) :
    ¬ OneLoopCompatible (a₁ - d) (a₂ - d) (a₃ - d) := by
  intro hc
  have hb := (correction_invariant h hc).2
  have hz : invariant d d d = 0 := by unfold invariant; ring
  rw [hz] at hb
  norm_num at hb

/-- The nonuniversal correction spread must be at least 265/111. -/
theorem correction_spread_lower_bound {a₁ a₂ a₃ d₁ d₂ d₃ m M : ℝ}
    (h : BroadEWBox a₁ a₂ a₃)
    (hc : OneLoopCompatible (a₁ - d₁) (a₂ - d₂) (a₃ - d₃))
    (h₁ : m ≤ d₁) (h₂ : d₂ ≤ M) (h₃ : m ≤ d₃) :
    (265 / 111 : ℝ) ≤ M - m := by
  have hb := (correction_invariant h hc).2
  unfold invariant at hb
  linarith

/-- The uniform budget bound is sharp for the stated broad box. This corner
witness is algebraic; it is not a physical mechanism for the corrections. -/
theorem broad_box_budget_sharp :
    BroadEWBox 60 29 9 ∧
    OneLoopCompatible (60 - (-(265 / 222))) (29 - 265 / 222) (9 - (-(265 / 222))) := by
  constructor
  · norm_num [BroadEWBox]
  · rw [oneLoopCompatible_iff]
    norm_num [invariant]

/-- Exact arithmetic for the inputs recorded in `unification_running_test.py`:
alpha_em^-1 = 127.951, sin² theta = 0.23122, alpha_s = 0.1180.
Their empirical interpretation remains external to Lean. -/
theorem recorded_inputs_in_box :
    BroadEWBox ((3 / 5) * (127951 / 1000) * (1 - 23122 / 100000))
      ((127951 / 1000) * (23122 / 100000)) (1 / (118 / 1000)) := by
  norm_num [BroadEWBox]

theorem recorded_inputs_not_oneLoop_compatible :
    ¬ OneLoopCompatible ((3 / 5) * (127951 / 1000) * (1 - 23122 / 100000))
      ((127951 / 1000) * (23122 / 100000)) (1 / (118 / 1000)) :=
  no_oneLoop_unification recorded_inputs_in_box

/-- The repaired 1/g² convention agrees exactly with FineStructure's 1/alpha₂. -/
theorem inverseCoupling_matches_fineStructure :
    4 * Real.pi * CouplingUnification.inverseCoupling 1 (19 / 6) 39 =
      FineStructure.inv_alpha_2_MZ := by
  unfold CouplingUnification.inverseCoupling FineStructure.inv_alpha_2_MZ
  have hp := Real.pi_ne_zero
  norm_num only [Nat.cast_ofNat, one_div_one]
  field_simp
  ring

end UnifiedTheory.LayerA.GaugeUnificationObstruction
