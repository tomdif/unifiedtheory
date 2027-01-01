/-
Scalar certificates for WINDING_VACUUM_SELECTION.md. The spectral and
trace estimates supplying the hypotheses are written proofs in the note.
-/
import UnifiedTheory.Audit.ConservedFluxShapes
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace UnifiedTheory.Audit.WindingVacuumSelection
open UnifiedTheory.Audit.ConservedFluxShapes
noncomputable section

def benefit : ℝ := 6 * (Real.sqrt 2 - 1)

theorem benefit_bounds : 2.4852 < benefit ∧ benefit < 2.4853 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have hl : 1.4142 < Real.sqrt 2 := by
    by_contra! hc
    nlinarith
  have hu : Real.sqrt 2 < 1.414215 := by
    by_contra! hc
    nlinarith
  unfold benefit
  constructor <;> linarith

/-- The periodic single-particle energies are -6, 0, 0, 6. -/
theorem periodic_bound {a d : ℝ} (ha : a ≤ 1) (hd : 0 ≤ d) :
    6 ≤ 12 - 6 * a + 6 * d := by linarith

/-- Fill the two negative antiperiodic modes, with no number constraint. -/
theorem antiperiodic_bound {a b c d : ℝ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    6 - benefit ≤ 12 - 3 * Real.sqrt 2 * (a + b - c - d) := by
  have h : a + b - c - d ≤ 2 := by linarith
  unfold benefit
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]

theorem filled_modes :
    12 - 3 * Real.sqrt 2 * (1 + 1 - 0 - 0) = 6 - benefit := by
  unfold benefit
  ring

/-- Factor r ^ (2n) is common. At n=0 the centered inequality is equality
by evenness, using mu(1) ^ 2 = 1 - a ^ 2. -/
theorem shifted_product {a n : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) :
    (1 + (n - 1) * a) * (1 + (n + 1) * a) ≥ (1 - a ^ 2) * (1 + n * a) ^ 2 := by
  have h : 0 ≤ a ^ 2 * (n * a) * (2 + n * a) := by positivity
  linarith only [h]

theorem unit_identity {r : ℝ} :
    (2 * r / (1 + r ^ 2)) ^ 2 = 1 - ((1 - r ^ 2) / (1 + r ^ 2)) ^ 2 := by
  have h : 0 < 1 + r ^ 2 := by positivity
  field_simp
  ring

/-- d is a one-arm price on absolute winding. For the finite transfer
the opposite-sign two-arm block supplies a lower envelope by reflection. -/
def net (d : ℕ → ℝ) (m : ℕ) := d m - if m % 2 = 1 then benefit else 0

def dominates (d : ℕ → ℝ) (margin : ℝ) : Prop :=
  (∀ m, 0 ≤ d m) ∧ d 1 + margin ≤ benefit ∧
    ∀ m, 3 ≤ m → d 1 + margin ≤ d m

theorem arm_bound {d : ℕ → ℝ} {s : ℝ} (h : dominates d s) {m : ℕ} (hm : m ≠ 1) :
    net d 1 + s ≤ net d m := by
  simp only [net, show (1 : ℕ) % 2 = 1 by decide, if_true]
  split
  · have h3 : 3 ≤ m := by omega
    linarith [h.2.2 m h3]
  · linarith [h.1 m, h.2.1]

theorem pair_bound {d : ℕ → ℝ} {s : ℝ} (h : dominates d s) (hs : 0 ≤ s)
    {m n : ℕ} (hmn : m ≠ 1 ∨ n ≠ 1) (u v : ℝ) (hv : 0 < v) :
    2 * net d 1 + 0.01 + (s - 0.01) ≤
      net d m + net d n + 0.005 * cost m n u v := by
  have hc : 0 ≤ cost m n u v := by unfold cost; positivity
  have hmin : ∀ i : ℕ, net d 1 ≤ net d i := by
    intro i
    by_cases hi : i = 1
    · rw [hi]
    · linarith [arm_bound h hi]
  rcases hmn with hm|hn
  · linarith [arm_bound h hm, hmin n]
  · linarith [arm_bound h hn, hmin m]

theorem optimal_shape (u v : ℝ) (hv : 0 < v) :
    0.01 ≤ 0.005 * cost 1 1 u v ∧
    (0.005 * cost 1 1 u v = 0.01 ↔ u = 0 ∧ v = 1) := by
  have h := (two_charges 1 1 u v (by norm_num) (by norm_num) hv).2
  norm_num at h
  refine ⟨by linarith [h.1], ?_⟩
  rw [← h.2]
  constructor <;> intro he <;> linarith

def g2 : ℝ := (0.83 : ℝ) ^ 2

/-- The coarse bounds valid for 0 < g sqrt(step) ≤ 0.1 suffice. -/
theorem finite_margin {d : ℕ → ℝ} (h0 : ∀ m, 0 ≤ d m) (h1 : d 1 ≤ 10 * g2 / 3)
    (h3 : ∀ m, 3 ≤ m → 3.7 * g2 ≤ d m) : dominates d 0.18 := by
  refine ⟨h0, ?_, ?_⟩
  · unfold g2 at *
    linarith [benefit_bounds.1]
  · intro m hm
    specialize h3 m hm
    unfold g2 at *
    linarith

theorem limiting_margin {d : ℕ → ℝ} (h : ∀ m : ℕ, 23 * g2 * m ^ 2 / 8 ≤ d m)
    (h1 : d 1 ≤ 3 * g2) : dominates d 0.418 := by
  refine ⟨fun m => le_trans ?_ (h m), ?_, ?_⟩
  · unfold g2
    positivity
  · unfold g2 at *
    linarith [benefit_bounds.1]
  · intro m hm
    have hr : 3 ≤ (m : ℝ) := by exact_mod_cast hm
    specialize h m
    unfold g2 at *
    nlinarith

theorem fixed_shape_gap_bounds {delta : ℝ} (hl : 23 * g2 / 8 ≤ delta) (hu : delta ≤ 3 * g2) :
    0.413 < benefit - delta - 0.005 ∧ benefit - delta - 0.005 < 0.5 := by
  unfold g2 at *
  constructor <;> linarith [benefit_bounds.1, benefit_bounds.2]

/-- At the central clamped shape the marker energy is additive. -/
def center (d : ℕ → ℝ) (m : ℕ) := net d m + 0.005 * (m : ℝ) ^ 2

theorem center_order {d : ℕ → ℝ} (h : ∀ m : ℕ, 23 * g2 * m ^ 2 / 8 ≤ d m)
    (h0 : d 0 = 0) (h1 : d 1 ≤ 3 * g2) :
    center d 1 < center d 0 ∧
    center d 0 - center d 1 = benefit - d 1 - 0.005 ∧
    ∀ m, 2 ≤ m → center d 0 < center d m := by
  have hz : center d 0 = 0 := by norm_num [center, net, h0]
  have hu : center d 1 = d 1 - benefit + 0.005 := by norm_num [center, net]
  rw [hz, hu]
  unfold g2 at *
  refine ⟨by linarith [benefit_bounds.1], by ring, ?_⟩
  intro m hm
  have hr : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  specialize h m
  unfold center net
  split <;> nlinarith [benefit_bounds.2]

def hopping : ℝ := 1 / (2 * g2)
def diag (k : ℝ) := g2 * (2 * k ^ 2 - k + 3) + 2 * hopping

theorem weighted_edge (a b : ℝ) : 2 * a * b ≤ a ^ 2 / 4 + 4 * b ^ 2 := by
  nlinarith [sq_nonneg (a / 2 - 2 * b)]

/-- With k=0 removed, use row weights 4 for |k|=1 and 1 farther out. -/
theorem half_line_rows :
    4 < diag 1 - hopping / 4 ∧ 4 < diag 2 - 5 * hopping ∧ 4 < diag 3 - 2 * hopping := by
  norm_num [diag, hopping, g2]

theorem diagonal_tail (k : ℝ) (hk : 3 ≤ k) : diag 3 ≤ diag k := by
  unfold diag g2
  nlinarith

theorem diagonal_reflection (k : ℝ) (hk : 0 ≤ k) : diag k ≤ diag (-k) := by
  unfold diag g2
  linarith

/-- Rayleigh quotient on the three-site vector (2,6,3). -/
theorem trial_energy :
    (4 * diag (-1) + 36 * diag 0 + 9 * diag 1 - 60 * hopping) / 49 < 3 := by
  norm_num [diag, hopping, g2]

end
end UnifiedTheory.Audit.WindingVacuumSelection
