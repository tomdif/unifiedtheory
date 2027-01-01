import WilsonPhaseSpectrum
import WilsonOrderedReadings

/-!
A condition on the actual ordered lattice sums. No phase, limit kernel,
heat operator, or spectral measure occurs in the condition. The comparison
itself is an open analytic problem.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Analysis YM.Word YM.Extraction Filter
open WilsonThreeReadings
open scoped NNReal Topology InnerProductSpace

variable {G : YM.Gauge} {L : YM.Register G}

def advance (w : Future L timeAxis) : ℕ → Future L timeAxis
  | 0 => w
  | n+1 => travel (advance w n) (1/2)

def pairWord (w : Future L timeAxis) (n : ℕ) : L.Word :=
  reflect (advance w n).val timeAxis ++ (advance w n).val

theorem separated (w : Future L timeAxis) (n : ℕ) : Word.distinct (pairWord w n) :=
  twoSides (advance w n).property (advance w n).property

variable (C : Family G) (f : Extraction.Order)

def reading (w : Future C.book timeAxis) (u : ℕ × ℕ × ℕ) (n : ℕ) :=
  (sample C f (pairWord w n) u).re

/-- The single signed comparison for fixed C and f. It uses one common
mass m across all words. The integer n precedes the error tolerance and
all regulator choices. -/
def Compare (m : ℝ) := RegulatorTest orderedTail (reading C f) (Real.exp (-m))

variable {S S' : YM.Table C.book} (V : Chamber S timeAxis)

theorem advanced_vector (w : Future C.book timeAxis) (n : ℕ) :
    (step V ^ n) (V.GNS.plant w) = V.GNS.plant (advance w n) := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]; rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, advance, V.atBirth]

theorem actual_limit (ho : f.Ordered C S) (hs : S.Smooth) (w : Future C.book timeAxis) (n : ℕ) :
    Tendsto (fun u => reading C f w u n) orderedTail (𝓝 (raw (step V) (V.GNS.plant w) n)) := by
  rw [raw, advanced_vector C V, norm_sq_eq_re_inner (𝕜 := ℂ), V.GNS.measure]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (ordered_value C f ho hs _ (separated w n))

theorem tail_nontrivial : orderedTail.NeBot := by
  rw [Filter.neBot_iff]
  intro he
  have h : ∀ᶠ _ in orderedTail, False := by rw [he]; simp
  obtain ⟨_, h'⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨_, h''⟩ := (eventually_curry_iff.mp h').exists
  exact h''.exists.choose_spec

/-- Sanity check on the strength of the input. It is necessary and
sufficient for the bound in the original, unselected chamber. -/
theorem comparison_iff (ho : f.Ordered C S) (hs : S.Smooth) {m : ℝ} (hm : 0 < m) :
    Compare C f m ↔ OffFixed (step V) (Real.exp (-m)) := by
  letI := tail_nontrivial
  exact regulator_iff (step V) (step_symm V) (step_le V) V.GNS.plant V.GNS.dense
    (actual_limit C f V ho hs) (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm))

variable (P : Spread V) (R : P.Resolution) (i : R.X) (Y : Chamber S' timeAxis)

theorem ordered_spectrum (ho : f.Ordered C S) (hs : S.Smooth) (hom : S.Homogeneous)
    (hi : R.receives S' i) {m : ℝ} (hm : 0 < m) (ht : Compare C f m) :
    Y.flow.ℚmeasure.region {p : E4 | 0 < p timeAxis ∧ p timeAxis < m} = 0 :=
  selected_spectrum P R i Y hom hi hm (fun w =>
    late_of_limit (actual_limit C f V ho hs w) (ht w))

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
