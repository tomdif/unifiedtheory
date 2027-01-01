import WilsonCrossTrace
import WilsonTick
import WilsonTraceCells

/-! An unconditional comparison for every positive Wilson time step.
The price range is summed only over temporal faces crossing this step. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM Matrix

variable (G : YM.Gauge) (k : ℕ)
variable {E S : Type} [Fintype E] (src dst : E → S)
variable (β : ℝ) (V : (E → Letter G k) → ℝ)

def linkFactor (β : ℝ) (n : ℕ) := contrast (2*((n:ℝ)*2)*|β|)

theorem linkFactor_nonneg (n : ℕ) : 0 ≤ linkFactor β n := contrast_nonneg (by positivity)

theorem linkFactor_lt (n : ℕ) : linkFactor β n < 1 := contrast_lt _

theorem linkFactor_le (n : ℕ) : linkFactor β n ≤ 2*(n:ℝ)*|β| :=
  (contrast_le (by positivity : 0 ≤ 2*((n:ℝ)*2)*|β|)).trans_eq (by ring)

theorem timeCost_range (X Y : E → Letter G k) (g : S → Letter G k) :
    0 ≤ timeCost G k src dst X Y g ∧ timeCost G k src dst X Y g ≤ (Fintype.card E:ℝ)*2 := by
  refine ⟨Finset.sum_nonneg (fun _ _ => (G.price_range _).1), ?_⟩
  have he : (Fintype.card E:ℝ)*2 = ∑ _ : E, (2:ℝ) := by simp
  rw [he]
  exact Finset.sum_le_sum fun _ _ => (G.price_range _).2

variable [Fintype S] [DecidableEq S]

theorem tick_cross : CrossBound (Matrix.of (tickReal G k src dst β V))
    (linkFactor β (Fintype.card E)) := by
  have he : Matrix.of (tickReal G k src dst β V) =
      localKernel (endWeight G k β V) (fieldWeight G k) (timeCost G k src dst) β := by
    ext X Y
    exact tickReal_factor G k src dst β V X Y
  rw [he]
  exact local_cross _ _ _ _ (endWeight_pos G k β V) (fieldWeight_pos G k)
    (timeCost_range G k src dst)

variable [DecidableEq E]

theorem tick_cost_cross (D : ℕ) (hD : 0 < D) (p : ℕ) (hp : 0 < p) :
    cost (asCell (tickStrip G k src dst β V D hD)) p ≤
    2*(linkFactor β (Fintype.card E))^(D*(2*p))/
      (1-(linkFactor β (Fintype.card E))^(D*(2*p))) := by
  let A := tickStrip G k src dst β V D hD
  rw [cost, trace_value, trace_value]
  exact partition_cross_log (Q := tick G k src dst β V) (tick_apply G k src dst β V)
    (tick_cross G k src dst β V) hD hp (linkFactor_nonneg β _)
    (linkFactor_lt β _) (partition_pos A p) (partition_pos A (2*p))

end UnifiedTheory.Clay.YangMills.WilsonBox
end
