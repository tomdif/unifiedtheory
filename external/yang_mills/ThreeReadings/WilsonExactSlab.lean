import WilsonObserved
import WilsonCut

/-!
Assemble all fixed pair readings and a four-copy norm into one open slab, before any quadrature limit.
The measured strip is indexed by the actual side of the lattice.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix Unitary
open scoped Matrix ComplexConjugate

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings

def OnStrip (T : Strip) (W P K : ℕ) (B₄ : ℂ) (B₂ : ℕ → ℂ) : Prop :=
  ∃ S : Slab T.State, B₄.re = (joinFour T.Q S (P-4*W)).re ∧
    ∀ r, r ≤ K → (B₂ r).re = (joinTwo T.Q S r (P-2*W-r)).re

theorem stack_slab (G : YM.Gauge) (k : ℕ) (n : Side) (β : ℝ) (D : Side) (P W K : ℕ)
    (h : n.val = D.val*P) (hW : 4*W+K < P)
    (A : SiteField G n → ℂ) (hA : LocalOn (intervalSites n (D.val*W)) A)
    (B₄ : SiteField G n → ℂ) (B₂ : ℕ → SiteField G n → ℂ)
    (h₄ : ∀ U, B₄ U = fourField G n A (D.val*W) U)
    (h₂ : ∀ r, r ≤ K → ∀ U, B₂ r U = twoField G n A (D.val*r) U) :
    OnStrip (nativeStrip G k n β D) W P K (nativeNumerator G k n β B₄)
      (fun r => nativeNumerator G k n β (B₂ r)) := by
  rw [funext h₄]
  refine ⟨openSlab G k n β (restriction G k n A) (D.val*W), ?_, ?_⟩
  · have h4 : 4*(D.val*W) ≤ n.val := by
      rw [h, show 4*(D.val*W) = D.val*(4*W) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact congrArg Complex.re (observe_four G k n β _ D (W:=W) h (by omega)
      (four_observed G k n A hA h4))
  · intro r hr
    dsimp only
    rw [funext (h₂ r hr)]
    have h2 : 2*(D.val*W)+D.val*r ≤ n.val := by
      rw [h, show 2*(D.val*W)+D.val*r = D.val*(2*W+r) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    exact observe_pair G k n β _ D (W:=W) r h (by omega) (two_observed G k n A hA h2)

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

theorem measurement_eq (u : Index) (k : ℕ) :
    measurement C f u k =
      nativeStrip G k (C.side (f.mesh u.2.2) (f.per u.2.1))
        (C.beta (f.mesh u.2.2) (f.per u.2.1)) (C.S.denominator (f.mesh u.2.2)) := by
  unfold measurement torusStrip
  dsimp only
  rw [ticks_side]
  rfl

theorem side_clock (N b : ℕ) :
    (C.side N (f.per b)).val = (C.S.denominator N).val * (2*halfPeriod C f b) := by
  rw [period_eq, mul_comm]
  rfl

end UnifiedTheory.Clay.YangMills.WilsonBox
end
