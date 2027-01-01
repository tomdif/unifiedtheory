/- Distance-sensitive response control for arbitrary values of the three
actual transverse links, not only the specially selected witness moves. -/
import UnifiedTheory.Clay.YangMills.WilsonWitnessMarginalCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonSpokeContinuity
noncomputable section
open RegulatedGauge PeriodicLattice4 PeriodicTimeReflection WilsonUniformVariance
open SingleLinkWilsonOscillation WilsonSingleLinkStaples WilsonStapleSpokes
open WilsonLatticeResponseWitness SU2PairedResponseWitness
open scoped Quaternion

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- The new staple required to set its controlling link to an arbitrary value. -/
def adjustedStaple (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) : Q :=
  if s then v*(linkValue n Q U (spokeBase n s x ν) ν)⁻¹*active n s U x μ ν
  else v⁻¹*linkValue n Q U (spokeBase n s x ν) ν*active n s U x μ ν

omit [NeZero n] [Fact (1 < n)] in
theorem replacement_adjusted (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) :
    replacement n s U x μ ν (adjustedStaple n s U x μ ν v) = v := by
  cases s <;> simp only [replacement, adjustedStaple, Bool.false_eq_true, ↓reduceIte] <;> group

omit [NeZero n] [Fact (1 < n)] in
theorem replace_eq_change (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) :
    replaceLink n Q U (spokeBase n s x ν) ν v =
      change n s U x μ ν (adjustedStaple n s U x μ ν v) := by
  rw [change, replacement_adjusted]

omit [NeZero n] [Fact (1 < n)] in
theorem adjusted_chord (s : Bool) (U : Configuration (Vertex n) Q) (x : Vertex n)
    (μ ν : Fin 4) (v : Q) :
    ‖(adjustedStaple n s U x μ ν v : ℍ)-(active n s U x μ ν : ℍ)‖ =
      ‖(v : ℍ)-(linkValue n Q U (spokeBase n s x ν) ν : ℍ)‖ := by
  rw [← replacement_chord, replacement_adjusted]

omit [NeZero n] in
theorem response_replace_chord (β : ℝ) (hβ : 0 ≤ β) (s : Bool)
    (U : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (p a : Plane) (hp : p ∈ planes μ) (ha : a ∈ planes μ) (v : Q) :
    |latticeResponse n β s x μ p
        (replaceLink n Q U (spokeBase n s x (transverse μ a)) (transverse μ a) v) -
      latticeResponse n β s x μ p U| ≤
      4*β*‖(v : ℍ)-(linkValue n Q U (spokeBase n s x (transverse μ a)) (transverse μ a) : ℍ)‖ := by
  rw [replace_eq_change, response_change n β s U x μ p a hp ha]
  have h := response_lipschitz β hβ
    (active n (!s) U x μ (transverse μ p)) (stapleSum n U x μ)
    (stapleSum n U x μ + ((adjustedStaple n s U x μ (transverse μ a) v : ℍ)-
      (active n s U x μ (transverse μ a) : ℍ)))
    (CStarRing.norm_of_mem_unitary (active n (!s) U x μ (transverse μ p)).property)
  rw [add_sub_cancel_left, adjusted_chord] at h
  exact h

omit [NeZero n] in
theorem response_coordinate_chord (β : ℝ) (hβ : 0 ≤ β) (s : Bool)
    (U W : Configuration (Vertex n) Q) (x : Vertex n) (μ : Fin 4)
    (p a : Plane) (hp : p ∈ planes μ) (ha : a ∈ planes μ)
    (hUW : ∀ e, e ≠ selectedLink n (spokeBase n s x (transverse μ a)) (transverse μ a) →
      W e = U e) :
    |latticeResponse n β s x μ p W-latticeResponse n β s x μ p U| ≤
      4*β*‖(W (selectedLink n (spokeBase n s x (transverse μ a)) (transverse μ a)) : ℍ)-
        (U (selectedLink n (spokeBase n s x (transverse μ a)) (transverse μ a)) : ℍ)‖ := by
  have he : W = replaceLink n Q U (spokeBase n s x (transverse μ a)) (transverse μ a)
      (W (selectedLink n (spokeBase n s x (transverse μ a)) (transverse μ a))) := by
    funext e
    by_cases h : e = selectedLink n (spokeBase n s x (transverse μ a)) (transverse μ a)
    · subst e
      simp [replaceLink]
    · simpa only [replaceLink, Function.update_of_ne h] using hUW e h
  nth_rw 1 [he]
  exact response_replace_chord n β hβ s U x μ p a hp ha _

end
end UnifiedTheory.Clay.YangMills.WilsonSpokeContinuity
