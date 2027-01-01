/- A proved polynomial conditional variance floor for the four-link retained
Wilson plaquette response. The two-link law uses the actual evolved action.
The conservative inverse power is 196; no iteration or mass gap is claimed. -/
import UnifiedTheory.Clay.YangMills.WilsonStarFiber
import UnifiedTheory.Clay.YangMills.SU2TwoPeakVariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonStarVariance
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open SingleLinkWilsonOscillation WilsonSingleLinkStaples SU2TwoResponseWitness
open SU2CovarianceEllipticity SU2TwoPeakVariance WilsonStarFiber WilsonWitnessMarginalCost
open WilsonLatticeResponseWitness WilsonBlockMarginal

/-- The previously proved inverse-tenth-power signal coefficient. -/
def signalConstant : ℝ := floorConstant^4/(384^3*13^8)
def polynomialConstant : ℝ := Real.exp (-97)*signalConstant^18/(16*1024^16)
def varianceFloor (β : ℝ) : ℝ := polynomialConstant/β^196
def gridSize (β : ℝ) : ℕ := ⌈256*β/amplitude β⌉₊

theorem signalConstant_pos : 0 < signalConstant := by
  unfold signalConstant
  have h := floorConstant_pos
  positivity

theorem polynomialConstant_pos : 0 < polynomialConstant := by
  unfold polynomialConstant
  have h := signalConstant_pos
  positivity

theorem varianceFloor_pos (β : ℝ) (hβ : 0 < β) : 0 < varianceFloor β := by
  unfold varianceFloor
  exact div_pos polynomialConstant_pos (by positivity)

theorem amplitude_le_one (β : ℝ) (hβ : 1 ≤ β) : amplitude β ≤ 1 := by
  have hk : floorConstant ≤ 1 := floorConstant_le.trans (by norm_num)
  have hk4 := pow_le_pow_left₀ floorConstant_pos.le hk 4
  have hb : (1 : ℝ) ≤ β^2 := one_le_pow₀ hβ
  have hp : (1 : ℝ) ≤ (1+12*β)^8 := one_le_pow₀ (by linarith)
  have hm := mul_le_mul hb hp (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg β)
  unfold amplitude
  apply (div_le_one (by positivity : 0 < 384^3*β^2*(1+12*β)^8)).mpr
  norm_num only [one_pow] at hk4
  nlinarith

theorem amplitude_lower (β : ℝ) (hβ : 1 ≤ β) : signalConstant/β^10 ≤ amplitude β := by
  have he : signalConstant/β^10 = floorConstant^4/(384^3*13^8*β^10) := by
    unfold signalConstant
    simp only [div_div]
  rw [he]
  exact amplitude_polynomial β hβ

theorem gridSize_properties (β : ℝ) (hβ : 1 ≤ β) :
    0 < gridSize β ∧ 256*β ≤ amplitude β*(gridSize β : ℝ) ∧
      2*(gridSize β : ℝ)+1 ≤ 1024*β/amplitude β := by
  have hb : 0 < β := by linarith
  have hd := amplitude_pos β hb
  have hδ1 := amplitude_le_one β hβ
  have hx : 0 < 256*β/amplitude β := by positivity
  have hl := Nat.le_ceil (256*β/amplitude β)
  have hu := (Nat.ceil_lt_add_one hx.le).le
  change 256*β/amplitude β ≤ (gridSize β : ℝ) at hl
  change (gridSize β : ℝ) ≤ 256*β/amplitude β+1 at hu
  have hgp : 0 < (gridSize β : ℝ) := hx.trans_le hl
  have hs : 256*β ≤ amplitude β*(gridSize β : ℝ) := by
    have h := (div_le_iff₀ hd).mp hl
    nlinarith
  have hx3 : 3 ≤ 256*β/amplitude β := (le_div_iff₀ hd).mpr (by nlinarith)
  refine ⟨by exact_mod_cast hgp,hs,?_⟩
  have he : 1024*β/amplitude β = 4*(256*β/amplitude β) := by ring
  rw [he]
  linarith

/-- Explicit removal of the grid ceiling leaves a single inverse power. -/
theorem gridFloor_polynomial (β : ℝ) (hβ : 1 ≤ β) :
    varianceFloor β ≤ gridFloor (amplitude β) (gridSize β) := by
  have hb : 0 < β := by linarith
  have hd := amplitude_pos β hb
  have hgrid := (gridSize_properties β hβ).2.2
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(gridSize β : ℝ)+1) hgrid 16
  have hden := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 16)
  have hg := div_le_div_of_nonneg_left
    (show 0 ≤ Real.exp (-97)*(amplitude β)^2 by positivity)
    (show 0 < 16*(2*(gridSize β : ℝ)+1)^16 by positivity) hden
  have he : Real.exp (-97)*(amplitude β)^2/(16*(1024*β/amplitude β)^16) =
      Real.exp (-97)*(amplitude β)^18/(16*1024^16*β^16) := by
    field_simp
  rw [he] at hg
  have hc := signalConstant_pos
  have hδ := pow_le_pow_left₀ (by positivity : 0 ≤ signalConstant/β^10)
    (amplitude_lower β hβ) 18
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (Real.exp_pos (-97)).le)
    (show 0 ≤ 16*1024^16*β^16 by positivity)
  have he' : Real.exp (-97)*(signalConstant/β^10)^18/(16*1024^16*β^16) =
      varianceFloor β := by
    unfold varianceFloor polynomialConstant
    field_simp
  rw [he'] at hm
  exact hm.trans hg

variable (n : ℕ) [NeZero n] [Fact (2 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _
open WilsonStarConditionalBridge

/-- The normalized conditional of the true four-link Wilson marginal. -/
def fiberLaw (β : ℝ) (x : Vertex n) (μ : Fin 4) (p : Plane)
    (r : Outside (G := Q) (block n (outgoingLinks n x) x μ p)) :=
  CompactGibbsContinuity.law
    (insideMeasure (block n (outgoingLinks n x) x μ p) (compactHaar Q))
    (fiberAction n β (outgoingLinks n x) x μ p r)

/-- Uniform over all exterior configurations and all scalar centers. -/
theorem fiber_centered_lower (β : ℝ) (hβ : 1 ≤ β)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n (outgoingLinks n x) x μ p)) (m : ℝ) :
    varianceFloor β ≤ ∫ z, (fiberResponse n β (outgoingLinks n x) x μ p r z-m)^2
      ∂fiberLaw n β x μ p r := by
  have hb : 0 ≤ β := by linarith
  have hcard : Fintype.card {e // e ∈ block n (outgoingLinks n x) x μ p} = 2 := by
    simpa only [Fintype.card_coe] using
      block_card n (outgoingLinks n x) x μ p hp (controllers_retained n x μ p)
  have hAc := fiberAction_coordinate n β (outgoingLinks n x) x μ p r
  rw [abs_of_nonneg hb] at hAc
  have hδ := amplitude_pos β (by linarith : 0 < β)
  have hK := gridSize_properties β hβ
  have h := SU2TwoPeakVariance.centered_lower hcard _ _
    (fiberAction_continuous n β (outgoingLinks n x) x μ p r)
    (fiberResponse_continuous n β hb (outgoingLinks n x) x μ p hp r) β (amplitude β) hb hδ
    (amplitude_le_one β hβ) hAc
    (fiberResponse_coordinate n β hb (outgoingLinks n x) x μ p hp r)
    (fiber_witness n β hβ x μ p hp r) (gridSize β) hK.1 hK.2.1 m
  exact (gridFloor_polynomial β hβ).trans h

theorem fiber_variance_lower (β : ℝ) (hβ : 1 ≤ β)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n (outgoingLinks n x) x μ p)) :
    varianceFloor β ≤ variance (fiberResponse n β (outgoingLinks n x) x μ p r)
      (fiberLaw n β x μ p r) := by
  rw [variance_eq_integral
    (fiberResponse_continuous n β (by linarith) (outgoingLinks n x)
      x μ p hp r).measurable.aemeasurable]
  exact fiber_centered_lower n β hβ x μ p hp r _

/-- The same floor expressed directly in the standard retained-source API. -/
theorem retained_variance_lower (β : ℝ) (hβ : 1 ≤ β)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n (outgoingLinks n x) x μ p)) :
    varianceFloor β ≤ variance
      (fun z => WilsonSecondResponseContraction.first n β (outgoingLinks n x)
        (backward n x (transverse μ p),p)
        (assemble (block n (outgoingLinks n x) x μ p) (r,z))) (fiberLaw n β x μ p r) := by
  have he := funext (fun z => retained_response_eq n β x μ p r z)
  rw [← he]
  exact fiber_variance_lower n β hβ x μ p hp r

end
end UnifiedTheory.Clay.YangMills.WilsonStarVariance
