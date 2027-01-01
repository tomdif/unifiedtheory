/- A proved polynomial conditional variance floor for the nonlinear first
Wilson plaquette response. The three-link law uses the actual evolved action.
The conservative inverse power is 206; no iteration or mass gap is claimed. -/
import UnifiedTheory.Clay.YangMills.WilsonSpokeFiber
import UnifiedTheory.Clay.YangMills.SU2PeakVariance
import UnifiedTheory.Clay.YangMills.WilsonSingletonResponseBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace UnifiedTheory.Clay.YangMills.WilsonSpokeVariance
noncomputable section
open MeasureTheory ProbabilityTheory RegulatedGauge PeriodicLattice4 WilsonUniformVariance
open SingleLinkWilsonOscillation WilsonSingleLinkStaples SU2PairedResponseWitness
open SU2CovarianceEllipticity SU2PeakVariance WilsonSpokeFiber WilsonWitnessMarginalCost
open WilsonLatticeResponseWitness WilsonBlockMarginal

/-- The previously proved inverse-seventh-power signal coefficient. -/
def signalConstant : ℝ := floorConstant^3/(384^2*13^6)
def polynomialConstant : ℝ := Real.exp (-49)*signalConstant^26/(16*1536^24)
def varianceFloor (β : ℝ) : ℝ := polynomialConstant/β^206
def gridSize (β : ℝ) : ℕ := ⌈384*β/amplitude β⌉₊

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
  have hk3 := pow_le_pow_left₀ floorConstant_pos.le hk 3
  have hp : (1 : ℝ) ≤ (1+12*β)^6 := one_le_pow₀ (by linarith)
  have hm := mul_le_mul hβ hp (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ β)
  unfold amplitude
  apply (div_le_one (by positivity : 0 < 384^2*β*(1+12*β)^6)).mpr
  norm_num only [one_pow] at hk3
  nlinarith

theorem amplitude_lower (β : ℝ) (hβ : 1 ≤ β) : signalConstant/β^7 ≤ amplitude β := by
  have he : signalConstant/β^7 = floorConstant^3/(384^2*13^6*β^7) := by
    unfold signalConstant
    simp only [div_div]
  rw [he]
  exact amplitude_polynomial β hβ

theorem gridSize_properties (β : ℝ) (hβ : 1 ≤ β) :
    0 < gridSize β ∧ 384*β ≤ amplitude β*(gridSize β : ℝ) ∧
      2*(gridSize β : ℝ)+1 ≤ 1536*β/amplitude β := by
  have hb : 0 < β := by linarith
  have hd := (constants_positive β hb).2.2
  have hδ1 := amplitude_le_one β hβ
  have hx : 0 < 384*β/amplitude β := by positivity
  have hl := Nat.le_ceil (384*β/amplitude β)
  have hu := (Nat.ceil_lt_add_one hx.le).le
  change 384*β/amplitude β ≤ (gridSize β : ℝ) at hl
  change (gridSize β : ℝ) ≤ 384*β/amplitude β+1 at hu
  have hgp : 0 < (gridSize β : ℝ) := hx.trans_le hl
  have hs : 384*β ≤ amplitude β*(gridSize β : ℝ) := by
    have h := (div_le_iff₀ hd).mp hl
    nlinarith
  have hx3 : 3 ≤ 384*β/amplitude β := (le_div_iff₀ hd).mpr (by nlinarith)
  refine ⟨by exact_mod_cast hgp,hs,?_⟩
  have he : 1536*β/amplitude β = 4*(384*β/amplitude β) := by ring
  rw [he]
  linarith

/-- Explicit removal of the grid ceiling leaves a single inverse power. -/
theorem gridFloor_polynomial (β : ℝ) (hβ : 1 ≤ β) :
    varianceFloor β ≤ gridFloor (amplitude β) (gridSize β) := by
  have hb : 0 < β := by linarith
  have hd := (constants_positive β hb).2.2
  have hgrid := (gridSize_properties β hβ).2.2
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(gridSize β : ℝ)+1) hgrid 24
  have hden := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 16)
  have hg := div_le_div_of_nonneg_left
    (show 0 ≤ Real.exp (-49)*(amplitude β)^2 by positivity)
    (show 0 < 16*(2*(gridSize β : ℝ)+1)^24 by positivity) hden
  have he : Real.exp (-49)*(amplitude β)^2/(16*(1536*β/amplitude β)^24) =
      Real.exp (-49)*(amplitude β)^26/(16*1536^24*β^24) := by
    field_simp
  rw [he] at hg
  have hc := signalConstant_pos
  have hδ := pow_le_pow_left₀ (by positivity : 0 ≤ signalConstant/β^7)
    (amplitude_lower β hβ) 26
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (Real.exp_pos (-49)).le)
    (show 0 ≤ 16*1536^24*β^24 by positivity)
  have he' : Real.exp (-49)*(signalConstant/β^7)^26/(16*1536^24*β^24) =
      varianceFloor β := by
    unfold varianceFloor polynomialConstant
    field_simp
  rw [he'] at hm
  exact hm.trans hg

variable (n : ℕ) [NeZero n] [Fact (1 < n)]
local instance : DecidableEq (Edge (Vertex n)) := Classical.decEq _

/-- A normalized, actual conditional Gibbs law, not the product Haar comparison law. -/
def fiberLaw (β : ℝ) (S : Finset (Edge (Vertex n))) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (r : Outside (G := Q) (block n S s x μ)) :=
  CompactGibbsContinuity.law (insideMeasure (block n S s x μ) (compactHaar Q))
    (fiberAction n β S s x μ r)

/-- Every center is allowed, including the true conditional mean. -/
theorem fiber_centered_lower (β : ℝ) (hβ : 1 ≤ β) (S : Finset (Edge (Vertex n)))
    (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (hS : Disjoint (spokeSet n s x μ) S) (r : Outside (G := Q) (block n S s x μ)) (m : ℝ) :
    varianceFloor β ≤ ∫ z, (fiberResponse n β S s x μ p r z-m)^2 ∂fiberLaw n β S s x μ r := by
  have hb : 0 ≤ β := by linarith
  have hcard : Fintype.card {e // e ∈ block n S s x μ} = 3 := by
    simpa only [Fintype.card_coe] using block_card n S s x μ hS
  have hAc := fiberAction_coordinate n β S s x μ r
  rw [abs_of_nonneg hb] at hAc
  have hδ := (constants_positive β (by linarith : 0 < β)).2.2
  have hK := gridSize_properties β hβ
  have h := SU2PeakVariance.centered_lower hcard _ _ (fiberAction_continuous n β S s x μ r)
    (fiberResponse_continuous n β hb S s x μ p hp r) β (amplitude β) hb hδ
    (amplitude_le_one β hβ) hAc (fiberResponse_coordinate n β hb S s x μ p hp r)
    (fiber_witness n β hβ S s x μ p hp hS r) (gridSize β) hK.1 hK.2.1 m
  exact (gridFloor_polynomial β hβ).trans h

theorem fiber_variance_lower (β : ℝ) (hβ : 1 ≤ β) (S : Finset (Edge (Vertex n)))
    (s : Bool) (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (hS : Disjoint (spokeSet n s x μ) S) (r : Outside (G := Q) (block n S s x μ)) :
    varianceFloor β ≤ variance (fiberResponse n β S s x μ p r) (fiberLaw n β S s x μ r) := by
  rw [variance_eq_integral
    (fiberResponse_continuous n β (by linarith) S s x μ p hp r).measurable.aemeasurable]
  exact fiber_centered_lower n β hβ S s x μ p hp hS r _

/-- After the singleton first elimination, the fiber observable is exactly
the existing first normalized response, with no chosen representative ambiguity. -/
theorem singleton_response_eq (β : ℝ) (s : Bool) (x : Vertex n) (μ : Fin 4)
    (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n {selectedLink n x μ} s x μ))
    (z : Inside (G := Q) (block n {selectedLink n x μ} s x μ)) :
    fiberResponse n β {selectedLink n x μ} s x μ p r z =
      WilsonSecondResponseContraction.first n β {selectedLink n x μ} (target n s x μ p)
        (assemble (block n {selectedLink n x μ} s x μ) (r,z)) := by
  let U := fullConfig n {selectedLink n x μ} s x μ r z
  have hU : U (selectedLink n x μ) = 1 := by
    exact assemble_inside {selectedLink n x μ} _ _ (Finset.mem_singleton_self _)
  have hr := response_eq_conditional n β s x μ p hp (exteriorOf n x μ U)
  rw [exteriorConfig_exteriorOf n x μ U hU] at hr
  rw [← retained_full n {selectedLink n x μ} s x μ r z]
  change latticeResponse n β s x μ p U =
    WilsonSecondResponseContraction.first n β {selectedLink n x μ} (target n s x μ p)
      (fun j => U j.val)
  rw [WilsonSingletonResponseBridge.first_singleton_eq]
  exact hr

/-- The new polynomial floor applies to the actual first nonlinear response
under the actual three-link conditional law after the first integration. -/
theorem singleton_first_variance_lower (β : ℝ) (hβ : 1 ≤ β) (s : Bool)
    (x : Vertex n) (μ : Fin 4) (p : Plane) (hp : p ∈ planes μ)
    (r : Outside (G := Q) (block n {selectedLink n x μ} s x μ)) :
    varianceFloor β ≤ variance
      (fun z => WilsonSecondResponseContraction.first n β {selectedLink n x μ}
        (target n s x μ p) (assemble (block n {selectedLink n x μ} s x μ) (r,z)))
      (fiberLaw n β {selectedLink n x μ} s x μ r) := by
  have he := funext (fun z => singleton_response_eq n β s x μ p hp r z)
  rw [← he]
  exact fiber_variance_lower n β hβ {selectedLink n x μ} s x μ p hp
    (singleton_spokes_retained n s x μ) r

end
end UnifiedTheory.Clay.YangMills.WilsonSpokeVariance
