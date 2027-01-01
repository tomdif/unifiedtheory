/-
  LayerA/AbelianCurvatureHeatL2Pointwise.lean — the `L²(𝕋²)` heat flow is
  represented, at every positive time, by the pointwise Fourier series (13).

  `AbelianCurvatureHeatL2` specifies the flow by its Fourier coefficients.
  `AbelianCurvatureHeatPDE` proves the heat equation for the pointwise series
  `continuumSeries`. This file joins them:

  * `heatFn c t` is the uniformly convergent series as a continuous function
    on the torus;
  * `heatFn_apply_coe`: its value at the point `(z₁, z₂) mod ℤ²` is
    `continuumSeries c t (z₁, z₂)`;
  * `mFourierCoeff_heatFn`: its Fourier coefficients are `c_k e^{-4π²|k|² t}`;
  * `exists_torusHeatFlow_pointwise`: for every `f ∈ L²(𝕋²)` there is a heat
    flow `u` of `f` such that for all `t > 0`, `u t` is the `L²` class of that
    continuous function, built from the Fourier coefficients of `f`.

  With uniqueness from `AbelianCurvatureHeatL2`, the `L²` solution and the
  classical positive-time solution are the same object.
-/
import UnifiedTheory.LayerA.AbelianCurvatureHeatL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace UnifiedTheory.LayerA.AbelianCurvatureHeatL2Pointwise

open UnifiedTheory.LayerA.AbelianCurvatureHeatContinuum
open UnifiedTheory.LayerA.AbelianCurvatureHeatL2
open MeasureTheory UnitAddTorus Filter
open scoped Topology InnerProductSpace

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Coefficients are read off from any convergent expansion in a Hilbert basis. -/
theorem coeff_of_hasSum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) {a : ι → ℂ} {f : E} (h : HasSum (fun n => a n • b n) f) (m : ι) :
    ⟪b m, f⟫_ℂ = a m := by
  classical
  have h1 := h.mapL (innerSL ℂ (b m))
  have h2 : (fun n => innerSL ℂ (b m) (a n • b n)) = fun n => if n = m then a m else 0 := by
    funext n
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal m n]
    by_cases hnm : n = m
    · subst hnm; simp
    · have : ¬ m = n := fun h => hnm h.symm
      simp [hnm, this]
  rw [h2] at h1
  exact h1.unique (hasSum_ite_eq m (a m))

/-- The index of a Fourier mode on `𝕋²` as a pair. -/
def pair (n : Fin 2 → ℤ) : ℤ × ℤ := (n 0, n 1)

/-- Heat Fourier coefficient at time `t`. -/
def heatCoeff (c : ℤ × ℤ → ℂ) (t : ℝ) (n : Fin 2 → ℤ) : ℂ :=
  c (pair n) * (continuumMultiplier t (pair n) : ℂ)

theorem heatCoeff_norm_summable (c : ℤ × ℤ → ℂ) (M t : ℝ) (hc : ∀ k, ‖c k‖ ≤ M)
    (ht : 0 < t) : Summable (fun n => ‖heatCoeff c t n‖) := by
  have hs : Summable (fun k : ℤ × ℤ => ‖c k * (continuumMultiplier t k : ℂ)‖) := by
    simpa using continuum_weighted_summable c M t hc ht 0
  exact ((finTwoArrowEquiv ℤ).summable_iff (f := fun k : ℤ × ℤ =>
    ‖c k * (continuumMultiplier t k : ℂ)‖)).2 hs

theorem heatSeries_summable (c : ℤ × ℤ → ℂ) (M t : ℝ) (hc : ∀ k, ‖c k‖ ≤ M) (ht : 0 < t) :
    Summable (fun n : Fin 2 → ℤ => heatCoeff c t n • mFourier n) := by
  apply Summable.of_norm
  simpa only [norm_smul, mFourier_norm, mul_one] using heatCoeff_norm_summable c M t hc ht

/-- The positive-time heat series as a continuous function on the torus. -/
def heatFn (c : ℤ × ℤ → ℂ) (t : ℝ) : C(UnitAddTorus (Fin 2), ℂ) :=
  ∑' n : Fin 2 → ℤ, heatCoeff c t n • mFourier n

theorem mFourier_apply_coe (n : Fin 2 → ℤ) (z : Fin 2 → ℝ) :
    mFourier n (fun i => ((z i : ℝ) : UnitAddCircle)) = planeWave (pair n) (z 0, z 1) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, fourier_coe_apply, planeWave,
    pair]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Pointwise values.** At the point `z mod ℤ²` the continuous representative
is the series (13). -/
theorem heatFn_apply_coe (c : ℤ × ℤ → ℂ) (M t : ℝ) (hc : ∀ k, ‖c k‖ ≤ M) (ht : 0 < t)
    (z : Fin 2 → ℝ) :
    heatFn c t (fun i => ((z i : ℝ) : UnitAddCircle)) = continuumSeries c t (z 0, z 1) := by
  have hs := heatSeries_summable c M t hc ht
  have h1 := (ContinuousMap.evalCLM ℂ (fun i => ((z i : ℝ) : UnitAddCircle))).map_tsum hs
  have h2 : heatFn c t (fun i => ((z i : ℝ) : UnitAddCircle))
      = ∑' n : Fin 2 → ℤ, heatCoeff c t n * planeWave (pair n) (z 0, z 1) := by
    unfold heatFn
    rw [show (∑' n : Fin 2 → ℤ, heatCoeff c t n • mFourier n)
          (fun i => ((z i : ℝ) : UnitAddCircle))
        = ContinuousMap.evalCLM ℂ (fun i => ((z i : ℝ) : UnitAddCircle))
            (∑' n : Fin 2 → ℤ, heatCoeff c t n • mFourier n) from rfl, h1]
    refine tsum_congr fun n => ?_
    rw [← mFourier_apply_coe]
    rfl
  rw [h2]
  unfold continuumSeries
  exact (finTwoArrowEquiv ℤ).tsum_eq
    (fun k : ℤ × ℤ => c k * (continuumMultiplier t k : ℂ) * planeWave k (z 0, z 1))

/-- **Fourier coefficients of the continuous representative.** -/
theorem mFourierCoeff_heatFn (c : ℤ × ℤ → ℂ) (M t : ℝ) (hc : ∀ k, ‖c k‖ ≤ M) (ht : 0 < t)
    (n : Fin 2 → ℤ) :
    mFourierCoeff (ContinuousMap.toLp 2 volume ℂ (heatFn c t) : TorusL2) n = heatCoeff c t n := by
  have hs := heatSeries_summable c M t hc ht
  have h1 : HasSum (fun n : Fin 2 → ℤ => heatCoeff c t n • torusBasis n)
      (ContinuousMap.toLp 2 volume ℂ (heatFn c t) : TorusL2) := by
    have := hs.hasSum.mapL (ContinuousMap.toLp 2 volume ℂ)
    simp only [map_smul] at this
    have hb : ∀ m : Fin 2 → ℤ, (torusBasis m : TorusL2)
        = ContinuousMap.toLp 2 volume ℂ (mFourier m) := by
      intro m
      unfold torusBasis
      rw [coe_mFourierBasis]
    simpa only [hb] using this
  rw [← torusBasis_coeff]
  exact coeff_of_hasSum torusBasis h1 n

theorem norm_mFourierCoeff_le (f : TorusL2) (n : Fin 2 → ℤ) : ‖mFourierCoeff f n‖ ≤ ‖f‖ := by
  rw [← torusBasis_coeff]
  have := norm_inner_le_norm (𝕜 := ℂ) (torusBasis n) f
  rwa [torusBasis.orthonormal.1 n, one_mul] at this

/-- Fourier coefficients of `f`, indexed by pairs. -/
def pairCoeff (f : TorusL2) (k : ℤ × ℤ) : ℂ := mFourierCoeff f ![k.1, k.2]

/-- **The `L²` heat flow is the classical series at positive time.** For every
`f ∈ L²(𝕋²)` there is a heat flow `u` of `f` such that, for every `t > 0`,
`u t` is the `L²` class of the continuous function `heatFn (pairCoeff f) t`,
whose values are the pointwise series `continuumSeries (pairCoeff f) t`. By
`torusHeatFlow_unique` this is the only weak solution in `C([0,T]; L²)`. -/
theorem exists_torusHeatFlow_pointwise (f : TorusL2) :
    ∃ u : ℝ → TorusL2, IsTorusHeatFlow f u ∧ u 0 = f ∧
      (∀ t, 0 < t → u t = ContinuousMap.toLp 2 volume ℂ (heatFn (pairCoeff f) t)) ∧
      (∀ t, 0 < t → ∀ z : Fin 2 → ℝ,
        heatFn (pairCoeff f) t (fun i => ((z i : ℝ) : UnitAddCircle))
          = continuumSeries (pairCoeff f) t (z 0, z 1)) := by
  classical
  have hc : ∀ k, ‖pairCoeff f k‖ ≤ ‖f‖ := fun k => norm_mFourierCoeff_le f _
  have hpair : ∀ n : Fin 2 → ℤ, pairCoeff f (pair n) = mFourierCoeff f n := by
    intro n
    unfold pairCoeff pair
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨fun t => if 0 < t then ContinuousMap.toLp 2 volume ℂ (heatFn (pairCoeff f) t) else f,
    ?_, ?_, ?_, ?_⟩
  · intro t ht n
    rcases ht.lt_or_eq with htpos | hzero
    · simp only [if_pos htpos]
      rw [mFourierCoeff_heatFn (pairCoeff f) ‖f‖ t hc htpos n]
      unfold heatCoeff continuumMultiplier
      rw [hpair, torusEigenvalue_eq_continuumEigenvalue, mul_comm]
      rfl
    · subst hzero
      simp
  · simp
  · intro t ht
    simp only [if_pos ht]
  · intro t ht z
    exact heatFn_apply_coe (pairCoeff f) ‖f‖ t hc ht z

end UnifiedTheory.LayerA.AbelianCurvatureHeatL2Pointwise
