/-
  LayerA/AbelianCurvatureHeatRate.lean — an explicit `O(h)` rate for the
  grid-to-continuum heat comparison, uniform on `[t0, T] × 𝕋²`.

  Ingredients, all proved here:
  * `sub_cube_le_sin`, `sq_sub_sin_sq_bounds`: `0 ≤ x² − sin² x ≤ x⁴/3` on `|x| ≤ 2`;
  * `discreteEigenvalue_error`: inside the resolved frequency window the grid
    eigenvalue differs from `4π²|k|²` by at most `(4π⁴/3) h² r₁(k)⁴`;
  * `cellCoefficient_rate`: cell-average Fourier coefficients of any integrable
    datum differ from the continuum ones by at most `2π r₁(k) h ∫‖f‖`;
  * `coefficientError_tsum_rate`, `series_rate`: the summed error is at most
    `rateBound = h·((C_c + 4M) S₁ + M T (4π⁴/3) h S₄)` with
    `S_q = Σ_k r₁(k)^q e^{-16 t0 |k|²}`;
  * `cellAverage_series_rate`: the two combined for cell-average data.

  The constants are explicit but not sharp, and blow up as `t0 ↓ 0` through
  the Gaussian sums, as they must for discontinuous data. This is the linear
  U(1) heat model only.
-/
import UnifiedTheory.LayerA.AbelianCurvatureHeatUniformTime
import UnifiedTheory.LayerA.AbelianCurvatureHeatCellAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace UnifiedTheory.LayerA.AbelianCurvatureHeatRate

open UnifiedTheory.LayerA.AbelianCurvatureHeat
open UnifiedTheory.LayerA.AbelianCurvatureHeatContinuum
open UnifiedTheory.LayerA.AbelianCurvatureHeatUniformTime
open UnifiedTheory.LayerA.AbelianCurvatureHeatCellAverage
open MeasureTheory Filter Set
open scoped Topology

/-! ## A sine inequality -/

theorem sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y - y ^ 3 / 6 - Real.sin y)
      (1 - y ^ 2 / 2 - Real.cos y) y := by
    intro y
    have h := ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).sub
      (Real.hasDerivAt_sin y)
    refine h.congr_deriv ?_
    norm_num
    ring
  have hanti : AntitoneOn (fun y => y - y ^ 3 / 6 - Real.sin y) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [Real.sin_zero] at this
  norm_num at this
  linarith

theorem sq_sub_sin_sq_bounds {x : ℝ} (hx : |x| ≤ 2) :
    0 ≤ x ^ 2 - Real.sin x ^ 2 ∧ x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := by
  wlog h0 : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    have e4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [Real.sin_neg, neg_sq, neg_sq, e4] at this
    exact this
  have hx2 : x ≤ 2 := (abs_le.1 hx).2
  have hs1 : Real.sin x ≤ x := Real.sin_le h0
  have hs2 := sub_cube_le_sin h0
  have hm : 0 ≤ x - x ^ 3 / 6 := by
    have : x - x ^ 3 / 6 = x * (6 - x ^ 2) / 6 := by ring
    rw [this]
    have : 0 ≤ 6 - x ^ 2 := by nlinarith
    positivity
  have hs0 : 0 ≤ Real.sin x := hm.trans hs2
  constructor
  · nlinarith
  · have h3 : (x - x ^ 3 / 6) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ hm hs2 2
    nlinarith [sq_nonneg (x ^ 3)]

/-! ## Eigenvalue consistency with an explicit rate -/

theorem spectralSymbol_error (h k : ℝ) (hh : 0 < h) (hk : |h * k| ≤ 1 / 2) :
    |spectralSymbol h k - 4 * Real.pi ^ 2 * k ^ 2| ≤ 4 * Real.pi ^ 4 / 3 * h ^ 2 * k ^ 4 := by
  set x := Real.pi * h * k with hxdef
  have hx : |x| ≤ 2 := by
    have : |x| = Real.pi * |h * k| := by
      rw [hxdef, mul_assoc, abs_mul, abs_of_pos Real.pi_pos]
    rw [this]
    nlinarith [Real.pi_pos, Real.pi_le_four, abs_nonneg (h * k)]
  obtain ⟨h1, h2⟩ := sq_sub_sin_sq_bounds hx
  have e : spectralSymbol h k - 4 * Real.pi ^ 2 * k ^ 2
      = -(4 * (x ^ 2 - Real.sin x ^ 2) / h ^ 2) := by
    unfold spectralSymbol
    rw [hxdef]
    field_simp
    ring
  have hnn : 0 ≤ 4 * (x ^ 2 - Real.sin x ^ 2) / h ^ 2 :=
    div_nonneg (by linarith) (by positivity)
  rw [e, abs_neg, abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
  have hx4 : x ^ 4 = Real.pi ^ 4 * h ^ 4 * k ^ 4 := by rw [hxdef]; ring
  nlinarith

theorem discreteEigenvalue_error (h : ℝ) (hh : 0 < h) (k : ℤ × ℤ)
    (hk : frequencyWindow h k) :
    |discreteEigenvalue h k - continuumEigenvalue k|
      ≤ 4 * Real.pi ^ 4 / 3 * h ^ 2 * radiusOne k ^ 4 := by
  have hx := spectralSymbol_error h (k.1 : ℝ) hh (abs_le.mpr ⟨hk.1.1, hk.1.2.le⟩)
  have hy := spectralSymbol_error h (k.2 : ℝ) hh (abs_le.mpr ⟨hk.2.1, hk.2.2.le⟩)
  have e : discreteEigenvalue h k - continuumEigenvalue k
      = (spectralSymbol h k.1 - 4 * Real.pi ^ 2 * (k.1 : ℝ) ^ 2)
        + (spectralSymbol h k.2 - 4 * Real.pi ^ 2 * (k.2 : ℝ) ^ 2) := by
    unfold discreteEigenvalue continuumEigenvalue radiusSq
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have ha := abs_nonneg (k.1 : ℝ)
  have hb := abs_nonneg (k.2 : ℝ)
  have e1 : (k.1 : ℝ) ^ 4 = |(k.1 : ℝ)| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have e2 : (k.2 : ℝ) ^ 4 = |(k.2 : ℝ)| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hq : (k.1 : ℝ) ^ 4 + (k.2 : ℝ) ^ 4 ≤ radiusOne k ^ 4 := by
    unfold radiusOne
    rw [e1, e2]
    have hexp : (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ 4 = |(k.1 : ℝ)| ^ 4 + |(k.2 : ℝ)| ^ 4
        + (4 * (|(k.1 : ℝ)| ^ 3 * |(k.2 : ℝ)|) + 6 * (|(k.1 : ℝ)| ^ 2 * |(k.2 : ℝ)| ^ 2)
          + 4 * (|(k.1 : ℝ)| * |(k.2 : ℝ)| ^ 3)) := by ring
    rw [hexp]
    have : 0 ≤ 4 * (|(k.1 : ℝ)| ^ 3 * |(k.2 : ℝ)|) + 6 * (|(k.1 : ℝ)| ^ 2 * |(k.2 : ℝ)| ^ 2)
        + 4 * (|(k.1 : ℝ)| * |(k.2 : ℝ)| ^ 3) := by positivity
    linarith
  have hC : 0 ≤ 4 * Real.pi ^ 4 / 3 * h ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hq hC
  linarith

/-! ## A sharper modewise bound -/

theorem abs_exp_neg_sub_le {a b m : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-m) := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm b a] at this
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : -(b - a) + 1 ≤ Real.exp (-(b - a)) := Real.add_one_le_exp _
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-a) ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-a)).le,
    mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hab)]

/-- Inside the frequency window the modewise error keeps the Gaussian factor. -/
theorem coefficientError_window_bound (c d : ℤ × ℤ → ℂ) (M h t : ℝ)
    (hd : ∀ k, ‖d k‖ ≤ M) (hh : 0 < h) (ht : 0 ≤ t) (k : ℤ × ℤ)
    (hk : frequencyWindow h k) :
    coefficientError c d h t k
      ≤ (‖c k - d k‖ + M * (t * |discreteEigenvalue h k - continuumEigenvalue k|))
        * Real.exp (-(16 * t) * radiusSq k) := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hd k)
  have hδm : 16 * t * radiusSq k ≤ discreteEigenvalue h k * t := by
    have := discreteMultiplier_bound h t hh ht k
    unfold discreteMultiplier at this
    rw [if_pos hk, abs_of_pos (Real.exp_pos _), Real.exp_le_exp] at this
    linarith
  have hlm : 16 * t * radiusSq k ≤ continuumEigenvalue k * t := by
    have := continuumMultiplier_bound t ht k
    unfold continuumMultiplier at this
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp] at this
    linarith
  unfold coefficientError discreteMultiplier continuumMultiplier
  rw [if_pos hk]
  set δ := discreteEigenvalue h k
  set l := continuumEigenvalue k
  set g := Real.exp (-(16 * t) * radiusSq k) with hg
  have hg' : g = Real.exp (-(16 * t * radiusSq k)) := by rw [hg]; ring_nf
  have e : c k * (Real.exp (-δ * t) : ℂ) - d k * (Real.exp (-l * t) : ℂ)
      = (c k - d k) * (Real.exp (-δ * t) : ℂ)
        + d k * ((Real.exp (-δ * t) - Real.exp (-l * t) : ℝ) : ℂ) := by
    push_cast; ring
  have hE1 : Real.exp (-δ * t) ≤ g := by
    rw [hg']; apply Real.exp_le_exp.mpr; linarith
  have hLip : |Real.exp (-δ * t) - Real.exp (-l * t)| ≤ t * |δ - l| * g := by
    have h1 := abs_exp_neg_sub_le hδm hlm
    rw [← neg_mul, ← neg_mul, ← hg'] at h1
    have h2 : |δ * t - l * t| = t * |δ - l| := by
      rw [← sub_mul, abs_mul, abs_of_nonneg ht, mul_comm]
    rwa [h2] at h1
  rw [e]
  calc ‖(c k - d k) * (Real.exp (-δ * t) : ℂ)
          + d k * ((Real.exp (-δ * t) - Real.exp (-l * t) : ℝ) : ℂ)‖
      ≤ ‖(c k - d k) * (Real.exp (-δ * t) : ℂ)‖
          + ‖d k * ((Real.exp (-δ * t) - Real.exp (-l * t) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖c k - d k‖ * Real.exp (-δ * t)
          + ‖d k‖ * |Real.exp (-δ * t) - Real.exp (-l * t)| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ ‖c k - d k‖ * g + M * (t * |δ - l| * g) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)
        · exact mul_le_mul (hd k) hLip (abs_nonneg _) hM
    _ = (‖c k - d k‖ + M * (t * |δ - l|)) * g := by ring

/-! ## The summed rate -/

/-- Gaussian moment sum `S_q(t0) = Σ_k r₁(k)^q e^{-16 t0 |k|²}`. -/
def gaussSum (t0 : ℝ) (q : ℕ) : ℝ :=
  ∑' k : ℤ × ℤ, radiusOne k ^ q * Real.exp (-(16 * t0) * radiusSq k)

/-- The explicit error bound; it is `h` times a quantity bounded for `h ≤ 1`. -/
def rateBound (M Cc t0 T h : ℝ) : ℝ :=
  h * ((Cc + 4 * M) * gaussSum t0 1 + M * T * (4 * Real.pi ^ 4 / 3) * h * gaussSum t0 4)

theorem one_le_of_not_window (h : ℝ) (hh : 0 < h) (k : ℤ × ℤ) (hk : ¬ frequencyWindow h k) :
    1 ≤ 2 * h * radiusOne k := by
  by_contra hlt
  push_neg at hlt
  apply hk
  unfold radiusOne at hlt
  have ha := mul_nonneg hh.le (abs_nonneg (k.1 : ℝ))
  have hb := mul_nonneg hh.le (abs_nonneg (k.2 : ℝ))
  have h1 : |h * (k.1 : ℝ)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hh]; nlinarith
  have h2 : |h * (k.2 : ℝ)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hh]; nlinarith
  rw [abs_lt] at h1 h2
  exact ⟨⟨by linarith, h1.2⟩, ⟨by linarith, h2.2⟩⟩

/-- **Explicit rate for the coefficient series**, for every `t ∈ [t0, T]`. -/
theorem coefficientError_tsum_rate (c d : ℤ × ℤ → ℂ) (M Cc t0 T h t : ℝ)
    (hc : ∀ k, ‖c k‖ ≤ M) (hd : ∀ k, ‖d k‖ ≤ M) (hCc : 0 ≤ Cc)
    (hrate : ∀ k, ‖c k - d k‖ ≤ Cc * h * radiusOne k)
    (hh : 0 < h) (ht0 : 0 < t0) (ht : t ∈ Icc t0 T) :
    ∑' k, coefficientError c d h t k ≤ rateBound M Cc t0 T h := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hd 0)
  have htpos : 0 < t := ht0.trans_le ht.1
  have hT : 0 ≤ T := htpos.le.trans ht.2
  set C4 : ℝ := 4 * Real.pi ^ 4 / 3 with hC4
  have hC4nn : 0 ≤ C4 := by rw [hC4]; positivity
  set U : ℤ × ℤ → ℝ := fun k =>
    h * (Cc + 4 * M) * (radiusOne k ^ 1 * Real.exp (-(16 * t0) * radiusSq k))
      + M * T * C4 * h ^ 2 * (radiusOne k ^ 4 * Real.exp (-(16 * t0) * radiusSq k)) with hU
  have hs1 := gaussian_moment (16 * t0) (by positivity) 1
  have hs4 := gaussian_moment (16 * t0) (by positivity) 4
  have hUsum : Summable U :=
    (hs1.mul_left (h * (Cc + 4 * M))).add (hs4.mul_left (M * T * C4 * h ^ 2))
  have hpt : ∀ k, coefficientError c d h t k ≤ U k := by
    intro k
    have hr1 : 0 ≤ radiusOne k := by unfold radiusOne; positivity
    have hr2 : 0 ≤ radiusSq k := by unfold radiusSq; positivity
    set g := Real.exp (-(16 * t0) * radiusSq k) with hg
    have hgpos : 0 < g := Real.exp_pos _
    have hexp : Real.exp (-(16 * t) * radiusSq k) ≤ g := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right ht.1 hr2]
    have hUk : U k = (Cc * h * radiusOne k + M * (T * (C4 * h ^ 2 * radiusOne k ^ 4))) * g
        + 4 * M * h * radiusOne k * g := by
      simp only [hU, ← hg]; ring
    have hextra : 0 ≤ 4 * M * h * radiusOne k * g := by positivity
    by_cases hk : frequencyWindow h k
    · have hb := coefficientError_window_bound c d M h t hd hh htpos.le k hk
      have herr := discreteEigenvalue_error h hh k hk
      have hA : ‖c k - d k‖ + M * (t * |discreteEigenvalue h k - continuumEigenvalue k|)
          ≤ Cc * h * radiusOne k + M * (T * (C4 * h ^ 2 * radiusOne k ^ 4)) :=
        add_le_add (hrate k)
          (mul_le_mul_of_nonneg_left (mul_le_mul ht.2 herr (abs_nonneg _) hT) hM)
      have hAnn : 0 ≤ Cc * h * radiusOne k + M * (T * (C4 * h ^ 2 * radiusOne k ^ 4)) := by
        positivity
      have := mul_le_mul hA hexp (Real.exp_pos _).le hAnn
      rw [hUk]
      linarith
    · have hb := coefficientError_bound c d M h t hc hd hh htpos.le k
      have hone := one_le_of_not_window h hh k hk
      have h1 : 2 * M * Real.exp (-(16 * t) * radiusSq k) ≤ 2 * M * g :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      have h2 : 2 * M * g ≤ 2 * M * g * (2 * h * radiusOne k) :=
        le_mul_of_one_le_right (by positivity) hone
      have hmain : 0 ≤ (Cc * h * radiusOne k + M * (T * (C4 * h ^ 2 * radiusOne k ^ 4))) * g := by
        positivity
      rw [hUk]
      linarith
  have hle := (coefficientError_summable c d M h t hc hd hh htpos).tsum_le_tsum hpt hUsum
  refine hle.trans_eq ?_
  rw [hU, (hs1.mul_left _).tsum_add (hs4.mul_left _), tsum_mul_left, tsum_mul_left]
  unfold rateBound gaussSum
  ring

/-- **Explicit `O(h)` rate, uniform on `[t0, T] × 𝕋²`.** -/
theorem series_rate (c d : ℤ × ℤ → ℂ) (M Cc t0 T h t : ℝ)
    (hc : ∀ k, ‖c k‖ ≤ M) (hd : ∀ k, ‖d k‖ ≤ M) (hCc : 0 ≤ Cc)
    (hrate : ∀ k, ‖c k - d k‖ ≤ Cc * h * radiusOne k)
    (hh : 0 < h) (ht0 : 0 < t0) (ht : t ∈ Icc t0 T) (z : ℝ × ℝ) :
    ‖discreteSeries c h t z - continuumSeries d t z‖ ≤ rateBound M Cc t0 T h :=
  (series_error_bound c d M h t hc hd hh (ht0.trans_le ht.1) z).trans
    (coefficientError_tsum_rate c d M Cc t0 T h t hc hd hCc hrate hh ht0 ht)

/-! ## The coefficient rate for cell averages -/

theorem planeWave_sub_norm_le (k : ℤ × ℤ) (a b : ℝ × ℝ) :
    ‖planeWave k a - planeWave k b‖
      ≤ 2 * Real.pi * (|(k.1 : ℝ)| * |a.1 - b.1| + |(k.2 : ℝ)| * |a.2 - b.2|) := by
  set θ : ℝ × ℝ → ℝ := fun z => 2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2) with hθ
  have hpw : ∀ z, planeWave k z = Complex.exp (Complex.I * (θ z : ℂ)) := by
    intro z
    unfold planeWave
    rw [hθ]
    push_cast
    rfl
  have e : planeWave k a - planeWave k b
      = planeWave k b * (Complex.exp (Complex.I * ((θ a - θ b : ℝ) : ℂ)) - 1) := by
    rw [hpw, hpw, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, planeWave_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  have hd : θ a - θ b
      = 2 * Real.pi * ((k.1 : ℝ) * (a.1 - b.1) + (k.2 : ℝ) * (a.2 - b.2)) := by
    rw [hθ]; ring
  rw [hd, abs_mul, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]

/-- Cell-average coefficients converge at rate `h = 1/(n+1)`, for any integrable datum. -/
theorem cellCoefficient_rate (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℂ) (hf : Integrable f μ)
    (n : ℕ) (k : ℤ × ℤ) :
    ‖cellCoefficient μ f n k - continuumCoefficient μ f k‖
      ≤ 2 * Real.pi * radiusOne k * (1 / ((n : ℝ) + 1)) * ∫ z, ‖f z‖ ∂μ := by
  have hpt : ∀ z, ‖planeWave (-k) (snap n z) - planeWave (-k) z‖
      ≤ 2 * Real.pi * radiusOne k * (1 / ((n : ℝ) + 1)) := by
    intro z
    refine (planeWave_sub_norm_le _ _ _).trans ?_
    have h1 := snapCoordinate_error n z.1
    have h2 := snapCoordinate_error n z.2
    simp only [snap, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, abs_neg]
    unfold radiusOne
    have key : |(k.1 : ℝ)| * |snapCoordinate n z.1 - z.1|
        + |(k.2 : ℝ)| * |snapCoordinate n z.2 - z.2|
        ≤ (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (1 / ((n : ℝ) + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (k.1 : ℝ)),
        mul_le_mul_of_nonneg_left h2 (abs_nonneg (k.2 : ℝ))]
    have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  have hmeas : AEStronglyMeasurable (fun z => planeWave (-k) (snap n z)) μ :=
    ((continuous_planeWave (-k)).measurable.comp (measurable_snap n)).aestronglyMeasurable
  have hi1 : Integrable (fun z => f z * planeWave (-k) (snap n z)) μ :=
    hf.mul_bdd hmeas (Eventually.of_forall fun z => (planeWave_norm _ _).le)
  have hi2 : Integrable (fun z => f z * planeWave (-k) z) μ :=
    hf.mul_bdd (continuous_planeWave (-k)).aestronglyMeasurable
      (Eventually.of_forall fun z => (planeWave_norm _ _).le)
  unfold cellCoefficient continuumCoefficient
  rw [← integral_sub hi1 hi2]
  calc ‖∫ z, (f z * planeWave (-k) (snap n z) - f z * planeWave (-k) z) ∂μ‖
      ≤ ∫ z, ‖f z‖ * (2 * Real.pi * radiusOne k * (1 / ((n : ℝ) + 1))) ∂μ := by
        apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
        refine Eventually.of_forall fun z => ?_
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hpt z) (norm_nonneg _)
    _ = 2 * Real.pi * radiusOne k * (1 / ((n : ℝ) + 1)) * ∫ z, ‖f z‖ ∂μ := by
        rw [integral_mul_const]; ring

/-- **Explicit rate for cell-average data.** For any integrable `f`, with
`M = ∫‖f‖` and mesh `h = 1/(n+1)`, the grid heat series built from the
cell-average coefficients is within `rateBound M (2πM) t0 T h` of the continuum
heat series, for every `t ∈ [t0, T]` and every point. -/
theorem cellAverage_series_rate (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℂ) (hf : Integrable f μ)
    (t0 T t : ℝ) (ht0 : 0 < t0) (ht : t ∈ Icc t0 T) (n : ℕ) (z : ℝ × ℝ) :
    ‖discreteSeries (cellCoefficient μ f n) (1 / ((n : ℝ) + 1)) t z
        - continuumSeries (continuumCoefficient μ f) t z‖
      ≤ rateBound (∫ z, ‖f z‖ ∂μ) (2 * Real.pi * ∫ z, ‖f z‖ ∂μ) t0 T (1 / ((n : ℝ) + 1)) := by
  have hM : 0 ≤ ∫ z, ‖f z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  refine series_rate _ _ _ _ t0 T _ t (cellCoefficient_bound μ f n)
    (continuumCoefficient_bound μ f) (by positivity) (fun k => ?_) (by positivity) ht0 ht z
  exact (cellCoefficient_rate μ f hf n k).trans_eq (by ring)

end UnifiedTheory.LayerA.AbelianCurvatureHeatRate
