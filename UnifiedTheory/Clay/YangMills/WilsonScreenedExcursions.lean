import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Estimates for an upper level of a real function on two stationary cuts.
The drift is computed by the symmetric edge form. The full Wilson graph
density estimate and the continuous layer integration are external inputs. -/

open MeasureTheory

namespace UnifiedTheory.Clay.YangMills.WilsonScreenedExcursions

/-- Relative graph approximation retains a quarter of a tail even when the
opposite event is only known to have probability at least one half. -/
theorem median_crossing {p b error flow : ℝ}
    (hp : 0 ≤ p) (he : error ≤ p / 32) (hb : p - error ≤ b)
    (hf : (2 - Real.sqrt 2) * b / 2 - error ≤ flow) :
    p / 4 ≤ flow := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h : 31 * Real.sqrt 2 ≤ 44 := by nlinarith [Real.sqrt_nonneg 2]
  have hb' : 31 * p / 32 ≤ b := by linarith
  have hd : 0 ≤ 2 - Real.sqrt 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hb' hd
  nlinarith only [hf, hm, he, mul_nonneg (sub_nonneg.mpr h) hp]

/-- A monotone threshold jump has nonnegative energy on every edge.
Its signed energy pays the whole depth on a crossing of the median. -/
theorem threshold_edge (x y l t : ℝ) :
    (if l+t < x ∧ y ≤ l then t else 0) +
    (if l+t < y ∧ x ≤ l then t else 0) ≤
      (x-y) * ((if l+t < x then (1:ℝ) else 0) -
               (if l+t < y then (1:ℝ) else 0)) := by
  split_ifs <;> simp_all <;> grind

/-- Integrated edge bound. The crossing constant uses the sum of both
orientations, as does the unhalved bilinear Dirichlet form on the right. -/
theorem threshold_drift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (x y : X → ℝ) {l t p : ℝ}
    (cost : X → ℝ)
    (hcost : ∀ z, cost z = (x z-y z) *
      ((if l+t < x z then (1:ℝ) else 0) -
       (if l+t < y z then (1:ℝ) else 0)))
    (hci : Integrable cost μ)
    (cross : X → ℝ)
    (hcross : ∀ z, cross z =
      (if l+t < x z ∧ y z ≤ l then t else 0) +
      (if l+t < y z ∧ x z ≤ l then t else 0))
    (hxi : Integrable cross μ)
    (hmass : t * p / 2 ≤ ∫ z, cross z ∂μ) :
    t * p / 4 ≤ (∫ z, cost z ∂μ) / 2 := by
  have h := integral_mono hxi hci fun z => by
    rw [hcross, hcost]
    exact threshold_edge _ _ _ _
  linarith

/-- The primitive of a measurable choice of thresholds has the required
squared norm bound. Fractional choices between zero and one work too. -/
theorem primitive_square {x : ℝ} (hx : 0 ≤ x) (w : ℝ → ℝ)
    (hi : IntervalIntegrable w volume 0 x)
    (hw : ∀ t ∈ Set.Icc 0 x, 0 ≤ w t ∧ w t ≤ 1) :
    (∫ t in (0:ℝ)..x, w t)^2 ≤ 2 * ∫ t in (0:ℝ)..x, t * w t := by
  let y := ∫ t in (0:ℝ)..x, w t
  have hy : 0 ≤ y := intervalIntegral.integral_nonneg hx fun t ht => (hw t ht).1
  have hyx : y ≤ x := by
    have h := intervalIntegral.integral_mono_on hx hi
      (intervalIntegrable_const (c := (1:ℝ))) fun t ht => (hw t ht).2
    simpa [y] using h
  have hsec : IntervalIntegrable (fun t : ℝ => t - y) volume 0 y :=
    (continuous_id.sub continuous_const).intervalIntegrable ..
  have hprod : IntervalIntegrable (fun t : ℝ => (t-y)*w t) volume 0 x :=
    hi.continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have hleft := hprod.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by
    simpa [Set.uIcc_of_le hx] using And.intro hy hyx))
  have hright := hprod.mono_set (Set.uIcc_subset_uIcc (by
    simpa [Set.uIcc_of_le hx] using And.intro hy hyx) (Set.right_mem_uIcc))
  have hpre := intervalIntegral.integral_mono_on hy hsec hleft fun t ht => by
    have h := (hw t ⟨ht.1, ht.2.trans hyx⟩).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  have hpost := intervalIntegral.integral_nonneg (μ := volume) hyx fun t ht =>
    mul_nonneg (sub_nonneg.mpr ht.1) (hw t ⟨hy.trans ht.1, ht.2⟩).1
  have hsum := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have heval : (∫ t in (0:ℝ)..y, t-y) = -(y^2/2) := by
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 y :=
      continuous_id.intervalIntegrable ..
    rw [intervalIntegral.integral_sub hid (intervalIntegrable_const (c := y)),
      integral_id, intervalIntegral.integral_const]
    simp
    ring
  have hdistrib : (∫ t in (0:ℝ)..x, (t-y)*w t) =
      (∫ t in (0:ℝ)..x, t*w t) - y*y := by
    simp_rw [sub_mul]
    have htw : IntervalIntegrable (fun t : ℝ => t * w t) volume 0 x :=
      hi.continuousOn_mul continuous_id.continuousOn
    rw [intervalIntegral.integral_sub htw
      (hi.const_mul y), intervalIntegral.integral_const_mul]
  change y^2 ≤ _
  linarith only [heval, hpre, hpost, hsum, hdistrib, sq y]

/-- Finish the squared-drift estimate, also at zero recognized weight.
Here U is the unnormalized mass of recognized levels and v the norm of
the signed primitive of their indicators. -/
theorem recognized_weight {U drift v pairing : ℝ}
    (hlower : U/8 ≤ pairing)
    (hupper : pairing ≤ drift*v) (hnorm : v^2 ≤ U) :
    U ≤ 64 * drift^2 := by
  by_cases hU : U ≤ 0
  · nlinarith [sq_nonneg drift]
  have hu : 0 ≤ U/8 := by linarith
  have hh := pow_le_pow_left₀ hu (hlower.trans hupper) 2
  have hm := mul_le_mul_of_nonneg_left hnorm (sq_nonneg drift)
  by_contra! h
  have hpos : 0 < U * (U - 64 * drift^2) := by
    exact mul_pos (lt_of_not_ge hU) (sub_pos.mpr h)
  nlinarith only [hh, hm, hpos]

/-- Symmetric Schur estimate on a restricted edge measure. Here x and y
are evaluations of the same signed test at the two ends of an edge.
The row estimate follows by conditioning on the starting cut. -/
theorem restricted_edge_schur {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (x y : X → ℝ) {q normSq : ℝ}
    (hxx : Integrable (fun z => (x z)^2) μ)
    (hyy : Integrable (fun z => (y z)^2) μ)
    (hxy : Integrable (fun z => x z * y z) μ)
    (hsym : (∫ z, (y z)^2 ∂μ) = ∫ z, (x z)^2 ∂μ)
    (hrow : (∫ z, (x z)^2 ∂μ) ≤ q * normSq) :
    |∫ z, x z * y z ∂μ| ≤ q * normSq := by
  have bound (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
      (2*sgn) * (∫ z, x z * y z ∂μ) ≤ 2 * (∫ z, (x z)^2 ∂μ) := by
    have h := integral_mono ((hxy.const_mul (2*sgn))) (hxx.add hyy) fun z => by
      change (2*sgn)*(x z*y z) ≤ (x z)^2 + (y z)^2
      rcases hs with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg (x z-y z), sq_nonneg (x z+y z)]
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add hxx hyy, hsym] at h
    linarith
  have hp := bound 1 (Or.inl rfl)
  have hn := bound (-1) (Or.inr rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end UnifiedTheory.Clay.YangMills.WilsonScreenedExcursions
