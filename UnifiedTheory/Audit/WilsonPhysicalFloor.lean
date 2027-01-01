import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A pressure test for positive diagonal transfer powers on one box and their
limits. A vacuum state is singled out, with every other mode counted in the
trace. No upper bound on individual excited ratios is an input. Applying the
result to Wilson theory requires the pressure estimate and identification of
the limiting correlations on a common family of boxes.
-/

noncomputable section
set_option autoImplicit false

namespace UnifiedTheory.Audit.WilsonPhysicalFloor

open Filter MeasureTheory
open scoped Topology

/-- A strict rational certificate for the first coupled-corner threshold. -/
theorem pressure_threshold : (0.13368 : ℝ) < Real.log 1.14315 := by
  have h₁ := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 0.06918 by norm_num)
  have h₂ := Real.log_lt_log
    (show (0 : ℝ) < (1 + 0.06918)^2 by norm_num)
    (show (1 + 0.06918 : ℝ)^2 < 1.14315 by norm_num)
  rw [Real.log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  linarith

/-- A lower bound on the physical exponent on the tested box. -/
theorem excited_log_threshold : Real.log (0.14315 : ℝ) < -1.94 := by
  have h₁ := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 0.12915 by norm_num)
  have h₂ := Real.log_lt_log
    (show (0 : ℝ) < (1 + 0.12915)^16 by positivity)
    (show (1 + 0.12915 : ℝ)^16 < (0.14315 : ℝ)⁻¹ by norm_num)
  rw [Real.log_pow, Real.log_inv] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  linarith

/-- The normalized ratios are listed with multiplicities. Zero ratios are allowed.
The time length in physical units is the number of ticks divided by the density. -/
structure Box (ι : Type*) where
  q : ι → ℝ
  vac : ι
  ticks : ℕ
  density : ℝ
  hq : ∀ i, 0 ≤ q i
  ground : q vac = 1
  ticks_pos : 0 < ticks
  density_pos : 0 < density
  finiteTrace : Summable (fun i => q i ^ ticks)

variable {ι : Type*}

/-- The trace includes the vacuum. Summability is part of the data of a box. -/
def pressure (B : Box ι) : ℝ := Real.log (∑' i, B.q i ^ B.ticks)

theorem trace_ge_one (B : Box ι) : 1 ≤ ∑' i, B.q i ^ B.ticks := by
  have h := B.finiteTrace.sum_le_tsum {B.vac}
    (fun i _ => pow_nonneg (B.hq i) B.ticks)
  simpa [B.ground] using h

theorem trace_excess (B : Box ι) (hp : pressure B ≤ 0.13368) :
    (∑' i, B.q i ^ B.ticks) - 1 < 0.14315 := by
  have h := (Real.log_lt_log_iff
    (lt_of_lt_of_le zero_lt_one (trace_ge_one B))
    (show (0 : ℝ) < 1.14315 by norm_num)).mp (lt_of_le_of_lt hp pressure_threshold)
  linarith

theorem excited_power (B : Box ι) (hp : pressure B ≤ 0.13368) (i : ι)
    (hi : i ≠ B.vac) : B.q i ^ B.ticks < 0.14315 := by
  classical
  have h := B.finiteTrace.sum_le_tsum {i, B.vac}
    (fun j _ => pow_nonneg (B.hq j) B.ticks)
  simp only [Finset.sum_pair hi, B.ground, one_pow] at h
  linarith [trace_excess B hp]

/-- On a box of physical time length at most R, every positive excited
transfer ratio has energy above 1.94 / R in physical units. -/
theorem physical_energy (B : Box ι) {R : ℝ} (hR : 0 < R)
    (hclock : (B.ticks : ℝ) ≤ R * B.density) (hp : pressure B ≤ 0.13368)
    (i : ι) (hi : i ≠ B.vac) (hpos : 0 < B.q i) :
    1.94 / R < -B.density * Real.log (B.q i) := by
  have h := lt_trans (Real.log_lt_log (pow_pos hpos B.ticks)
      (excited_power B hp i hi)) excited_log_threshold
  rw [Real.log_pow] at h
  have hn : Real.log (B.q i) < 0 := by
    by_contra! hbad
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B.ticks) hbad]
  have hmul := mul_le_mul_of_nonpos_right hclock hn.le
  rw [div_lt_iff₀ hR]
  linarith

/-- A power estimate for all time lags, including zero and ratios equal to zero. -/
theorem physical_power (B : Box ι) {R : ℝ} (hR : 0 < R)
    (hclock : (B.ticks : ℝ) ≤ R * B.density) (hp : pressure B ≤ 0.13368)
    (i : ι) (hi : i ≠ B.vac) (k : ℕ) :
    B.q i ^ k ≤ Real.exp (-(1.94 / R) * ((k : ℝ) / B.density)) := by
  rcases eq_or_lt_of_le (B.hq i) with hzero | hpos
  · cases k with
    | zero => simp
    | succ k =>
      rw [← hzero, zero_pow (Nat.succ_ne_zero k)]
      exact (Real.exp_pos _).le
  have h := physical_energy B hR hclock hp i hi hpos
  have hd := B.density_pos
  have h' : Real.log (B.q i) ≤ -(1.94 / R) / B.density := by
    rw [le_div_iff₀ hd]
    linarith
  rw [← Real.log_le_iff_le_exp (pow_pos hpos k), Real.log_pow]
  calc
    _ ≤ (k : ℝ) * (-(1.94 / R) / B.density) :=
      mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg k)
    _ = _ := by ring

/-- Weighted diagonal correlations of a vacuum-orthogonal vector. -/
theorem correlation_decay (B : Box ι) {R : ℝ} (hR : 0 < R)
    (hclock : (B.ticks : ℝ) ≤ R * B.density) (hp : pressure B ≤ 0.13368)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h0 : w B.vac = 0)
    (hs : Summable w) (k : ℕ) :
    Summable (fun i => B.q i ^ k * w i) ∧
      (∑' i, B.q i ^ k * w i) ≤
        Real.exp (-(1.94 / R) * ((k : ℝ) / B.density)) * ∑' i, w i := by
  let c := Real.exp (-(1.94 / R) * ((k : ℝ) / B.density))
  have h : ∀ i, B.q i ^ k * w i ≤ c * w i := by
    intro i
    by_cases hi : i = B.vac
    · simp [hi, h0]
    · exact mul_le_mul_of_nonneg_right (physical_power B hR hclock hp i hi k) (hw i)
  have hsum : Summable (fun i => B.q i ^ k * w i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (B.hq i) _) (hw i))
      h (hs.mul_left c)
  have hb := hsum.tsum_le_tsum h (hs.mul_left c)
  rw [tsum_mul_left] at hb
  exact ⟨hsum, hb⟩

/-- The same pressure datum controls the complete trace tail at every later clock
on this box. This estimate does not transfer a bound to a larger spatial box. -/
theorem later_trace (B : Box ι) {R : ℝ} (hR : 0 < R)
    (hclock : (B.ticks : ℝ) ≤ R * B.density) (hp : pressure B ≤ 0.13368)
    (k : ℕ) :
    Summable (fun i => B.q i ^ (B.ticks + k)) ∧
      (∑' i, B.q i ^ (B.ticks + k)) - 1 <
        Real.exp (-(1.94 / R) * ((k : ℝ) / B.density)) * 0.14315 := by
  classical
  let vacuum (i : ι) : ℝ := if i = B.vac then 1 else 0
  have hv : HasSum vacuum 1 := hasSum_ite_eq B.vac (1 : ℝ)
  let w (i : ι) := B.q i ^ B.ticks - vacuum i
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hi : i = B.vac
    · simp [w, vacuum, hi, B.ground]
    · simpa [w, vacuum, hi] using pow_nonneg (B.hq i) B.ticks
  have hs : HasSum w ((∑' i, B.q i ^ B.ticks) - 1) := B.finiteTrace.hasSum.sub hv
  obtain ⟨ht, hbound⟩ := correlation_decay B hR hclock hp w hw
    (by simp [w, vacuum, B.ground]) hs.summable k
  have eqf : (fun i => B.q i ^ (B.ticks + k)) =
      (fun i => B.q i ^ k * w i + vacuum i) := by
    funext i
    by_cases hi : i = B.vac
    · simp [w, vacuum, hi, B.ground]
    · simp [w, vacuum, hi, pow_add, mul_comm]
  have hsum := ht.hasSum.add hv
  rw [eqf]
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, add_sub_cancel_right]
  rw [hs.tsum_eq] at hbound
  exact lt_of_le_of_lt hbound (mul_lt_mul_of_pos_left (trace_excess B hp) (Real.exp_pos _))

/-- Diagonal transfer on square-summable complex coordinates away from the vacuum.
This estimates the squared norm at every integer time, with one common physical rate. -/
theorem diagonal_norm_sq (B : Box ι) {R : ℝ} (hR : 0 < R)
    (hclock : (B.ticks : ℝ) ≤ R * B.density) (hp : pressure B ≤ 0.13368)
    (v : ι → ℂ) (h0 : v B.vac = 0) (hs : Summable (fun i => ‖v i‖ ^ 2)) (k : ℕ) :
    Summable (fun i => ‖(B.q i ^ k : ℝ) • v i‖ ^ 2) ∧
      (∑' i, ‖(B.q i ^ k : ℝ) • v i‖ ^ 2) ≤
        Real.exp (-(1.94 / R) * (2 * k / B.density)) * ∑' i, ‖v i‖ ^ 2 := by
  have h := correlation_decay B hR hclock hp (fun i => ‖v i‖ ^ 2)
    (fun i => sq_nonneg _) (by simp [h0]) hs (k * 2)
  have he (i : ι) : ‖(B.q i ^ k : ℝ) • v i‖ ^ 2 = B.q i ^ (k * 2) * ‖v i‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (B.hq i) k), mul_pow, pow_mul]
  simp only [he]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (k : ℝ) 2] at h
  exact h

/-- The mode set can change with the box. For each tested physical time the
lattice lag is allowed to vary and only its rescaled limit is prescribed. -/
theorem limiting_decay {ι : ℕ → Type*} (B : (n : ℕ) → Box (ι n))
    {R C : ℝ} (hR : 0 < R)
    (hclock : ∀ n, ((B n).ticks : ℝ) ≤ R * (B n).density)
    (hp : ∀ n, pressure (B n) ≤ 0.13368)
    (w : (n : ℕ) → ι n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (h0 : ∀ n, w n (B n).vac = 0) (hs : ∀ n, Summable (w n))
    (hC : ∀ n, (∑' i, w n i) ≤ C) (k : ℕ → ℕ) {t a : ℝ}
    (ht : Tendsto (fun n => (k n : ℝ) / (B n).density) atTop (𝓝 t))
    (ha : Tendsto (fun n => ∑' i, (B n).q i ^ k n * w n i) atTop (𝓝 a)) :
    a ≤ Real.exp (-(1.94 / R) * t) * C := by
  have hb : Tendsto (fun n => Real.exp (-(1.94 / R) * ((k n : ℝ) / (B n).density)) * C)
      atTop (𝓝 (Real.exp (-(1.94 / R) * t) * C)) :=
    (((tendsto_const_nhds (x := -(1.94 / R))).mul ht).rexp).mul_const C
  apply le_of_tendsto_of_tendsto ha hb
  exact Eventually.of_forall fun n =>
    (correlation_decay (B n) hR (hclock n) (hp n) (w n) (hw n) (h0 n) (hs n) (k n)).2.trans
      (mul_le_mul_of_nonneg_left (hC n) (Real.exp_pos _).le)

/-- A positive Laplace measure with an exponential envelope cannot charge any
energies strictly below the exponent. Testing integer times already suffices. -/
theorem laplace_support (μ : Measure ℝ) [IsFiniteMeasure μ] {g C : ℝ}
    (hint : ∀ t : ℕ, Integrable (fun x : ℝ => Real.exp (-x * t)) μ)
    (h : ∀ t : ℕ, (∫ x : ℝ, Real.exp (-x * t) ∂μ) ≤ Real.exp (-g * t) * C) :
    μ (Set.Iio g) = 0 := by
  have hclosed (a : ℝ) (ha : a < g) : μ (Set.Iic a) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ (Set.Iic a))).mp
    let d := μ.real (Set.Iic a)
    by_contra hz
    have hd : 0 < d := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    have hgap := sub_pos.mpr ha
    obtain ⟨t, ht⟩ := exists_nat_gt (C / (d * (g - a)))
    have ht' := (div_lt_iff₀ (mul_pos hd hgap)).mp ht
    have hlo : d * Real.exp (-a * t) ≤ ∫ x : ℝ, Real.exp (-x * t) ∂μ := by
      let f := fun _ : ℝ => Real.exp (-a * t)
      have hi : Integrable ((Set.Iic a).indicator f) μ :=
        (integrable_const _).indicator measurableSet_Iic
      have hi' : (Set.Iic a).indicator f ≤ (fun x : ℝ => Real.exp (-x * t)) := by
        intro x
        by_cases hx : x ∈ Set.Iic a
        · rw [Set.indicator_of_mem hx]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg hx) (Nat.cast_nonneg t))
        · rw [Set.indicator_of_notMem hx]
          exact (Real.exp_pos _).le
      have hh := integral_mono hi (hint t) hi'
      simp only [f, integral_indicator_const _ measurableSet_Iic, smul_eq_mul] at hh
      exact hh
    have hmul := mul_le_mul_of_nonneg_right (hlo.trans (h t)) (Real.exp_pos (g * t)).le
    have hbound : d * Real.exp ((g - a) * t) ≤ C := by
      calc
        _ = d * Real.exp (-a * t) * Real.exp (g * t) := by
            rw [mul_assoc, ← Real.exp_add]
            ring_nf
        _ ≤ Real.exp (-g * t) * C * Real.exp (g * t) := hmul
        _ = C := by
            rw [mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add, neg_mul,
              neg_add_cancel, Real.exp_zero, mul_one]
    have hc := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((g - a) * t)) hd.le).trans hbound
    linarith
  let s : {q : ℚ // (q : ℝ) < g} → Set ℝ := fun q => Set.Iic (q.val : ℝ)
  have hsub : Set.Iio g ⊆ ⋃ q, s q := by
    intro x hx
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < g from hx)
    exact Set.mem_iUnion.mpr ⟨⟨q, hq'⟩, hq.le⟩
  exact measure_mono_null hsub (measure_iUnion_null fun q => hclosed _ q.property)

/-- A spectral gap for any finite positive limiting measure represented by
these excited-state correlations. No uniform bound on the number of modes,
and no prior spectral exclusion for the limiting measure, is required. -/
theorem physical_floor {ι : ℕ → Type*} (B : (n : ℕ) → Box (ι n))
    {R C : ℝ} (hR : 0 < R)
    (hclock : ∀ n, ((B n).ticks : ℝ) ≤ R * (B n).density)
    (hp : ∀ n, pressure (B n) ≤ 0.13368)
    (w : (n : ℕ) → ι n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (h0 : ∀ n, w n (B n).vac = 0) (hs : ∀ n, Summable (w n))
    (hC : ∀ n, (∑' i, w n i) ≤ C)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : ∀ t : ℕ, Integrable (fun x : ℝ => Real.exp (-x * t)) μ)
    (k : ℕ → ℕ → ℕ)
    (ht : ∀ t, Tendsto (fun n => (k t n : ℝ) / (B n).density) atTop (𝓝 (t : ℝ)))
    (hl : ∀ t, Tendsto (fun n => ∑' i, (B n).q i ^ k t n * w n i)
          atTop (𝓝 (∫ x : ℝ, Real.exp (-x * t) ∂μ))) :
    μ (Set.Iio (1.94 / R)) = 0 := by
  exact laplace_support μ hint fun t =>
    limiting_decay B hR hclock hp w hw h0 hs hC (k t) (ht t) (hl t)

end UnifiedTheory.Audit.WilsonPhysicalFloor
