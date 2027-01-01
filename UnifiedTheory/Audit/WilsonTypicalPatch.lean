/-
Scalar consequences of the typical-patch argument in WILSON_TYPICAL_PATCH.md.
The local variance and memory estimates, operator comparisons, and spectral
representations are inputs. The moment bound below applies directly to any
finite spectral measure supported on the unit interval.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Finset
namespace UnifiedTheory.Audit.WilsonTypicalPatch

section Patch

variable {E A V δ lam : ℝ}

/-- Cauchy-Schwarz followed by the weighted arithmetic-geometric mean. -/
theorem local_young (hl : 0 < lam) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hcs : E ^ 2 ≤ A * V) : 2 * lam * E ≤ A + lam ^ 2 * V := by
  by_cases he : 0 ≤ E
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_left hcs (sq_nonneg lam),
      sq_nonneg (A - lam ^ 2 * V)]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge he)).trans
      (by positivity)

/-- An additive variance defect costs only lam² times the defect. -/
theorem local_defect (hl : 0 < lam) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hcs : E ^ 2 ≤ A * V) (hv : V ≤ E / lam + δ) :
    lam * E - lam ^ 2 * δ ≤ A := by
  have h := mul_le_mul_of_nonneg_left hv (sq_nonneg lam)
  rw [mul_add, show lam ^ 2 * (E / lam) = lam * E by field_simp] at h
  linarith only [local_young hl hA hV hcs, h]

/-- Equivalent scalar input avoiding the need to assume V itself nonnegative. -/
theorem local_from_upper (hl : 0 < lam) (hA : 0 ≤ A) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hcs : E ^ 2 ≤ A * V) (hv : V ≤ E / lam + δ) :
    lam * E - lam ^ 2 * δ ≤ A :=
  local_defect hl hA (add_nonneg (div_nonneg hE hl.le) hδ)
    (hcs.trans (mul_le_mul_of_nonneg_left hv hA)) le_rfl

theorem sum_defects {ι : Type*} (s : Finset ι) (energy square variance : ι → ℝ)
    (hl : 0 < lam) (ha : ∀ i ∈ s, 0 ≤ square i)
    (hv : ∀ i ∈ s, 0 ≤ variance i)
    (hcs : ∀ i ∈ s, energy i ^ 2 ≤ square i * variance i)
    (he : ∀ i ∈ s, variance i ≤ energy i / lam + δ) :
    lam * (∑ i ∈ s, energy i) - s.card * (lam ^ 2 * δ) ≤ ∑ i ∈ s, square i := by
  have h := sum_le_sum (s := s) fun i hi =>
    local_defect hl (ha i hi) (hv i hi) (hcs i hi) (he i hi)
  rwa [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h

theorem scaled_defect {L : ℝ} (hL : 0 < L) (volume overlap δ : ℝ) :
    L ^ 4 * (2 / L ^ 2) ^ 2 * (volume / overlap) * δ =
       4 * (volume / overlap) * δ := by
  rw [show L ^ 4 * (2 / L ^ 2) ^ 2 = 4 by field_simp; norm_num]

end Patch

section Resolvent

/-- The dropped term in the spectral inequality is x / (1 + a*x). -/
theorem spectral_remainder {a x : ℝ} (c : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * (c * x - x ^ 2) / (1 + a * x) - (c * (1 - 1 / (1 + a * x)) - x) =
    x / (1 + a * x) := by
  have h : 0 < 1 + a * x := by positivity
  field_simp
  ring

theorem spectral_inequality {a x : ℝ} (c : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    c * (1 - 1 / (1 + a * x)) - x ≤ a * (c * x - x ^ 2) / (1 + a * x) := by
  rw [← sub_nonneg, spectral_remainder c ha hx]
  positivity

theorem resolvent_bound {c E norm memory a η : ℝ} (hc : 0 < c)
    (h : c * (norm - memory) - E ≤ a * η) :
    norm ≤ E / c + memory + a * η / c := by
  field_simp
  linarith only [h]

/-- Energy of a resolvent-smoothed unit reading in the cut-memory test. -/
theorem memory_energy {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x / (1 + a * x) ^ 2 ≤ 1 / (4 * a) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_nonneg (1 - a * x)]

end Resolvent

section Sweep

theorem sweep_distance {b E d : ℝ} (hb : 0 ≤ b) (he : 0 ≤ E)
    (h : d ^ 2 + b ≤ 2 * Real.sqrt (b * E)) : d ^ 2 ≤ E := by
  have hsum : 2 * Real.sqrt (b * E) ≤ b + E := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [Real.sq_sqrt (mul_nonneg hb he), sq_nonneg (b - E)]
  linarith only [h, hsum]

theorem sweep_loss {b E d : ℝ} (hb : 0 ≤ b) (he : 0 ≤ E)
    (h : d ^ 2 + b ≤ 2 * Real.sqrt (b * E)) : b ≤ 4 * E := by
  rcases hb.eq_or_lt with hzero | hp
  · rw [← hzero]
    positivity
  have h₁ : b ≤ 2 * Real.sqrt (b * E) := by linarith [sq_nonneg d]
  have h₂ := pow_le_pow_left₀ hb h₁ 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hb he)] at h₂
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₂]

theorem sweep_powers (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x ^ j) ^ 2 ≤ (j : ℝ) * (1 - x) := by
  have hdiff : 1 - x ^ j ≤ (j : ℝ) * (1 - x) := by
    induction j with
    | zero => simp
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx1 (n := n)) (sub_nonneg.mpr hx1)
      rw [pow_succ]
      push_cast
      linarith only [ih, h]
  have hh := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx hx1 (n := j))) (pow_nonneg hx j)
  linarith only [hh, hdiff]

theorem floor_rate : (6 : ℝ) / 100 < Real.sqrt (52 / 100) / 12 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 52 / 100)]
  norm_num

end Sweep

section Moments

def test (n : ℕ) (u x : ℝ) : ℝ := (x - u) / (1 - u) * x ^ n

def penalty (n : ℕ) (u : ℝ) : ℝ :=
  u ^ (n + 1) / (((n : ℝ) + 1) * (1 - u))

variable {x u v : ℝ}

theorem sweep_multiplier {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (x : ℝ) :
    (x - 144 / (144 + c / L ^ 2)) / (1 - 144 / (144 + c / L ^ 2)) =
      x - (144 * L ^ 2 / c) * (1 - x) := by
  have hp : 0 < 1 - 144 / (144 + c / L ^ 2) := by
    apply sub_pos.mpr
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  rw [div_eq_iff hp.ne']
  field_simp
  ring

/-- Each term of the geometric sum dominates x^n on 0 ≤ x ≤ u. -/
theorem geometric_loss (n : ℕ) (hx : 0 ≤ x) (hxu : x ≤ u) :
    ((n : ℝ) + 1) * x ^ n * (u - x) ≤ u ^ (n + 1) - x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = x * (((n : ℝ) + 1) * x ^ n * (u - x)) + x ^ (n + 1) * (u - x) := by
        push_cast
        ring
      _ ≤ x * (u ^ (n + 1) - x ^ (n + 1)) + u ^ (n + 1) * (u - x) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hx)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxu _) (sub_nonneg.mpr hxu))
      _ = _ := by ring

theorem penalty_nonneg (n : ℕ) (hu : 0 ≤ u) (hu1 : u < 1) : 0 ≤ penalty n u := by
  unfold penalty
  have h := sub_pos.mpr hu1
  positivity

theorem negative_part (n : ℕ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hu1 : u < 1) :
    -penalty n u ≤ test n u x := by
  rcases le_total x u with h | h
  · have hgap := (geometric_loss n hx h).trans (sub_le_self _ (pow_nonneg hx (n + 1)))
    have hpos := sub_pos.mpr hu1
    have hnat : 0 < (n : ℝ) + 1 := by positivity
    unfold test penalty
    field_simp
    linarith only [hgap]
  · exact (neg_nonpos.mpr (penalty_nonneg n hu hu1)).trans
      (mul_nonneg (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu1.le)) (pow_nonneg hx _))

theorem test_pos (n : ℕ) (hu : 0 ≤ u) (huv : u < v) (hu1 : u < 1) :
    0 < test n u v :=
  mul_pos (div_pos (sub_pos.mpr huv) (sub_pos.mpr hu1)) (pow_pos (hu.trans_lt huv) _)

theorem test_tail (n : ℕ) (hu : 0 ≤ u) (huv : u < v) (hu1 : u < 1) (hvx : v ≤ x) :
    test n u v ≤ test n u x :=
  mul_le_mul (div_le_div_of_nonneg_right (sub_le_sub hvx (le_refl u)) (sub_nonneg.mpr hu1.le))
    (pow_le_pow_left₀ (hu.trans huv.le) hvx _) (pow_nonneg (hu.trans huv.le) _)
    (div_nonneg (sub_nonneg.mpr (huv.le.trans hvx)) (sub_nonneg.mpr hu1.le))

/-- Retain the penalty in the denominator as well, since it is paid only
outside the tail. The measure can have atoms at both endpoints. -/
theorem tail_product (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ν.real (Icc v 1) * (test n u v + penalty n u) ≤
      (∫ t, test n u t ∂ν) + ν.real univ * penalty n u := by
  have hu1 := huv.trans hv
  have hcont : Continuous (test n u) :=
    ((continuous_id.sub continuous_const).div_const (1-u)).mul (continuous_id.pow n)
  have hint : Integrable (test n u) ν := by
    have hi : IntegrableOn (test n u) (Icc (0 : ℝ) 1) ν := hcont.integrableOn_Icc
    unfold IntegrableOn at hi
    rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hi := (integrable_const (μ := ν) (test n u v + penalty n u)).indicator
    (measurableSet_Icc (a := v) (b := (1 : ℝ)))
  have hle : (Icc v 1).indicator (fun _ => test n u v + penalty n u) ≤ᵐ[ν]
      (fun t => test n u t + penalty n u) := by
    filter_upwards [hs] with t ht
    by_cases h : t ∈ Icc v 1
    · rw [indicator_of_mem h]
      exact add_le_add_left (test_tail n hu.le huv hu1 h.1) _
    · rw [indicator_of_notMem h]
      linarith only [negative_part n ht.1 hu.le hu1]
  have h := integral_mono_ae hi (hint.add (integrable_const _)) hle
  rw [integral_indicator_const _ measurableSet_Icc,
    integral_add' hint (integrable_const (penalty n u)),
    integral_const, smul_eq_mul, smul_eq_mul] at h
  exact h

theorem moment_tail (j : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hs : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hb : (∫ t, test (2 * j) u t ∂ν) ≤ B) :
    ν.real (Icc v 1) ≤ (B + penalty (2 * j) u * ν.real univ) / test (2 * j) u v := by
  rw [le_div_iff₀ (test_pos _ hu.le huv (huv.trans hv))]
  have h := tail_product (2 * j) ν hs hu huv hv
  have hpen := mul_nonneg (measureReal_nonneg (μ := ν) (s := Icc v 1))
    (penalty_nonneg (2 * j) hu.le (huv.trans hv))
  linarith only [hpen, h, hb]

/-- The displayed bound (6), with the factor 1-u cleared. -/
theorem typical_patch_tail (j : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (hs : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hb : (∫ t, test (2 * j) u t ∂ν) ≤ B) :
    ν.real (Icc v 1) ≤ ((1-u) * B + u ^ (2*j+1) * ν.real univ / (2*(j : ℝ)+1)) /
      ((v-u) * v ^ (2*j)) := by
  refine (moment_tail j ν hs hu huv hv hb).trans_eq ?_
  unfold test penalty
  push_cast
  have hvp := hu.trans huv
  have hdiff := sub_pos.mpr huv
  have hu1 := sub_pos.mpr (huv.trans hv)
  field_simp

end Moments
end UnifiedTheory.Audit.WilsonTypicalPatch
