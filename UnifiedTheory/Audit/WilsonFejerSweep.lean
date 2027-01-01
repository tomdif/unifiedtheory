import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
/-
  Polynomial and geometric weights for the alternating Wilson sweep.
  This file works directly on the spectral parameter in [0,1].
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFejerSweep

open Polynomial Real

/-- The unnormalized Fejér numerator, with argument the squared cosine. -/
def kernel : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => (C (4 : ℝ) * X - C 2) * kernel (n+1) - kernel n + C 2

/-- Divide by the squared number of terms. -/
def fejer (l : ℕ) : ℝ[X] := C (((l : ℝ)^2)⁻¹) * kernel l

def waitMean (l : ℕ) : ℝ := ((l : ℝ)^2 - 1) / 3

theorem kernel_step (n : ℕ) (x : ℝ) :
    (kernel (n+2)).eval x =
      (4*x-2) * (kernel (n+1)).eval x - (kernel n).eval x + 2 := by
  rw [kernel, eval_add, eval_sub, eval_mul, eval_sub, eval_mul, eval_C, eval_X, eval_C]

theorem kernel_one (n : ℕ) : (kernel n).eval 1 = (n : ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]
  | more n ih ih' =>
    rw [kernel_step, ih, ih']
    push_cast
    ring

theorem kernel_not_zero {l : ℕ} (hl : 0 < l) : kernel l ≠ 0 := by
  intro h
  have he := kernel_one l
  rw [h, eval_zero] at he
  exact (ne_of_lt (show 0 < (l : ℝ)^2 by positivity)) he

theorem kernel_degree (n : ℕ) : (kernel n).natDegree = n-1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]
  | more n ih ih' =>
    have hd : (C (4 : ℝ) * X - C 2).natDegree = 1 := by
      have h4 : C (4 : ℝ) ≠ 0 := C_ne_zero.mpr (by norm_num)
      have hp : (C (4 : ℝ) * X).natDegree = 1 := by
        rw [natDegree_mul h4 X_ne_zero, natDegree_C, natDegree_X]
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hp, natDegree_C]; exact Nat.zero_lt_one)]
      exact hp
    have hn : C (4 : ℝ) * X - C 2 ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hd
      exact Nat.zero_ne_one hd
    have hd' : ((C (4 : ℝ) * X - C 2) * kernel (n+1)).natDegree = n+1 := by
      rw [natDegree_mul hn (kernel_not_zero (Nat.succ_pos _)), hd, ih', Nat.add_sub_cancel,
        Nat.add_comm]
    have hs : ((C (4 : ℝ) * X - C 2) * kernel (n+1) - kernel n).natDegree = n+1 := by
      refine (natDegree_sub_eq_left_of_natDegree_lt ?_).trans hd'
      rw [ih, hd']
      exact Nat.lt_succ_of_le (Nat.sub_le _ _)
    rw [kernel, natDegree_add_eq_left_of_natDegree_lt (by rw [hs, natDegree_C]; exact Nat.succ_pos _),
      hs]
    exact (Nat.add_sub_cancel (n+1) 1).symm

theorem fejer_degree {l : ℕ} (hl : 0 < l) : (fejer l).natDegree = l-1 := by
  rw [fejer, natDegree_mul (C_ne_zero.mpr (by positivity)) (kernel_not_zero hl),
    natDegree_C, zero_add, kernel_degree]

theorem fejer_one {l : ℕ} (hl : 0 < l) : (fejer l).eval 1 = 1 := by
  rw [fejer, eval_mul, eval_C, kernel_one, inv_mul_cancel₀ (by positivity)]

theorem sine_step (s t : ℝ) :
    sin (s+t)^2 = (4*(1-sin t^2)-2) * sin s^2 - sin (s-t)^2 + 2*sin t^2 := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination 2 * sin s ^ 2 * (Real.sin_sq_add_cos_sq t) +
    2 * sin t ^ 2 * (Real.sin_sq_add_cos_sq s)

theorem kernel_sine (n : ℕ) (x t : ℝ) (hx : 1 - x = sin t ^ 2) :
    (1-x) * (kernel n).eval x = sin (n*t)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simpa [kernel] using hx
  | more n ih ih' =>
    have h := sine_step ((↑(n+1 : ℕ) : ℝ) * t) t
    rw [show (↑(n+1 : ℕ) : ℝ) * t + t = (↑(n+2 : ℕ) : ℝ) * t by push_cast; ring,
        show (↑(n+1 : ℕ) : ℝ) * t - t = (n : ℝ) * t by push_cast; ring,
        ← ih, ← ih', ← hx] at h
    rw [kernel_step, h]
    ring

theorem sine_chord {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 < b) (ht : 0 ≤ t) (hpi : b*t ≤ π) :
    a^2 * sin (b*t)^2 ≤ b^2 * sin (a*t)^2 := by
  have hr : 0 ≤ a/b := div_nonneg ha hb.le
  have hs : a/b ≤ 1 := (div_le_one hb).mpr hab
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show b*t ∈ Set.Icc 0 π from ⟨mul_nonneg hb.le ht, hpi⟩)
    (sub_nonneg.mpr hs) hr (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  rw [show a / b * (b * t) = a * t by field_simp, div_mul_eq_mul_div] at h
  have h' := (div_le_iff₀ hb).mp h
  have hp := mul_nonneg ha (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hb.le ht) hpi)
  have hsq := (sq_le_sq₀ hp (hp.trans h')).mpr h'
  rw [mul_pow, mul_pow, mul_comm (sin (a * t) ^ 2)] at hsq
  exact hsq

/-- The second difference of this deficit is nonnegative up to the first zero.
    Concavity of sine gives the full sharp quadratic coefficient. -/
theorem kernel_first_arc {l : ℕ} (hl : 0 < l) {x t : ℝ} (hx : 1-x = sin t ^ 2)
    (ht : 0 ≤ t) (hpi : l*t ≤ π) :
    (kernel l).eval x * (1 + waitMean l * (1-x)) ≤ (l : ℝ)^2 := by
  let A (n : ℕ) : ℝ := (kernel n).eval x
  let D (n : ℕ) : ℝ := 3*(l : ℝ)^2*((n : ℝ)^2 - A n) -
    (n : ℝ)^2*((n : ℝ)^2-1) * sin (l*t)^2
  have h0 : D 0 = 0 := by simp [D, A, kernel]
  have h1 : D 1 = 0 := by simp [D, A, kernel]
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have step (n : ℕ) (hn : n+2 ≤ l) :
      0 ≤ D (n+2) + D n - 2 * D (n+1) := by
    have hn' : (↑(n+1 : ℕ) : ℝ) ≤ l := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ (n+1)) hn)
    have h := sine_chord (by positivity) hn' hl' ht hpi
    have id : D (n+2) + D n - 2 * D (n+1) =
        12 * ((l : ℝ)^2 * sin ((↑(n+1 : ℕ) : ℝ)*t)^2 -
          (↑(n+1 : ℕ) : ℝ)^2 * sin (l*t)^2) := by
      dsimp only [D, A]
      rw [kernel_step, ← kernel_sine (n+1) x t hx]
      push_cast
      ring
    rw [id]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)
  have pos (n : ℕ) (hn : n ≤ l) : 0 ≤ D n ∧ (n+1 ≤ l → D n ≤ D (n+1)) := by
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      obtain ⟨hn0, hm⟩ := ih (Nat.le_of_succ_le hn)
      have hnn := hm hn
      exact ⟨hn0.trans hnn, fun h => by linarith [step n h]⟩
  have h := (pos l le_rfl).1
  dsimp only [D, A] at h
  rw [← kernel_sine l x t hx] at h
  apply le_of_mul_le_mul_left _ (show 0 < 3*(l : ℝ)^2 by positivity)
  unfold waitMean
  linarith

theorem kernel_after_zero {l : ℕ} (_hl : 0 < l) {x t : ℝ}
    (hx : 1-x = sin t ^ 2) (ht : 0 ≤ t) (ht' : t ≤ π/2) (hpi : π ≤ l*t)
    (hden : 0 ≤ 1 + waitMean l * (1-x)) :
    (kernel l).eval x * (1 + waitMean l * (1-x)) ≤ (l : ℝ)^2 := by
  have hs : 2 ≤ (l : ℝ) * sin t := by
    calc
      2 = 2 / π * π := (div_mul_cancel₀ _ pi_pos.ne').symm
      _ ≤ 2 / π * (l*t) := mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = l * (2 / π * t) := by ring
      _ ≤ l * sin t := mul_le_mul_of_nonneg_left (mul_le_sin ht ht') (by positivity)
  have hsq : 4 ≤ (l : ℝ)^2 * (1-x) := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2)
      (le_trans (by norm_num) hs)).mpr hs
    rw [mul_pow, ← hx] at h
    norm_num at h
    exact h
  have hp : 0 < 1-x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (l : ℝ)) h]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, kernel_sine l x t hx]
  calc
    _ ≤ 1 * (1 + waitMean l * (1-x)) := mul_le_mul_of_nonneg_right
      (Real.sin_sq_le_one _) hden
    _ ≤ _ := by unfold waitMean; linarith

theorem waitMean_nonneg {l : ℕ} (hl : 0 < l) : 0 ≤ waitMean l := by
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  unfold waitMean
  nlinarith

/-- The Fejér window lies between zero and the generating function of one wait. -/
theorem fejer_bound {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (fejer l).eval x ∧ (fejer l).eval x ≤ (1 + waitMean l * (1-x))⁻¹ := by
  rcases hx.2.eq_or_lt with he | hlt
  · rw [he, fejer_one hl]
    norm_num
  have hv : 0 < 1-x := sub_pos.mpr hlt
  have hm := waitMean_nonneg hl
  have hd : 0 < 1 + waitMean l * (1-x) := by positivity
  let t := arcsin (√(1-x))
  have ht : 0 ≤ t := Real.arcsin_nonneg.mpr (sqrt_nonneg _)
  have ht' : t ≤ π/2 := arcsin_le_pi_div_two _
  have hs : 1-x = sin t ^ 2 := by
    have hr : √(1-x) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ hx.1)
    dsimp [t]
    rw [Real.sin_arcsin (le_trans (by norm_num) (sqrt_nonneg _)) hr, Real.sq_sqrt hv.le]
  have ha : 0 ≤ (kernel l).eval x := by
    apply nonneg_of_mul_nonneg_right _ hv
    rw [kernel_sine l x t hs]
    exact sq_nonneg _
  rw [fejer, eval_mul, eval_C]
  refine ⟨by positivity, ?_⟩
  rw [← one_div (1 + waitMean l * (1-x)), le_div_iff₀ hd, mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one]
  rcases le_total ((l : ℝ) * t) π with h | h
  · exact kernel_first_arc hl hs ht h
  · exact kernel_after_zero hl hs ht ht' h hd.le

/-- Geometric number of failures, including zero. -/
def waiting (B : ℝ) (n : ℕ) : ℝ := (1+B)⁻¹ * (B/(1+B))^n

theorem waiting_nonneg {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : 0 ≤ waiting B n := by
  unfold waiting
  positivity

theorem waiting_sum {B x : ℝ} (hB : 0 ≤ B) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => waiting B n * x^n) (1+B*(1-x))⁻¹ := by
  have hb : 0 < 1 + B := by positivity
  have hf : 0 ≤ B/(1+B)*x := mul_nonneg (by positivity) hx.1
  have hlt : B/(1+B)*x < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left hx.2 hB]
  have h := (hasSum_geometric_of_lt_one hf hlt).mul_left ((1+B)⁻¹)
  have he : (1+B)*(1-B/(1+B)*x) = 1+B*(1-x) := by field_simp; ring
  rw [← mul_inv, he] at h
  simpa only [waiting, mul_pow, mul_assoc] using h

theorem waiting_total {B : ℝ} (hB : 0 ≤ B) : HasSum (waiting B) 1 := by
  simpa using waiting_sum hB (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)

/-- Two independent waits generate the squared resolvent. -/
theorem waiting_twice {B x : ℝ} (hB : 0 ≤ B) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑' i : ℕ, ∑' j : ℕ, waiting B i * waiting B j * x ^ (i+j)) =
      ((1+B*(1-x))⁻¹)^2 := by
  have hw := waiting_sum hB hx
  calc
    _ = ∑' i : ℕ, (waiting B i * x^i) * (1+B*(1-x))⁻¹ := by
      apply tsum_congr
      intro i
      rw [← (hw.mul_left (waiting B i * x^i)).tsum_eq]
      apply tsum_congr
      intro j
      rw [pow_add]
      ring
    _ = _ := by rw [sq]; exact (hw.mul_right _).tsum_eq

theorem fejer_squared_wait {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (fejer l).eval x ^ 2 ≤
      ∑' i : ℕ, ∑' j : ℕ, waiting (waitMean l) i * waiting (waitMean l) j * x ^ (i+j) := by
  rw [waiting_twice (waitMean_nonneg hl) hx]
  obtain ⟨h, h'⟩ := fejer_bound hl hx
  exact (sq_le_sq₀ h (h.trans h')).mpr h'

open MeasureTheory

/-- Integrating the squared comparison for any finite spectral measure. -/
theorem fejer_spectral {l : ℕ} (hl : 0 < l)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, (fejer l).eval x ^ 2 ∂μ) ≤ ∫ x, ((1 + waitMean l * (1-x))⁻¹)^2 ∂μ := by
  have hg : Integrable (fun x : ℝ => ((1 + waitMean l * (1-x))⁻¹)^2) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hμ] with x hx
      have hd : 1 ≤ 1 + waitMean l * (1-x) :=
        le_add_of_nonneg_right (mul_nonneg (waitMean_nonneg hl) (sub_nonneg.mpr hx.2))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)
  refine integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) hg ?_
  filter_upwards [hμ] with x hx
  obtain ⟨h, h'⟩ := fejer_bound hl hx
  exact (sq_le_sq₀ h (h.trans h')).mpr h'

/-- Averaging a waiting time commutes with averaging over the spectrum.
    The summable majorant is the waiting law, even at the endpoint x = 1. -/
theorem waiting_integral {B : ℝ} (hB : 0 ≤ B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1)
    (g : ℝ → ℝ) (hg : Measurable g) (hg' : ∀ᵐ x ∂μ, g x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => waiting B n * ∫ x, x^n * g x ∂μ)
      (∫ x, (1+B*(1-x))⁻¹ * g x ∂μ) := by
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun n _ => waiting B n)
    (fun n => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (ae_of_all μ fun _ => (waiting_total hB).summable)
    (integrable_const _) ?_
  · intro n
    filter_upwards [hμ, hg'] with x hx hx'
    have hw := waiting_nonneg hB n
    rw [Real.norm_of_nonneg (mul_nonneg hw (mul_nonneg (pow_nonneg hx.1 n) hx'.1))]
    exact mul_le_of_le_one_right hw
      (mul_le_one₀ (pow_le_one₀ hx.1 hx.2) hx'.1 hx'.2)
  · filter_upwards [hμ] with x hx
    simpa only [mul_assoc] using (waiting_sum hB hx).mul_right (g x)

/-- The squared resolvent is the exact average of the spectral moments
    at the sum of two independent waits. -/
theorem waiting_spectral {B : ℝ} (hB : 0 ≤ B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    (∑' i : ℕ, waiting B i * ∑' j : ℕ, waiting B j * ∫ x, x^(i+j) ∂μ) =
      ∫ x, ((1+B*(1-x))⁻¹)^2 ∂μ := by
  let r (x : ℝ) := (1 + B * (1-x))⁻¹
  have hr : ∀ᵐ x ∂μ, r x ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hμ] with x hx
    have hd : 1 ≤ 1+B*(1-x) := le_add_of_nonneg_right
      (mul_nonneg hB (sub_nonneg.mpr hx.2))
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hd), inv_le_one_of_one_le₀ hd⟩
  have hw := waiting_integral hB μ hμ r (by unfold r; fun_prop) hr
  rw [show (fun x : ℝ => ((1+B*(1-x))⁻¹)^2) = (fun x => (1+B*(1-x))⁻¹ * r x)
    from funext fun _ => sq _, ← hw.tsum_eq]
  apply tsum_congr
  intro i
  have hi : ∀ᵐ x ∂μ, x^i ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hμ] with x hx
    exact ⟨pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2⟩
  have hw' := waiting_integral hB μ hμ (fun x => x^i) (by fun_prop) hi
  congr 1
  simp_rw [pow_add, mul_comm ((_ : ℝ)^i) _]
  exact hw'.tsum_eq

theorem fejer_spectral_wait {l : ℕ} (hl : 0 < l)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, (fejer l).eval x ^ 2 ∂μ) ≤
      ∑' i : ℕ, waiting (waitMean l) i *
        ∑' j : ℕ, waiting (waitMean l) j * ∫ x, x^(i+j) ∂μ := by
  rw [waiting_spectral (waitMean_nonneg hl) μ hμ]
  exact fejer_spectral hl μ hμ

/-- The polynomial's spectral integral is finite, including endpoint atoms. -/
theorem fejer_integrable {l : ℕ} (hl : 0 < l)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => (fejer l).eval x ^ 2) μ := by
  refine (integrable_const (1:ℝ)).mono'
    (((fejer l).continuous.pow 2).aestronglyMeasurable) ?_
  filter_upwards [hμ] with x hx
  obtain ⟨h, h'⟩ := fejer_bound hl hx
  have hd : 1 ≤ 1 + waitMean l * (1-x) :=
    le_add_of_nonneg_right (mul_nonneg (waitMean_nonneg hl) (sub_nonneg.mpr hx.2))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ h (h'.trans (inv_le_one_of_one_le₀ hd))

/-- The averaged moments stay between zero and the initial spectral mass. -/
theorem waiting_spectral_range {B : ℝ} (hB : 0 ≤ B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    (∑' i : ℕ, waiting B i * ∑' j : ℕ, waiting B j * ∫ x, x^(i+j) ∂μ) ∈
      Set.Icc 0 (∫ _ : ℝ, (1 : ℝ) ∂μ) := by
  rw [waiting_spectral hB μ hμ]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  refine integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _)
    (integrable_const (1:ℝ)) ?_
  filter_upwards [hμ] with x hx
  have hd : 1 ≤ 1 + B * (1-x) :=
    le_add_of_nonneg_right (mul_nonneg hB (sub_nonneg.mpr hx.2))
  exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)

end UnifiedTheory.Audit.WilsonFejerSweep
