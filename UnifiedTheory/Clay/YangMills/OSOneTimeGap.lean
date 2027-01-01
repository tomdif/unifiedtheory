/- A strict contraction of every connected reflected quadratic form at one
fixed physical time implies a positive gap for the actual OS Hamiltonian.
The contraction is an analytic input, uniform over all finite combinations.
It is not supplied for Yang--Mills by this module or by qualitative clustering.
The nonsharp certified lower bound is (1-q)/(2T), with T>0 and q<1. -/
import UnifiedTheory.Clay.YangMills.OSFormGapResolvent
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.OSOneTimeGap
noncomputable section
open MeasureTheory Filter ContinuumControl PeriodicLattice4 OSPositiveTimeKernel
open KernelHilbertCompletion OSScalarDynamics OSLaplaceResolvent
open scoped NNReal Topology

/-- Dyadic midpoint control suffices to bound the right tangent at zero by
a finite secant; no spectral theorem or all-time decay estimate is assumed. -/
theorem tangent_le_secant {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Set.Ici 0) 0)
    (hmid : ∀ t : ℝ, 0 < t → 2 * f (t / 2) ≤ f 0 + f t)
    (T : ℝ) (hT : 0 < T) : d * T ≤ f T - f 0 := by
  let a : ℕ → ℝ := fun n => T * (1 / 2 : ℝ) ^ n
  let B := (f T - f 0) / T
  have ha (n : ℕ) : 0 < a n := mul_pos hT (pow_pos (by norm_num) n)
  have ha0 : a 0 = T := by simp [a]
  have has (n : ℕ) : a (n + 1) = a n / 2 := by simp [a, pow_succ]; ring
  have hb (n : ℕ) : f (a n) - f 0 ≤ B * a n := by
    induction n with
    | zero => rw [ha0]; exact le_of_eq (by dsimp [B]; field_simp)
    | succ n ih =>
      rw [has]
      have hm := hmid (a n) (ha n)
      nlinarith
  have halt : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have halt' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨halt, Filter.Eventually.of_forall ha⟩
  have hl := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Set.Ioi 0 by simp)).mp (hd.mono Set.Ioi_subset_Ici_self)
  have hl' : Tendsto (fun n => (f (a n) - f 0) / a n) atTop (𝓝 d) := by
    simpa only [Function.comp_def, slope_def_field, sub_zero] using hl.comp halt'
  have hdB : d ≤ B := le_of_tendsto' hl' (fun n => (div_le_iff₀ (ha n)).mpr (hb n))
  exact (le_div_iff₀ hT).mp hdB

variable {W : Hierarchy} {plane : Plane} {hp : Positive W plane}
  (D : Evolution W plane hp)

/-- Symmetry and the semigroup law give the needed dyadic midpoint inequality. -/
theorem norm_sq_midpoint (x : State (hp := hp)) (t : ℝ≥0) :
    2 * ‖D.operator (t / 2) x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖D.operator t x‖ ^ 2 := by
  have htime : t / 2 + t / 2 = t := by ring
  have hi : (inner ℂ x (D.operator t x)).re = ‖D.operator (t / 2) x‖ ^ 2 := by
    calc
      _ = (inner ℂ (D.operator (t / 2) x) (D.operator (t / 2) x)).re := by
        rw [D.symmetric, D.add, htime]
      _ = _ := by
        simpa only [RCLike.re_to_complex] using
          (inner_self_eq_norm_sq (𝕜 := ℂ) (D.operator (t / 2) x))
  have h := sq_nonneg ‖x - D.operator t x‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  simp only [RCLike.re_to_complex] at h
  rw [hi] at h
  linarith

/-- Only this finite physical time is tested, but every finite complex
combination of reflected observables, including cross terms, is required. -/
def OneTimeContraction (T : ℝ≥0) (q : ℝ) : Prop :=
  ∀ c : Label →₀ ℂ,
    OSClusteringGap.connectedQuadratic (W := W) (plane := plane) c T ≤
      q * OSClusteringGap.connectedQuadratic (W := W) (plane := plane) c 0

theorem centered_bound
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (T : ℝ≥0) (q : ℝ) (h : OneTimeContraction (W := W) (plane := plane) T q)
    (x : State (hp := hp)) :
    ‖D.operator T (OSVacuumSector.centered W plane hp x)‖ ^ 2 ≤
      q * ‖OSVacuumSector.centered W plane hp x‖ ^ 2 := by
  have hc : IsClosed {v : State (hp := hp) |
      ‖D.operator T (OSVacuumSector.centered W plane hp v)‖ ^ 2 ≤
        q * ‖OSVacuumSector.centered W plane hp v‖ ^ 2} :=
    isClosed_le (((D.operator T).continuous.comp OSClusteringGap.continuous_centered).norm.pow 2)
      (continuous_const.mul (OSClusteringGap.continuous_centered.norm.pow 2))
  apply hc.closure_subset_iff.mpr ?_ (denseRange_embed (positiveKernel W plane hp) x)
  rintro _ ⟨c, rfl⟩
  have hc := h c
  rw [OSClusteringGap.connectedQuadratic_eq_norm_sq D hn,
    OSClusteringGap.connectedQuadratic_eq_norm_sq D hn, D.zero] at hc
  exact hc

theorem orthogonal_bound
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (T : ℝ≥0) (q : ℝ) (h : OneTimeContraction (W := W) (plane := plane) T q)
    (x : State (hp := hp)) (hx : inner ℂ (OSVacuumSector.vacuum W plane hp) x = 0) :
    ‖D.operator T x‖ ^ 2 ≤ q * ‖x‖ ^ 2 := by
  simpa only [OSVacuumSector.centered, hx, zero_smul, sub_zero] using
    centered_bound D hn T q h x

/-- A finite-time contraction implies coercivity on the maximal generator
domain. The lower bound is positive whenever q<1 and T>0. -/
theorem vacuumFormGap_of_oneTimeContraction
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (T : ℝ≥0) (hT : 0 < T) (q : ℝ)
    (h : OneTimeContraction (W := W) (plane := plane) T q) :
    SpectralGap.VacuumFormGap (OSLaplaceHamiltonian.hamiltonian D)
      (OSVacuumSector.vacuum W plane hp) ((1 - q) / (2 * (T : ℝ))) := by
  intro x hx
  have ht : 0 < (T : ℝ) := hT
  have hs := tangent_le_secant (OSClusteringGap.right_norm_sq_derivative D x)
    (fun t ht => ?_) (T : ℝ) ht
  · have hc := orthogonal_bound D hn T q h (x : State (hp := hp)) hx
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, D.zero] at hs
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 2 * (T : ℝ) by positivity)).mpr
    nlinarith
  · have hh := norm_sq_midpoint D (x : State (hp := hp)) t.toNNReal
    have he : t.toNNReal / 2 = (t / 2).toNNReal := by
      apply NNReal.coe_injective
      change (t.toNNReal : ℝ) / 2 = ((t / 2).toNNReal : ℝ)
      rw [Real.coe_toNNReal t ht.le, Real.coe_toNNReal (t / 2) (by positivity)]
    simpa only [he, Real.toNNReal_zero, D.zero] using hh

theorem intervalGap_of_oneTimeContraction
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (T : ℝ≥0) (hT : 0 < T) (q : ℝ) (hq : q < 1)
    (h : OneTimeContraction (W := W) (plane := plane) T q) :
    SpectralGap.IntervalGap (OSLaplaceHamiltonian.hamiltonian D) ((1 - q) / (2 * (T : ℝ))) :=
  OSFormGapResolvent.intervalGap_of_formGap D hn _
    (div_pos (sub_pos.mpr hq) (by positivity))
    (vacuumFormGap_of_oneTimeContraction D hn T hT q h)

theorem full_intervalGap_of_oneTimeContraction
    (hfull : FullPositiveTimeReflection.Positive W plane)
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (T : ℝ≥0) (hT : 0 < T) (q : ℝ) (hq : q < 1)
    (h : OneTimeContraction (W := W) (plane := plane) T q) :
    SpectralGap.IntervalGap (FullSchwartzHamiltonian.hamiltonian W plane hp hfull D)
      ((1 - q) / (2 * (T : ℝ))) :=
  OSFormGapResolvent.full_intervalGap_of_formGap D hfull hn _
    (div_pos (sub_pos.mpr hq) (by positivity))
    (vacuumFormGap_of_oneTimeContraction D hn T hT q h)

/-- A single constant must work for every finite complex combination. In
particular, a separate constant for each observable does not meet this input. -/
def UniformInverseSquare (K : ℝ) : Prop :=
  ∀ (c : Label →₀ ℂ) (t : ℝ≥0), 1 ≤ t →
    OSClusteringGap.connectedQuadratic (W := W) (plane := plane) c t ≤
      (K / (t : ℝ) ^ 2) *
        OSClusteringGap.connectedQuadratic (W := W) (plane := plane) c 0

include D in
theorem oneTimeContraction_of_uniformInverseSquare
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (K : ℝ) (hK : 0 ≤ K)
    (h : UniformInverseSquare (W := W) (plane := plane) K) :
    OneTimeContraction (W := W) (plane := plane) ⟨K + 1, by positivity⟩ (1 / 2) := by
  intro c
  have ht : (1 : ℝ≥0) ≤ ⟨K + 1, by positivity⟩ := by
    change (1 : ℝ) ≤ K + 1
    linarith
  have hb : K / (K + 1) ^ 2 ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < K + 1))).mpr
    nlinarith [sq_nonneg K]
  have hc : 0 ≤ OSClusteringGap.connectedQuadratic (W := W) (plane := plane) c 0 := by
    rw [OSClusteringGap.connectedQuadratic_eq_norm_sq D hn]
    positivity
  exact (h c _ ht).trans (mul_le_mul_of_nonneg_right hb hc)

/-- A normalized uniform polynomial estimate already gives a spectral gap.
The displayed bound is deliberately nonoptimal. Time is in the units used by
the input estimate (whose threshold is 1). -/
theorem intervalGap_of_uniformInverseSquare
    (hn : ∀ f : CorrelationTest 0, W.correlation 0 f = ∫ x, f x)
    (K : ℝ) (hK : 0 ≤ K)
    (h : UniformInverseSquare (W := W) (plane := plane) K) :
    SpectralGap.IntervalGap (OSLaplaceHamiltonian.hamiltonian D) (1 / (4 * (K + 1))) := by
  have hg := intervalGap_of_oneTimeContraction D hn ⟨K + 1, by positivity⟩
    (show (0 : ℝ≥0) < ⟨K + 1, by positivity⟩ from by
      change (0 : ℝ) < K + 1
      positivity) (1 / 2) (by norm_num)
    (oneTimeContraction_of_uniformInverseSquare D hn K hK h)
  change SpectralGap.IntervalGap (OSLaplaceHamiltonian.hamiltonian D)
    ((1 - 1 / 2) / (2 * (K + 1))) at hg
  have he : ((1 : ℝ) - 1 / 2) / (2 * (K + 1)) = 1 / (4 * (K + 1)) := by
    field_simp
    ring
  rwa [he] at hg

end
end UnifiedTheory.Clay.YangMills.OSOneTimeGap
