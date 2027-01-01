/-
  Finite implications in the two-axis density and aligned primary arguments.
  The transfer, limit, Fourier and disintegration steps remain analytic inputs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLoopDensityBounds

theorem axis_mass_swap (H q : ℂ) :
    (-Complex.I*q)^2 - (Complex.I*H)^2 = H^2 - q^2 := by
  linear_combination (q^2-H^2) * Complex.I_sq

theorem axis_rays (H q : ℂ) :
    -Complex.I*q + Complex.I*H = Complex.I*(H-q) ∧
    -Complex.I*q - Complex.I*H = -Complex.I*(H+q) := by
  constructor <;> ring

theorem phase_arc (t a b : ℝ) :
    2/3*a + 1/3*(b-t/2) = (2*a+b)/3-t/6 := by ring

theorem cone_pair {E p q : ℝ} (h : q^2 ≤ E^2-p^2) :
    p^2+q^2 ≤ E^2 := by linarith

theorem cone_three {E p q r : ℝ} (h : q^2+r^2 ≤ E^2-p^2) :
    p^2+q^2+r^2 ≤ E^2 := by linarith

theorem rapidity_jacobian {E p : ℝ} (h : E ≠ 0) (k : E+p ≠ 0) :
    (p/E + 1)/(E+p) = 1/E := by
  field_simp
  exact add_comm _ _

theorem shell_component (p q r : ℝ) :
    p^2+q^2+r^2 ≤ 3*p^2 ∨ p^2+q^2+r^2 ≤ 3*q^2 ∨
    p^2+q^2+r^2 ≤ 3*r^2 := by
  by_contra! h
  rcases h with ⟨a,b,c⟩
  linarith

theorem shell_radius {m E t r s : ℝ}
    (h : r^2 = E^2 - m^2) (j : s^2 = t^2 - m^2)
    (u : s ≤ r) (v : 0 ≤ s) :
    (r-s)^2 ≤ (E-t)*(E+t) := by
  nlinarith [mul_nonneg v (sub_nonneg.mpr u)]

theorem small_radius {r E z : ℝ} (hE : 0 < E) (hz : 0 < z)
    (hr : r*z ≤ E) :
    E*r*(z/E)^3 ≤ z^2/E := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg z)]

theorem residual_pairing (c a b g : ℝ) :
    c-a-b+g = (c-a)-(b-g) := by ring

theorem norm_from_packing {d v c e : ℝ}
    (h : 2*(d-v)+c ≤ e) (hc : 0 ≤ c) : d ≤ v + e/2 := by
  linarith

theorem diagonal_discrepancy (d u v : ℝ) :
    2*d - 2*v = 2*(d-u) + (2*u-2*v) := by ring

theorem translate_prefix (z target e f : ℝ) (h : z = target-e) :
    z + (e-f) = target-f := by linarith

theorem filter_bounds {x u : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (hu : 0 ≤ u) (hv : u ≤ 1) : 0 ≤ 1-(x-u)^2 ∧ 1-(x-u)^2 ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1-x+u by linarith)
      (show 0 ≤ 1+x-u by linarith)]
  · linarith [sq_nonneg (x-u)]

theorem adjacent_square {a b e : ℝ}
    (ha : |a| ≤ 2*e) (hb : |b| ≤ 2*e) : (a-b)^2 ≤ 16*e^2 := by
  rcases abs_le.mp ha with ⟨a₁,a₂⟩
  rcases abs_le.mp hb with ⟨b₁,b₂⟩
  nlinarith [mul_nonneg (show 0 ≤ 4*e-(a-b) by linarith)
    (show 0 ≤ 4*e+(a-b) by linarith)]

theorem mixed_density {a b ab : ℝ} (h : ab^2 ≤ a^2*b^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ a^2-2*ab+b^2 := by
  have k : ab ≤ a*b := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn)
      (show 0 < ab+a*b by linarith [mul_nonneg ha hb])]
  linarith

theorem channel_error {a b c d : ℝ} (ha : |a| ≤ 8*d) (hb : |b| ≤ 8*d)
    (hc : |c| ≤ 8*d) : |a+b+c| ≤ 24*d := by
  have h := abs_add_le (a+b) c
  linarith [abs_add_le a b]

theorem scaled_sum (m s x : ℝ) :
    (m+x^2*s)-m = x^2*s := by ring

open Filter Topology MeasureTheory

theorem massive_return_decay {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : ℝ → α → ℝ} {R : ℝ}
    (hm : ∀ᶠ t in atTop, AEStronglyMeasurable (fun a => t^2 * g t a) μ)
    (hb : ∀ᶠ t in atTop, ∀ᵐ a ∂μ, |t^2 * g t a| ≤ R^2)
    (he : ∀ᵐ a ∂μ, ∃ m c : ℝ, 0 < m ∧
      ∀ᶠ t in atTop, 0 ≤ g t a ∧ g t a ≤ c * Real.exp (-m*t)) :
    Tendsto (fun t => ∫ a, t^2 * g t a ∂μ) atTop (𝓝 0) := by
  have hp : ∀ᵐ a ∂μ, Tendsto (fun t => t^2 * g t a) atTop (𝓝 0) := by
    filter_upwards [he] with a ha
    obtain ⟨m, c, hm', hg⟩ := ha
    have hlim : Tendsto (fun t : ℝ => (t^2 * Real.exp (-m*t))*c) atTop (𝓝 0) := by
      simpa using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 m hm').mul_const c
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hg] with t ht
      exact mul_nonneg (sq_nonneg t) ht.1
    · filter_upwards [hg] with t ht
      linarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg t)]
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun t a => t^2 * g t a) (f := fun _ => (0 : ℝ))
    (fun _ => R^2) hm (by simpa only [Real.norm_eq_abs] using hb)
    (integrable_const _) hp
  simpa only [integral_zero] using h

theorem massive_band_decay {N G : ℝ → ℝ}
    (h : Tendsto G atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, 0 ≤ N t⁻¹ ∧ t^2 * N t⁻¹ ≤ Real.exp 1 * G t) :
    Tendsto (fun v : ℝ => N v / v^2) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_nhdsGT_zero_of_comp_inv_tendsto_atTop
  have hc : Tendsto (fun t => Real.exp 1 * G t) atTop (𝓝 0) := by
    simpa using h.const_mul (Real.exp 1)
  refine squeeze_zero' ?_ ?_ hc
  · filter_upwards [hb] with t ht
    exact div_nonneg ht.1 (sq_nonneg _)
  · filter_upwards [hb] with t ht
    simpa only [inv_pow, div_inv_eq_mul, mul_comm] using ht.2

end UnifiedTheory.Audit.WilsonLoopDensityBounds
