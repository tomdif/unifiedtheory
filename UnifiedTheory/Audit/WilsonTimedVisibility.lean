/-
  Arithmetic and finite-energy implications for timed observations and dyadic predictors.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonTimedVisibility
open Finset
open scoped RealInnerProductSpace


theorem room (e d : ℝ) (he : |e| ≤ 1/2) (hd : |d| ≤ 1/120) :
    |e/2 + 12*d| ≤ 2/5 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem free_gap (a b : ℝ) (ha : |a| ≤ 1/1000) (hb : |b| ≤ 1/1000) :
    1/500 < (1/12+2*a-2*b-2*(1/30+1/1000))/2 := by
  rw [abs_le] at ha hb
  linarith

theorem opening (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    (n/2)/(1/(1000*m)*n) = 500*m := by
  field_simp
  ring

theorem dyadic_slope (d r t : ℝ)
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ d) :
    0 ≤ (4*t-2*d)-(4*r-2*d) ∧
    (4*t-2*d)-(4*r-2*d) ≤ 4*d := by
  constructor <;> linarith

theorem dyadic_mass (a d : ℝ) (hd : 0 ≤ d) (h : d ≤ 2*a) :
    16/3*d^2 ≤ 25*a^2 := by
  have h1 : 0 ≤ (2*a-d)*(2*a+d) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg a]

theorem dyadic_omit (x y d e t h z : ℝ)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hxy : x ≤ d+y) (hy : y ≤ e*t) (ht : t ≤ h)
    (hz : 0 ≤ z) (hz' : z ≤ h) :
    0 ≤ x*(h-z) ∧ x*(h-z) ≤ d*h+e*h^2 := by
  refine ⟨mul_nonneg hx (by linarith), ?_⟩
  have hle : x ≤ d+e*h := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right hle hh, mul_nonneg hx hz]

theorem bin_distance {ι : Type*} (s : Finset ι) (inc : ι → ℝ)
    (d : ℝ) (hd : 0 ≤ d)
    (ha : ∀ i ∈ s, 0 ≤ inc i) (hb : ∑ i ∈ s, inc i ≤ d) :
    ∑ i ∈ s, (4*inc i)^2 ≤ 16*d^2 := by
  have hle (i : ι) (hi : i ∈ s) : inc i ≤ d :=
    (Finset.single_le_sum ha hi).trans hb
  calc ∑ i ∈ s, (4*inc i)^2
    _ ≤ ∑ i ∈ s, 16*d*inc i := Finset.sum_le_sum fun i hi => by
      nlinarith only [mul_le_mul_of_nonneg_right (hle i hi) (ha i hi)]
    _ = 16*d*∑ i ∈ s, inc i := by rw [Finset.mul_sum]
    _ ≤ 16*d^2 := by nlinarith only [mul_le_mul_of_nonneg_left hb hd]

theorem trace_weight {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (v : ℝ)
    (hw : ∀ i ∈ s, v ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    v * ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i * b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hw i hi) (hb i hi)

theorem power_cutoff (M e E n A : ℝ)
    (hm : 0 < M) (he : 0 < e) (hn : 0 < n)
    (h : M/(2*n)*A ≤ 16*E/(n*e^2)) :
    A ≤ 32*E/(M*e^2) := by
  field_simp at h ⊢
  nlinarith

theorem mean_square_budget (R m E D : ℝ) (hm : 9 ≤ m)
    (hE : 0 ≤ E) (h :
      R ≤ 1/m + 2*E + 6*E/Real.sqrt m + 5*m*D) :
    R ≤ 1/m + 4*E + 5*m*D := by
  have h1 : 3 ≤ Real.sqrt m := by
    nlinarith [Real.sqrt_nonneg m, Real.sq_sqrt (show 0 ≤ m by linarith)]
  have h2 : 6*E/Real.sqrt m ≤ 2*E := by
    rw [div_le_iff₀ (show 0 < Real.sqrt m by linarith)]
    nlinarith
  linarith

theorem envelope (m D : ℝ) (hm : 0 < m) (hd : D ≤ 1/(5*m^2)) :
    5*m*D ≤ 1/m := by
  calc
    5*m*D ≤ 5*m*(1/(5*m^2)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 1/m := by field_simp

theorem angular_loss (u v c d : ℝ)
    (hc : c ≤ 1) (hd : d ≤ (1-c)*u*v) :
    c*(u^2+v^2) ≤ u^2+v^2-2*d := by
  nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (sq_nonneg (u-v))]

theorem low_frequency_test (loss cost ρ : ℝ)
    (h : loss - cost ≤ 1-ρ) (hc : cost ≤ ρ/2) :
    ρ/2 ≤ 1-loss := by linarith

theorem excludes_high (loss R ρ : ℝ)
    (hu : R^2 < ρ/2) (id : R^2 + loss = 1)
    (h : ρ/2 ≤ 1-loss) : False := by linarith

theorem tail_lipschitz (D C m p : ℝ)
    (hm : 0 < m) (h : 20000*m*(C*m^4 + D) ≤ p) :
    C*m^4-p/(20000*m) ≤ -D := by
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith

theorem residual_projections {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (c : ℝ) (hc : c ≤ 1)
    (h : ⟪u,v⟫ ≤ (1-c)*‖u‖*‖v‖) :
    c*(‖u‖^2+‖v‖^2) ≤ ‖u-v‖^2 := by
  rw [norm_sub_sq_real]
  linarith [angular_loss ‖u‖ ‖v‖ c ⟪u,v⟫ hc h]

end UnifiedTheory.Audit.WilsonTimedVisibility

