/-
  Finite steps for WILSON_LAYER_CONCENTRATION.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLayerConcentration
open Real Finset


theorem odd_power_bound {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    {b : ℝ} (hx : ∑ i ∈ s, w i*(x i)^2 = b)
    (hy : ∑ i ∈ s, w i*(y i)^2 = b)
    (hxy : ∑ i ∈ s, w i*x i*y i ≤ 0) :
    2*b ≤ ∑ i ∈ s, w i*(x i-y i)^2 := by
  have h : ∑ i ∈ s, w i*(x i-y i)^2 =
      ∑ i ∈ s, ((w i*(x i)^2+w i*(y i)^2) - w i*x i*y i*2) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [h, sum_sub_distrib, sum_add_distrib, ←sum_mul, hx, hy]
  linarith only [hxy]

theorem skew_trace_sign {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (K : ι → ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K j i = -K i j) :
    ∑ i ∈ s, ∑ j ∈ s, a i*b j*K i j*K j i ≤ 0 := by
  refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
  rw [hK i hi j hj]
  linarith only [mul_nonneg (mul_nonneg (ha i hi) (hb j hj)) (sq_nonneg (K i j))]

theorem average_variation {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {M B : ℝ} (h : ∑ i ∈ s, |d i| ≤ B) (hM : 0 ≤ M) :
    ∑ i ∈ s, |d i| * M ≤ B*M := by
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h hM

theorem absorbing {Y P a p : ℝ} (hY : 0 ≤ Y)
    (h : Y ≤ 2*p*P+a*Y) (ha : a ≤ 1/2) :
    Y ≤ 4*p*P := by
  linarith only [h, mul_le_mul_of_nonneg_right ha hY]

theorem forest_vertices {ι : Type*} (s : Finset ι) (size : ι → ℕ)
    (h : ∀ i ∈ s, 2 ≤ size i) :
    2*s.card ≤ ∑ i ∈ s, size i := by
  simpa only [sum_const, smul_eq_mul, mul_comm] using
    (sum_le_sum (s := s) (f := fun _ => 2) (g := size) h)

theorem independent_tail {u v a b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hc : u*a+v*b ≤ c) :
    u+v ≤ 2*c := by
  linarith only [hc, mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

theorem spatial_exponent : (2:ℚ)*28 - 3*(1000-370)/2 = -889 := by norm_num

theorem motion_exponent : (-889:ℚ)+28+1000-190 = -51 := by norm_num

theorem probability_margin : (-51:ℚ) < -40 ∧ (27:ℚ)*102/100 < 28 := by norm_num

theorem filter_width : (190:ℚ)+28+31 = 249 ∧ (28:ℚ)<31 := by norm_num

end UnifiedTheory.Audit.WilsonLayerConcentration
