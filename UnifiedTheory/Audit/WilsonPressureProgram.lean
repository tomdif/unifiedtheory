import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite deductions in the integer pressure certificate and the corrected
heat-kernel threshold. The transfer estimates, real-variable derivatives
and interval calculations are inputs to these deductions.
-/

namespace UnifiedTheory.Audit.WilsonPressureProgram

theorem ratio_extension (p q u v θ k : ℝ) (h : p ≤ k*q)
    (hd : u-p ≤ θ*(v-q)) (ht : θ ≤ k) (hv : q ≤ v) :
    u ≤ k*v := by
  have h1 := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hv)
  linarith

theorem midpoint_derivative (s d m bs bd bm : ℝ)
    (hs : 0 ≤ s) (hb : 2*bm ≤ bs+bd) (hd : d = s*(bs+bd)/2)
    (hm : m = s*bm) : m ≤ d := by
  have h := mul_le_mul_of_nonneg_left hb hs
  linarith

theorem tangent_slope (p q : ℝ) (hp : q ≤ p) (hu : p ≤ 1) :
    (1-p)/2 - (1-q) ≤ 0 := by
  linarith

theorem from_ratio (x y z slope off d u v : ℝ) (hx : 0 ≤ x)
    (hy : y ≤ x*u) (hu : u ≤ v) (hv : v ≤ off + slope*d)
    (hz : z = x*d) : y ≤ off*x + slope*z := by
  have h := mul_le_mul_of_nonneg_left (hu.trans hv) hx
  rw [hz]
  linarith

theorem linear_tangent (a b v w : ℝ) (h : a = v - b*w) :
    a + b*w = v := by
  linarith

theorem raw_convex (i f g h q : ℝ)
    (hc : 2*(i+1)*(g-q) ≤ i*(f-q)+(i+2)*(h-q)) :
    -i*f+2*(i+1)*g-(i+2)*h ≤ 0 := by
  linarith

theorem raw_entropy (i j a b q : ℝ) :
    j*(i*(a-q)) - i*(j*(b-q)) = i*j*(a-b) := by
  ring

theorem dual_combination {ι : Type} [Fintype ι] (w x b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ≤ b i) :
    (∑ i, w i * x i) ≤ ∑ i, w i * b i := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem residual {ι : Type} [Fintype ι] (r f : ι → ℝ)
    (h : ∀ i, |f i| ≤ 1/100) :
    -(∑ i, r i * f i) ≤ (∑ i, |r i|)*(1/100) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    -(r i * f i) ≤ |r i * f i| := neg_le_abs _
    _ = |r i| * |f i| := abs_mul _ _
    _ ≤ |r i| * (1/100) := mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem dual_conclusion (sum target err limit charge scale : ℝ)
    (hs : sum ≤ limit) (ht : sum-target = err) (he : -err ≤ charge)
    (hv : 0 ≤ scale) : scale*target ≤ scale*(limit+charge) := by
  apply mul_le_mul_of_nonneg_left _ hv
  linarith

theorem scaled_charge (α cost flux : ℝ) (ha : 0 ≤ α) (hu : α ≤ 1)
    (hf : 0 ≤ flux) :
    α*cost + α^2*flux ≤ α*(cost+flux) := by
  have h := mul_le_mul_of_nonneg_right hu (mul_nonneg ha hf)
  linarith

theorem rescale_threshold (a b r α : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hcomp : α^2*b ≤ a) (hcharge : a ≤ α*r) (hstrict : r^2 < a*b) :
    False := by
  have h1 : a^2 ≤ (α*r)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcharge) (add_nonneg ha.le (mul_nonneg hα hr))]
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  have h3 := mul_le_mul_of_nonneg_right hcomp (sq_nonneg r)
  have h4 := mul_lt_mul_of_pos_left hstrict ha
  linarith

theorem endpoint_margin :
    (1036262/100000000:ℝ)^2 < (103/10000)*(1043/100000) := by
  norm_num

theorem endpoint_direct :
    (10407198/1000000000:ℝ) < 1043/100000 := by
  norm_num

theorem fourth_power :
    (30999/100000:ℝ)^4 < 923402/100000000 := by
  norm_num

theorem finite_rates :
    (1106585/100000000:ℝ)>11/1000 ∧ (2372655/100000000:ℝ)>237/10000 ∧
    (5329191/100000000:ℝ)>532/10000 ∧ (13451404/100000000:ℝ)>1345/10000 := by
  norm_num

end UnifiedTheory.Audit.WilsonPressureProgram
