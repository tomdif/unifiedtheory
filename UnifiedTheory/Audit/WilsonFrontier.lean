/-
Finite checks for WILSON_WEIGHTED_FOREST.md and WILSON_FRONTIER.md.
In particular the two final numerators are inputs. This is not a
formalization of the C++ computation or the cluster expansion.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonFrontier

open Real Finset

/-- The count of opposite pairs is at least j-4 on j nodes. -/
theorem component_cost (j m p : ℕ) (hlo : 1 ≤ j) (hu : j ≤ 8)
    (hp : j ≤ 4+p) (hm : 2*m+2*p ≤ j*(j-1)) :
    7*m ≤ 24*(j-1) := by
  interval_cases j <;> norm_num at * <;> omega

theorem threshold_sum {ι : Type*} (s : Finset ι) (d a b : ι → ℝ)
    (h : ∀ i ∈ s, 7*a i ≤ 24*b i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    7*(∑ i ∈ s, d i*a i) ≤ 24*(∑ i ∈ s, d i*b i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_left (h i hi) (hd i hi)]

theorem tree_reserve {d : ℝ} (h : 4 ≤ d) :
    (3/d) ^ (17/24 : ℝ) ≤ √3 / 2 := by
  have hd : 0 < d := by linarith
  have hc : 3/d ≤ (3:ℝ)/4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  have ht := Real.rpow_le_rpow_of_exponent_ge (show 0 < 3/d by positivity)
     (show 3/d ≤ 1 by linarith) (show (1:ℝ)/2 ≤ 17/24 by norm_num)
  refine ht.trans ?_
  rw [← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt hc).trans ?_
  rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem four_corners {x : ℝ} (h : 0 ≤ x) :
    (x ^ (7/24 : ℝ)) ^ 4 = x ^ (7/6 : ℝ) := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem log_floor {x : ℝ} (hu : 0 ≤ x) (hl : x < 1) :
    16*(x + x^3/3 + x^5/5) ≤ 8*log ((1+x)/(1-x)) := by
  have hp := Real.sum_range_le_log_div hu hl 3
  norm_num [Finset.sum_range_succ] at hp
  linarith

theorem omitted_edge_price : (2:ℝ)*251/1000 < 3/4*log 2 := by
  have ht := log_floor (x := (1:ℝ)/3) (by norm_num) (by norm_num)
  norm_num at ht
  linarith

theorem two_end_local {x y r s : ℝ} (h : x ≤ r) (h' : x ≤ s)
    (hlo : 0 ≤ y) : y*x ≤ y*min r s :=
  mul_le_mul_of_nonneg_left (le_min h h') hlo

theorem product_caps {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ a) (hb : y ≤ b) : x*y ≤ a*b :=
  mul_le_mul ha hb hy (hx.trans ha)

theorem two_end_aggregate {ι : Type*} (s : Finset ι) (price v w cost : ι → ℝ)
    {τ r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ i ∈ s, cost i ≤ (price i*v i*w i)*r)
    (hb : ∑ i ∈ s, price i*v i*w i ≤ τ) :
    ∑ i ∈ s, cost i ≤ τ*r := by
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hb hr

theorem continuation_count {τ : ℝ} (q : ℕ) (h : 0 < q) :
    τ * τ^(q-1) = τ^q := by
  rw [← pow_succ', Nat.sub_add_cancel h]

theorem ceiling_product {x y d : ℕ} (hd : 0 < d) :
    x*y ≤ ((x*y+d-1)/d)*d := by
  have h := Nat.mod_lt (x*y+d-1) hd
  have h2 := Nat.mod_add_div (x*y+d-1) d
  rw [Nat.mul_comm d] at h2
  omega

theorem grouped_bound :
    4096*(4*2^55)*2^55 + 2^55 < (2:ℕ)^125 := by norm_num

theorem torus_period : 2*22+4 = (48:ℕ) := by norm_num

def mass (N : ℕ) : ℝ := N / (2:ℝ)^55
def rate (N : ℕ) : ℝ := 8 * log (((1033:ℝ)/1000)/(1+mass N))

theorem rates_decrease {i j : ℕ} (h : i ≤ j) : rate j ≤ rate i := by
  have hm : mass i ≤ mass j :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have hp : 0 ≤ mass i := by unfold mass; positivity
  have hu : 0 < 1+mass i := by linarith
  have hv : 0 < 1+mass j := by linarith
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) hu (add_le_add_right hm 1))) (by norm_num)

theorem heat_tilt : mass 960837462275695 < (33:ℝ)/1000 := by norm_num [mass]

theorem wilson_tilt : mass 1123238534536404 < (33:ℝ)/1000 := by norm_num [mass]

theorem heat_rate : (49184014274:ℝ)/10^12 ≤ rate 960837462275695 := by
  let x : ℝ := 28514104918764493 / 9275922725228680243
  have h : 1033/1000/(1 + mass 960837462275695) = (1+x)/(1-x) := by
    norm_num [mass,x]
  unfold rate
  rw [h]
  exact le_trans (by norm_num [x]) (log_floor (x:=x) (by norm_num [x]) (by norm_num [x]))

theorem wilson_rate : (14137308277:ℝ)/10^12 ≤ rate 1123238534536404 := by
  let x : ℝ := 2053492721543967 / 2324055714815317217
  have h : 1033/1000/(1 + mass 1123238534536404) = (1+x)/(1-x) := by
    norm_num [mass,x]
  unfold rate
  rw [h]
  exact le_trans (by norm_num [x]) (log_floor (x:=x) (by norm_num [x]) (by norm_num [x]))

end UnifiedTheory.Audit.WilsonFrontier
