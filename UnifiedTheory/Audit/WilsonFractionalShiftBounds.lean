/-
  Finite spectral and convexity deductions for fractional half-shift bounds.
  The lattice transfer, trace identities and arithmetic enclosures are separate.
-/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonFractionalShiftBounds
open Finset

theorem clock_decrease {x r t : ℝ} (hx : 0 ≤ x) (h : x ≤ 1)
    (hr : 1 ≤ r) (ht : r ≤ t) : x ^ t ≤ x ^ r :=
  Real.rpow_le_rpow_of_exponent_ge' hx h (by linarith) ht

theorem factor_power {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    x ^ r = x ^ (r-1) * x := by
  have h := Real.rpow_add_one' hx (show r - 1 + 1 ≠ 0 by linarith)
  rw [sub_add_cancel] at h
  exact h

theorem orbit_cap {d b x : ℝ} (hd : 0 < d) (h : d*x ≤ b) : x ≤ b/d :=
  (le_div_iff₀ hd).mpr (by linarith)

theorem sector_trace {ι : Type*} (s : Finset ι) (x : ι → ℝ) (d b r t : ℝ)
    (hd : 0 < d) (hb : 0 ≤ b) (hr : 1 ≤ r) (ht : r ≤ t)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hu : ∀ i ∈ s, x i ≤ 1)
    (hm : ∀ i ∈ s, d*x i ≤ b) (hs : ∑ i ∈ s, x i ≤ b) :
    ∑ i ∈ s, (x i) ^ t ≤ d * (b/d) ^ r := by
  have hp : 0 ≤ b/d := div_nonneg hb hd.le
  calc
    _ ≤ ∑ i ∈ s, (b/d) ^ (r-1) * x i := by
      apply sum_le_sum
      intro i hi
      apply (clock_decrease (hx i hi) (hu i hi) hr ht).trans
      rw [factor_power (hx i hi) hr]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hx i hi)
        (orbit_cap hd (hm i hi)) (by linarith)) (hx i hi)
    _ = (b/d) ^ (r-1) * ∑ i ∈ s, x i := (mul_sum _ _ _).symm
    _ ≤ (b/d) ^ (r-1) * b := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp _)
    _ = _ := by
      rw [factor_power hp hr, ← mul_assoc, mul_comm d, mul_assoc, mul_div_cancel₀ _ hd.ne']

theorem positive_extension {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (x r : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hx : 0 ≤ x) (h : x ≤ ∑ i ∈ s, w i*z i) (hr : 1 ≤ r) :
    x ^ r ≤ ∑ i ∈ s, w i * max 0 (z i) ^ r := by
  have hle : x ≤ ∑ i ∈ s, w i * max 0 (z i) := by
    exact h.trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i hi))
  exact (Real.rpow_le_rpow hx hle (by linarith : 0 ≤ r)).trans
    (Real.rpow_arith_mean_le_arith_mean_rpow s w _ hw hs (fun _ _ => le_max_left _ _) hr)

theorem vertices_bound {ι κ : Type*} (s : Finset ι) (v : Finset κ)
    (w : ι → ℝ) (z : κ → ι → ℝ) (x a : κ → ℝ) (r M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ha : ∀ k ∈ v, 0 ≤ a k) (hx : ∀ k ∈ v, 0 ≤ x k)
    (h : ∀ k ∈ v, x k ≤ ∑ i ∈ s, w i*z k i) (hr : 1 ≤ r)
    (hv : ∀ i ∈ s, (∑ k ∈ v, a k * max 0 (z k i) ^ r) ≤ M) :
    ∑ k ∈ v, a k * x k ^ r ≤ M := by
  calc
    _ ≤ ∑ k ∈ v, a k * (∑ i ∈ s, w i * max 0 (z k i) ^ r) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (positive_extension s w (z k) _ _ hw hs (hx k hk) (h k hk) hr) (ha k hk)
    _ = ∑ i ∈ s, w i * (∑ k ∈ v, a k * max 0 (z k i) ^ r) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ i ∈ s, w i * M :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)
    _ = M := by rw [← sum_mul, hs, one_mul]

theorem signed_coordinate {p y : ℝ} (hp : 0 < p)
    (hy : -p ≤ y) (hy' : y ≤ p) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*p+(1-t)*(-p) = y := by
  refine ⟨(y+p)/(2*p), div_nonneg (by linarith) (by positivity), ?_, ?_⟩
  · exact (div_le_one (by positivity : 0 < 2*p)).mpr (by linarith)
  · have h := div_mul_cancel₀ (y+p) (show 2*p ≠ 0 by positivity)
    linarith

theorem three_axis_inverse (v a b c : ℝ) :
    let e := (v+3*a+3*b+c)/8
    let f := (v+a-b-c)/8
    let g := (v-a-b+c)/8
    let h := (v-3*a+3*b-c)/8
    e+3*f+3*g+h = v ∧ e+f-g-h = a ∧ e-f-g+h = b ∧ e-3*f+3*g-h = c := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem cube_drop {n s a b c d : ℝ} (hn : 0 < n) (hs : 0 < s)
    (h : b ≤ a) (h' : d ≤ c) :
    2*n*s^3*(b-c) ≤ 2*n*s^3*(a-d) :=
  mul_le_mul_of_nonneg_left (sub_le_sub h h') (by positivity)

theorem one_scale_rounding (n : ℕ) (hn : 1000 ≤ n) :
    let s := 2*((17*n+19)/20)
    17*n ≤ 10*s ∧ 500*s ≤ 851*n ∧ 113*n ≤ 50*((4*s)/3) ∧
      3*((4*s)/3) ≤ 4*s ∧ 2*s ≤ 2*((4*s)/3) := by
  dsimp
  omega

theorem purity_rounding (n : ℕ) (hn : 40 ≤ n) :
    53*n ≤ 20*((8*n)/3) ∧ 3*((8*n)/3) ≤ 8*n := by omega

theorem purity_at_955 :
    1+(955/10000:ℝ)^2 < (84085/100000:ℝ)*(1+955/10000)^2 := by norm_num

theorem purity_at_959 :
    1+(959/10000:ℝ)^2 < (8403/10000:ℝ)*(1+959/10000)^2 := by norm_num

theorem original_gap (m : ℝ) (h : 412095646/100000000 ≤ 6*m) :
    68682/100000 ≤ m := by linarith

theorem extended_gap (m : ℝ) (h : 10904903/100000000 ≤ 6*m) :
    1817/100000 ≤ m := by linarith

theorem pressure_telescope (x y z d : ℝ)
    (h : d ≤ 16*x-y) (k : d ≤ 16*y-z) (hz : 0 ≤ z) :
    17*d ≤ 256*x := by linarith

theorem pressure_three_scales (x y z w d : ℝ)
    (h : d ≤ 16*x-y) (k : d ≤ 16*y-z) (j : d ≤ 16*z-w)
    (hw : 0 ≤ w) : 273*d ≤ 4096*x := by linarith

theorem multiple_cube_test (x y z w : ℝ) (hw : 0 ≤ w)
    (hx : x ≤ 12888/1000000) :
    16*x-y < 19337/100000 ∨ 16*y-z < 19337/100000 ∨
      16*z-w < 19337/100000 := by
  by_contra! hh
  have h := pressure_three_scales x y z w (19337/100000) hh.1 hh.2.1 hh.2.2 hw
  linarith

theorem tangent_cost (a b c x u : ℝ) (hu : 0 < u) (hb : 0 ≤ b) :
    a*x^2 + b*x + c ≤ (a+b/(2*u))*x^2 + c + b*u/2 := by
  have h : 0 ≤ b/(2*u) := by positivity
  have k := div_mul_cancel₀ b (show 2*u ≠ 0 by positivity)
  have m := congrArg (fun t : ℝ => t*x) k
  have n := congrArg (fun t : ℝ => t*u) k
  dsimp at m n
  linarith [mul_nonneg h (sq_nonneg (x-u))]

theorem early_clock (t s a : ℝ) (ht : s ≤ 3*t/2) (ha : 3*a ≤ 2*s) :
    a ≤ t := by linarith

theorem early_interpolation (s M a b c f g h : ℝ) (hM : 0 ≤ M)
    (ht : 0 ≤ 2*s-M) (hv : f ≤ c) (hg : h ≤ g)
    (hc : M*b ≤ (2*s-M)*a + 2*(M-s)*c) :
    M*(b-g) ≤ M*(c-h) + (2*s-M)*(a-f) := by
  linarith [mul_nonneg ht (sub_nonneg.mpr hv), mul_nonneg hM (sub_nonneg.mpr hg)]

theorem return_second_difference (x : ℝ) (j : ℕ) :
    x^j - 2*x^(j+1) + x^(j+2) = x^j * (1-x)^2 := by
  rw [pow_succ, pow_succ, pow_succ]
  ring

theorem second_difference_decay {x u : ℝ} (j : ℕ)
    (hx : 0 ≤ x) (hu : x ≤ u) (h : x ≤ 1) :
    0 ≤ x^j * (1-x)^2 ∧ x^j * (1-x)^2 ≤ u^j := by
  have hs : (1-x)^2 ≤ 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) hs).trans
    (pow_le_pow_left₀ hx hu _)⟩

theorem three_thermal_errors (x a b c m d : ℝ) (hx : |x| ≤ m)
    (ha : |a| ≤ d) (hb : |b| ≤ d) (hc : |c| ≤ d) :
    |x+a-2*b+c| ≤ m+4*d := by
  rw [abs_le] at *
  constructor <;> linarith

theorem transfer_rate_at_scale (R n k : ℝ) (hn : 0 < n)
    (h : n ≤ R*k) (hr : 0 < R) :
    (9466/100000)/R ≤ (16092786/100000000)*k/(17*n/10) := by
  apply (div_le_div_iff₀ hr (by positivity : 0 < 17*n/10)).mpr
  nlinarith

theorem dyadic_pressure_lower (x y z d : ℝ)
    (h : d ≤ 16*x-y) (hy : z ≤ y) : (d+z)/16 ≤ x := by linarith

theorem two_cube_cost :
    (16:ℝ)*(1+3/4+9/16+27/64)+(3/2+(3/2)^2+(3/2)^3+(3/2)^4) < 56 := by
  norm_num

end UnifiedTheory.Audit.WilsonFractionalShiftBounds
