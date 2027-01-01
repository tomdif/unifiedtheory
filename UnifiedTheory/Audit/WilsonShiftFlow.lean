/-
  Algebra of the half-ring positive likelihood score in WILSON_SHIFT_FLOW.md.
  The Wilson heat interpolation and the cofinal lower bound are separate.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShiftFlow
open Finset

def signal (r : ℝ) : ℝ := max (1-r) 0

theorem signal_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ signal r ∧ signal r ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩

theorem terminal_arm {x y : ℝ} (hx : 0 < x) :
    x^2 * signal (y/x)^2 = (max (x-y) 0)^2 := by
  have h : x * signal (y/x) = max (x-y) 0 := by
    unfold signal
    rw [mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_one,
      mul_div_cancel₀ y hx.ne']
  rw [← mul_pow, h]

theorem arm_exchange {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x^2 * signal (y/x)^2 + y^2 * signal (x/y)^2 = x^2+y^2-2*x*y := by
  rw [terminal_arm hx, terminal_arm hy]
  rcases le_total y x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

theorem terminal_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ i ∈ s, 0 < y i)
    (hn : ∑ i ∈ s, (x i)^2 = ∑ i ∈ s, (y i)^2)
    (he : ∑ i ∈ s, (x i)^2 * signal (y i/x i)^2 =
          ∑ i ∈ s, (y i)^2 * signal (x i/y i)^2) :
    ∑ i ∈ s, (x i)^2 * signal (y i/x i)^2 =
    (∑ i ∈ s, (x i)^2) - ∑ i ∈ s, x i*y i := by
  have h := sum_congr (s₁ := s) (s₂ := s) rfl
    (fun i hi => arm_exchange (hx i hi) (hy i hi))
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib] at h
  simp_rw [mul_assoc (2:ℝ), ← mul_sum] at h
  linarith

theorem normalized_deficit {v z c : ℝ} (hz : 0 < z) (he : v = z-c) :
    v/z = 1-c/z := by
  rw [he, sub_div, div_self hz.ne']

def window (b r : ℝ) : ℝ := signal r ^ 2 - (max (1-r-b) 0)^2

theorem window_scale {b r : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hr : 0 ≤ r) :
    (2*b-b^2) * signal r ^ 2 ≤ window b r ∧ window b r ≤ signal r ^ 2 := by
  have h : max (1-r-b) 0 ≤ (1-b)*signal r := by
    refine max_le ?_ (mul_nonneg (sub_nonneg.mpr hb1) (signal_bounds hr).1)
    have hs : 1-r ≤ signal r := le_max_left _ _
    linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hb1), mul_nonneg hb hr]
  have hh := pow_le_pow_left₀ (le_max_right (1-r-b) (0:ℝ)) h 2
  unfold window
  constructor
  · linarith
  · exact sub_le_self _ (sq_nonneg _)

theorem window_initial {b : ℝ} (hb : b ≤ 1) :
    window b 0 = 2*b-b^2 := by
  unfold window signal
  rw [sub_zero, max_eq_left zero_le_one, max_eq_left (sub_nonneg.mpr hb)]
  ring

theorem square_chain (a r da dr d2a d2r : ℝ) :
    (d2a * (1-r)^2 - 2*a*(1-r)*d2r - 4*da*(1-r)*dr + 2*a*dr^2)
      - ((1-r^2)*d2a - 2*(1-r)*(d2a*r+2*da*dr+a*d2r))
      = 2*a*dr^2 := by ring

theorem response {a b x y z t k : ℝ} (ha : 0 < a)
    (h : k*a^2 = a*(b*t*(y-z))-b*(a*t*(x-z))) :
    k = (b/a)*t*(y-x) := by
  apply mul_right_cancel₀ (show a^2 ≠ 0 by positivity)
  rw [h]
  field_simp
  ring

theorem projection_drop {w d t p : ℝ} (ht : 0 ≤ t) (hw : d ≤ w)
    (hp : p ≤ 2*t*d-t^2) : p ≤ w^2 := by
  linarith [mul_le_mul_of_nonneg_left hw ht, sq_nonneg (w-t)]

theorem conditional_signal {ι : Type*} (s : Finset ι) (m r : ι → ℝ) (z : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hn : ∑ i ∈ s, m i = 1)
    (he : ∑ i ∈ s, m i*r i = z) :
    signal z ≤ ∑ i ∈ s, m i * signal (r i) := by
  apply max_le
  · have le := sum_le_sum (s := s) (fun i hi =>
      mul_le_mul_of_nonneg_left (show 1-r i ≤ signal (r i) from le_max_left _ _) (hm i hi))
    simp_rw [mul_sub, mul_one] at le
    rwa [sum_sub_distrib, he, hn] at le
  · exact sum_nonneg fun i hi => mul_nonneg (hm i hi) (le_max_right _ _)

theorem random_pair (p a b : ℝ) :
    p*(a-b)^2+(1-p)*(-a-b)^2 =
    4*p*(1-p)*a^2+((2*p-1)*a-b)^2 := by ring

theorem swap_lower (p a b : ℝ) :
    4*p*(1-p)*a^2 ≤ p*(a-b)^2+(1-p)*(-a-b)^2 := by
  rw [random_pair]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem overlap_weight {v : ℝ} (hv : 0 < v) :
    4*(v/(1+v))*(1-v/(1+v)) = 4*v/(1+v)^2 := by
  field_simp
  ring

theorem pair_variance {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hn : ∑ i ∈ s, p i = 1) (he : ∑ i ∈ s, p i*f i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, p i*p j*(f i-f j)^2) = 2*∑ i ∈ s, p i*(f i)^2 := by
  have h : ∀ i, (∑ j ∈ s, p i*p j*(f i-f j)^2) =
      p i*(f i)^2+p i*(∑ j ∈ s, p j*(f j)^2) := by
    intro i
    simp_rw [show ∀ j, p i*p j*(f i-f j)^2 = p i*(f i)^2*p j -
      2*p i*f i*(p j*f j)+p i*(p j*(f j)^2) from fun j => by ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hn, he]
    ring
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, hn]
  ring

theorem normalized_step {m n d : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hd : d ≤ m-n) : d/m ≤ Real.log m - Real.log n := by
  have h := Real.log_le_sub_one_of_pos (div_pos hn hm)
  rw [Real.log_div hn.ne' hm.ne'] at h
  have hh := div_le_div_of_nonneg_right hd hm.le
  rw [sub_div, div_self hm.ne'] at hh
  linarith

theorem accumulated (n : ℕ) (m d : ℕ → ℝ) (hm : ∀ i, 0 < m i)
    (hd : ∀ i < n, d i ≤ m i-m (i+1)) :
    (∑ i ∈ range n, d i/m i) ≤ Real.log (m 0) - Real.log (m n) := by
  have h := sum_le_sum (s := range n) (fun i hi =>
    normalized_step (hm i) (hm (i+1)) (hd i (mem_range.mp hi)))
  rw [sum_range_sub' (fun i => Real.log (m i))] at h
  exact h

theorem lost_square {u v h : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) :
    v - u^2 ≤ v - h^2 := by
  linarith [pow_le_pow_left₀ hh hu 2]

theorem prediction_pythagoras {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (m b : ℝ) (hn : ∑ i ∈ s, p i = 1) (he : ∑ i ∈ s, p i*f i = m) :
    (∑ i ∈ s, p i*(f i-b)^2) =
    (∑ i ∈ s, p i*(f i)^2) - m^2 + (m-b)^2 := by
  simp_rw [show ∀ i, p i*(f i-b)^2 = p i*(f i)^2-2*b*(p i*f i)+b^2*p i
    from fun i => by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hn, he]
  ring

theorem redraw_variance {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (m : ℝ)
    (hn : ∑ i ∈ s, p i = 1) (he : ∑ i ∈ s, p i*f i = m) :
    (∑ i ∈ s, ∑ j ∈ s, p i*p j*(f i-f j)^2) =
      2*((∑ i ∈ s, p i*(f i)^2) - m^2) := by
  have h0 : ∑ i ∈ s, p i*(f i-m) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, he, ← sum_mul, hn]
    ring
  have h1 := pair_variance s p (fun i => f i - m) hn h0
  simp_rw [sub_sub_sub_cancel_right] at h1
  rw [prediction_pythagoras s p f m m hn he] at h1
  simpa using h1

theorem tilted_event {u v t m : ℝ} (hm : 0 < m)
    (h : t*u^2 ≤ m*(u-v)^2) : (t/m)*u^2 ≤ (u-v)^2 := by
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hm).mpr (by linarith)

theorem favorable_rotation (x y z : ℝ) :
    (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by
  nlinarith [sq_nonneg (x+y-2*z)]

theorem weighted_link {r x y d : ℝ} (hr : 0 ≤ r) (h : d ≤ x-y) :
    r*y - x ≤ (r-1)*x - r*d := by
  linarith [mul_le_mul_of_nonneg_left h hr]

theorem weighted_sum (n : ℕ) (m d : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i < n, d i ≤ m i - m (i+1)) :
    r^n*m n - m 0 ≤ ∑ i ∈ range n, r^i*((r-1)*m i - r*d i) := by
  have h : ∀ i ∈ range n, r^(i+1)*m (i+1)-r^i*m i ≤ r^i*((r-1)*m i-r*d i) := by
    intro i hi
    rw [pow_succ, mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (weighted_link hr (hd i (mem_range.mp hi)))
      (pow_nonneg hr i)
  have hs := sum_le_sum h
  rw [sum_range_sub (fun i => r^i*m i), pow_zero, one_mul] at hs
  exact hs

theorem weighted_test (n : ℕ) (m d : ℕ → ℝ) {r B : ℝ} (hr : 0 ≤ r)
    (hm : m 0 ≤ 1) (hd : ∀ i < n, d i ≤ m i - m (i+1))
    (hw : (r-1)*(∑ i ∈ range n, r^i*m i) ≤ r*(∑ i ∈ range n, r^i*d i)+B) :
    r^n*m n ≤ 1+B := by
  have h := weighted_sum n m d hr hd
  simp_rw [show ∀ i, r^i*((r-1)*m i - r*d i) =
    (r-1)*(r^i*m i)-r*(r^i*d i) from fun i => by ring] at h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  linarith

theorem weighted_error {r q u v e : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (he : q*u ≤ v+e) (hq : r-1 ≤ r*q) :
    (r-1)*u ≤ r*v+r*e := by
  linarith [mul_le_mul_of_nonneg_left he hr.le, mul_le_mul_of_nonneg_right hq hu]

theorem weighted_witness {u v g : ℝ} :
    2*(u-v)*g-g^2 ≤ (u-v)^2 := by
  linarith [sq_nonneg (u-v-g)]

end UnifiedTheory.Audit.WilsonShiftFlow
